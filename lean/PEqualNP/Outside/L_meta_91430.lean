import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91430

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
  Nat.testBit (3900737664 * 2 ^ 32 + 2826960896) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x10820076dbbaeeea#64 ++ 0x90841003b6ddd777#64 ++ 0xffffe0ffffffffff#64 ++ 0x7fffff07ffffffff#64 : BitVec 256),
   (0x48412f0b6dde1766#64 ++ 0x4a4209785b6ef0bb#64 ++ 0xeddfbf0ffffe1ff7#64 ++ 0xbf6efdf87ffff0ff#64 : BitVec 256),
   (0xc428b7b1b86f61a1#64 ++ 0xc62145bd8dc37b0d#64 ++ 0x76f6fff1f87fe1fb#64 ++ 0xdbb7b7ff8fc3ff0f#64 : BitVec 256),
   (0xc2187bdc3e87ba00#64 ++ 0x3e10c3dee1f43dd0#64 ++ 0xbb7b7ffe3f87fe1d#64 ++ 0xeddbdbfff1fc3ff0#64 : BitVec 256),
   (0x3e07ddefc005ddc0#64 ++ 0x01f03eef7e002eee#64 ++ 0x3e7c7fffc007ffff#64 ++ 0xf1f3e3fffe003fff#64 : BitVec 256),
   (0x01fffefff7700000#64 ++ 0x000ffff7ffbb8000#64 ++ 0xc39fbffffff80001#64 ++ 0xfe1cfdffffffc000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0006d0e480000000 0x0000368724000000 0x020000f000000000 0x4010000780000000

def z1 : W := mkw 0x01fffefff7700000 0x000ffff7ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z2 : W := mkw 0x10820076dbbaeeea 0x90841003b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z3 : W := mkw 0x3e07ddefc005ddc0 0x01f03eef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z4 : W := mkw 0x48412f0b6dde1766 0x4a4209785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z5 : W := mkw 0xc2187bdc3e87ba00 0x3e10c3dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z6 : W := mkw 0xc428b7b1b86f61a1 0xc62145bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z7 : W := mkw 0xc21ffffffe87ba00 0x3e10fffffff43dd0 0xbb7f7fffff87fe1d 0xfddbfbfffffc3ff0

def z8 : W := mkw 0x00412e0b65500000 0x000209705b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z9 : W := mkw 0x040095a180054180 0x002004ad0c002a0c 0x36747ff1c007e1fb 0xd1b3a3ff8e003f0f

def z10 : W := mkw 0x40000100080e0120 0x4200000800407009 0x24400000000601f2 0x012200000000300f

def z11 : W := mkw 0x48000100088e1766 0x4a400008004470bb 0x2c40000000061ff6 0x01620000000030ff

def z12 : W := mkw 0xc628b7b1b8effba1 0xfe3145bd8dc77fdd 0x7ef6fff1f87fffff 0xdbf7b7ff8fc3ffff

def z13 : W := mkw 0x01d76e4f67500000 0x000ebb727b3a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z14 : W := mkw 0xcbffffffffffbf66 0x7e5ffffffffffdfb 0xffffffffffffffff 0xffffffffffffffff

def z15 : W := mkw 0x4000010008861200 0x0a00000800443090 0x2840000000061e14 0x01420000000030f0

def z16 : W := mkw 0x40412f0b6dd61200 0x0a0209785b6eb090 0xe9dfbf0ffffe1e15 0xbf4efdf87ffff0f0

def z17 : W := mkw 0xca597f8b6ddf1766 0x6e52cbfc5b6ef8bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z18 : W := mkw 0x1082004643908e4a 0x10841002321c8472 0x8909000e07801e04 0x24484800703c00f0

def z19 : W := mkw 0xc008339038072000 0x0600419c81c03900 0x32727ff03807e019 0xc99393ff81c03f00

def z20 : W := mkw 0x3e05dd890005ddc0 0x01f02eec48002eee 0x3c605f000007fffe 0x81e302f800003fff

def z21 : W := mkw 0x3e020166c005ddc0 0x01f0100b36002eee 0x3e7c60ffc007ffff 0x71f3e307fe003fff

def z22 : W := mkw 0x3de78423c17045c0 0x01ef3c211e0b822e 0x44848001c07801e2 0x122424000e03c00f

def z23 : W := mkw 0x3ffffffff775ddc0 0x01ffffffffbbaeee 0xffffffffffffffff 0xffffffffffffffff

def z24 : W := mkw 0x49fffffffffe1766 0x4a4ffffffffff0bb 0xefdfbffffffe1ff7 0xff7efdfffffff0ff

def z25 : W := mkw 0x08010d0b40041540 0x004008685a0020aa 0x2c5c3f0fc0061ff7 0xb162e1f87e0030ff

def z26 : W := mkw 0xc01822103e822200 0x3e00c11081f41110 0x810300003f800000 0x0c08180001fc0000

def z27 : W := mkw 0x0210484c06809a00 0x38108242603404d0 0x8909000e07801e04 0x24484800703c00f0

def z28 : W := mkw 0x3c078423c00045c0 0x01e03c211e00022e 0x04040001c00001e2 0x102020000e00000f

def z29 : W := mkw 0xfe2ffffff86ffde1 0xc7f17fffffc37fef 0x7efefffff87fffff 0xfbf7f7ffffc3ffff

def z30 : W := mkw 0x7e47ffefeddfdfe6 0x4bf23fff7f6efeff 0xffffffffffffffff 0xffffffffffffffff

def z31 : W := mkw 0x0028b6b1b0600000 0x000145b58d830000 0x4296bff1f8780001 0xda14b5ff8fc3c000

def z32 : W := mkw 0x00000002499a0662 0x00000000124cd033 0xeddfa00ffffe1ff7 0x3f6efd007ffff0ff

def z33 : W := mkw 0x58c32f7ffffeffee 0xdac6197bfffff7ff 0xffffffffffffffff 0xffffffffffffffff

def z34 : W := mkw 0x10020076da82eec0 0x10801003b6d41776 0xbf7f60ffff87ffff 0x7dfbfb07fffc3fff

def z35 : W := mkw 0x042095a1806d41a1 0xc02104ad0c036a0d 0x76f4fff1c07fe1fb 0xd3b7a7ff8e03ff0f

def z36 : W := mkw 0x0841040341580566 0x404208201a0ac02b 0x44848001c07801e2 0x122424000e03c00f

def z37 : W := mkw 0xca597fdf7fdfbf66 0x7e52cbfefbfefdfb 0xffffffffffffffff 0xffffffffffffffff

def z38 : W := mkw 0x3606d5e58005c980 0x01b036af2c002e4c 0x36747ff1c007e1fb 0xd1b3a3ff8e003f0f

def z39 : W := mkw 0x00820076d3300000 0x00041003b6998000 0xc39fa0fffff80001 0x7e1cfd07ffffc000

def z40 : W := mkw 0xc4000100080f61a1 0xc620000800407b0d 0x346040000007e1fa 0x01a3020000003f0f

def z41 : W := mkw 0x2e00010000051100 0x0170000800002888 0x0000000000000000 0x0000000000000000

def z42 : W := mkw 0x3bd7484e47109c40 0x01deba42723884e2 0x8909000e07801e04 0x24484800703c00f0

def z43 : W := mkw 0x4040220024400004 0x4a02011001220000 0x0000000000000000 0x0000000000000000

def z44 : W := mkw 0xf61efbfcbe87fa80 0x3fb0f7dfe5f43fd4 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z45 : W := mkw 0x7a476f4f6dde9f66 0x4bd23b7a7b6ef4fb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z46 : W := mkw 0x40002b082c861200 0x0a00015841643090 0xa95b3f0e3f861e15 0xad4ad9f871fc30f0

def z47 : W := mkw 0x842890b090216081 0x8421448584810b04 0x122040f00001e008 0x4091020780000f00

def z48 : W := mkw 0xc0083b983c873200 0x0e0041dcc1e43990 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z49 : W := mkw 0xc21851d41a87ba00 0x3e10c28ea0d43dd0 0x3a6040f00007fe1c 0x41d3020780003ff0

def z50 : W := mkw 0x0841080a45901646 0x08420840522c80b2 0x8909000e07801e04 0x24484800703c00f0

def z51 : W := mkw 0x01d7484e47100000 0x000eba4272388000 0x8109000e07800000 0x24084800703c0000

def z52 : W := mkw 0xd4000100088fefeb 0xd6a0000800447f7f 0x3c6040000007fffe 0x01e3020000003fff

def z53 : W := mkw 0xfe5fffffffdfffe6 0x7ff2fffffffeffff 0xffffffffffffffff 0xffffffffffffffff

def z54 : W := mkw 0x0c019dabc00555c0 0x00600ced5e002aae 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z55 : W := mkw 0x00187adc36000000 0x0000c3d6e1b00000 0x831b3ffe3f800001 0xec18d9fff1fc0000

def z56 : W := mkw 0x10000000088aeeea 0x9080000000445777 0x3c6040000007fffe 0x01e3020000003fff

def z57 : W := mkw 0x10020066c88aeeea 0x9080100336445777 0x3e7c60ffc007ffff 0x71f3e307fe003fff

def z58 : W := mkw 0x00820076dbb2aa00 0x10041003b6dd9550 0xfbffe0fffffffe1d 0x7fdfff07fffffff0

def z59 : W := mkw 0xc5efb7b3f97f61a1 0xc62f7dbd9fcbfb0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z60 : W := mkw 0x0a015dcf40059d40 0x00500aee7a002cea 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z61 : W := mkw 0x83fffefff771a800 0x341ffff7ffbb8d40 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z62 : W := mkw 0xd5ffffffffffefeb 0xd6afffffffffff7f 0xffffffffffffffff 0xffffffffffffffff

def z63 : W := mkw 0xc428b7b1b0650101 0x462145bd8d832808 0x4296bff1f8780001 0xda14b5ff8fc3c000

def z64 : W := mkw 0x01bed0f492200000 0x000df687a4910000 0x020000f000000000 0x4010000780000000

def z65 : W := mkw 0x03d7484e47909a00 0x381eba42723c84d0 0x8909000e07801e04 0x24484800703c00f0

def z66 : W := mkw 0x000000101a822200 0x1000000080d41110 0x810300003f800000 0x0c08180001fc0000

def z67 : W := mkw 0x929a50f49221e888 0xb494d287a4910f44 0x122040f00001e008 0x4091020780000f00

def z68 : W := mkw 0xd29a7bfeffbffeea 0xbe94d3dff7fdfff7 0xffffffffffffffff 0xffffffffffffffff

def z69 : W := mkw 0x0020000000680021 0xc001000000034001 0x4080800000780000 0x020404000003c000

def z70 : W := mkw 0xc008221038022000 0x0600411081c01100 0x0002000038000000 0x0800100001c00000

def z71 : W := mkw 0x05fffffff7754180 0x002fffffffbbaa0c 0xf7ffffffffffe1fb 0xffbfffffffffff0f

def z72 : W := mkw 0xc638fffdbeeffba1 0xfe31c7ffedf77fdd 0xffffffffffffffff 0xffffffffffffffff

def z73 : W := mkw 0xc638ff8924451101 0x6e31c7fc49222888 0x00001f0000000000 0x800000f800000000

def z74 : W := mkw 0x48412703695e0566 0x424209381b4af02b 0x64d6bf01f87e01f3 0x9b26b5f80fc3f00f

def z75 : W := mkw 0x001850d412000000 0x0000c286a0900000 0x020000f000000000 0x4010000780000000

def z76 : W := mkw 0xc4a8b7b1bbff63ab 0xd62545bd8ddffb1d 0xf7f7fff1ffffe1fb 0xdfbfbfff8fffff0f

def z77 : W := mkw 0x10820076d330ccc0 0x00841003b6998666 0xffffe0ffffffffff 0x7fffff07ffffffff

def z78 : W := mkw 0x11fffefff770e888 0x908ffff7ffbb8744 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z79 : W := mkw 0x1007dcefc000ccc0 0x00803ee77e000666 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z80 : W := mkw 0x11fffefffffaeeea 0x908ffff7ffffd777 0xffffffffffffffff 0xffffffffffffffff

def z81 : W := mkw 0x109a7afeffbaeeea 0x9084d3d7f7fdd777 0xffffffffffffffff 0xffffffffffffffff

def z82 : W := mkw 0x017ffeefe4400000 0x000bfff77f220000 0x021c3fffc0000001 0xf010e1fffe000000

def z83 : W := mkw 0x140295e7c005cdc0 0x00a014af3e002e6e 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z84 : W := mkw 0xc5ffffffff7f61a1 0xc62ffffffffbfb0d 0xf7ffffffffffe1fb 0xffbfffffffffff0f

def z85 : W := mkw 0x017dfe8b65500000 0x000beff45b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z86 : W := mkw 0x108200749220e888 0x90841003a4910744 0x122040f00001e008 0x4091020780000f00

def z87 : W := mkw 0x4400b7a1a84f41a0 0x422005bd0d427a0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z88 : W := mkw 0xc0282210386a2021 0xc601411081c35101 0x4082800038780000 0x0a04140001c3c000

def z89 : W := mkw 0x0000080804801200 0x0800004040240090 0x8909000e07801e04 0x24484800703c00f0

def z90 : W := mkw 0x10020066c000ccc0 0x0080100336000666 0x3e7c60ffc007ffff 0x71f3e307fe003fff

def z91 : W := mkw 0x3e87ddffdbbfffea 0x91f43eeffeddffff 0xffffffffffffffff 0xffffffffffffffff

def z92 : W := mkw 0x01f8221037700000 0x000fc11081bb8000 0xc18380003ff80000 0x0e0c1c0001ffc000

def z93 : W := mkw 0x00000030982a60a0 0x8000000184c15305 0x76f6e0f1f87fe1fb 0x5bb7b7078fc3ff0f

def z94 : W := mkw 0x94aa90f49221e889 0x94a55487a4910f44 0x122040f00001e008 0x4091020780000f00

def z95 : W := mkw 0xd4aab7f7fbffefeb 0xd6a555bfbfdfff7f 0xffffffffffffffff 0xffffffffffffffff

def z96 : W := mkw 0x3206404400008800 0x0190320220000440 0x0000000000000000 0x0000000000000000

def z97 : W := mkw 0xc2587bdc3fdfba26 0x7e12c3dee1fefdd1 0xfbfbfffe3ffffe1d 0xefdfdffff1fffff0

def z98 : W := mkw 0xc0083791384f2120 0x460041bc89c27909 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z99 : W := mkw 0x0420802080204081 0x8021040104010204 0x0000000000000000 0x0000000000000000

def z100 : W := mkw 0x48412f092dde1326 0x4a420978496ef099 0xc1839f003ff80000 0x8e0c1cf801ffc000

def z101 : W := mkw 0xc638f7f5ba6fe9a1 0xf631c7bfadd37f4d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z102 : W := mkw 0x09fffefff7f01646 0x084ffff7ffbf80b2 0xcb9fbffffff81e05 0xfe5cfdffffffc0f0

def z103 : W := mkw 0x3e0095a18005ddc0 0x01f004ad0c002eee 0x3e747ff1c007ffff 0xd1f3a3ff8e003fff

def z104 : W := mkw 0x01fdfe9937700000 0x000feff4c9bb8000 0xc1839f003ff80000 0x8e0c1cf801ffc000

def z105 : W := mkw 0x01f92e1b77700000 0x000fc970dbbb8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z106 : W := mkw 0x821850d41201a800 0x3410c286a0900d40 0x122040f00001e008 0x4091020780000f00

def z107 : W := mkw 0x0005dc8900000000 0x00002ee448000000 0x00001f0000000000 0x800000f800000000

def z108 : W := mkw 0x3e0001000005ddc0 0x01f0000800002eee 0x3c6040000007fffe 0x01e3020000003fff

def z109 : W := mkw 0x021059cc06859a00 0x381082ce60342cd0 0xbb797ffe0787fe1d 0xe5dbcbfff03c3ff0

def z110 : W := mkw 0x4841050349de1766 0x4a4208281a4ef0bb 0x6cc48001c07e1ff6 0x136624000e03f0ff

def z111 : W := mkw 0x48412f092cc61304 0x4a42097849663098 0xa95b3f0e3f861e15 0xad4ad9f871fc30f0

def z112 : W := mkw 0x000000749aaaeaa0 0x90000003a4d55755 0xffffe0ffffffffff 0x7fffff07ffffffff

def z113 : W := mkw 0x01b8001012200000 0x000dc00080910000 0x0000000000000000 0x0000000000000000

def z114 : W := mkw 0x82187adc3601a800 0x3410c3d6e1b00d40 0x933b7ffe3f81e009 0xec99dbfff1fc0f00

def z115 : W := mkw 0x40002701284e0120 0x4200013809427009 0x64d6bf01f87e01f3 0x9b26b5f80fc3f00f

def z116 : W := mkw 0xc2187fdd3ecfbb20 0x7e10c3fee9f67dd9 0xffffffffffffffff 0xffffffffffffffff

def z117 : W := mkw 0x11fffefff770ccc0 0x008ffff7ffbb8666 0xffffffffffffffff 0xffffffffffffffff

def z118 : W := mkw 0x120259eec005dcc0 0x009012cf76002ee6 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z119 : W := mkw 0x020059cc00059800 0x001002ce60002cc0 0x3a787ffe0007fe1d 0xe1d3c3fff0003ff0

def z120 : W := mkw 0xfe1ffffffe87ffc0 0x3ff0fffffff43ffe 0xbf7f7fffff87ffff 0xfdfbfbfffffc3fff

def z121 : W := mkw 0x0082007492200000 0x00041003a4910000 0x020000f000000000 0x4010000780000000

def z122 : W := mkw 0x11d7484e47908e4a 0x108eba42723c8472 0x8909000e07801e04 0x24484800703c00f0

def z123 : W := mkw 0xc3fffffffff7ba00 0x3e1fffffffffbdd0 0xfbfffffffffffe1d 0xffdffffffffffff0

def z124 : W := mkw 0x18c3084e47909e4e 0x18c61842723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z125 : W := mkw 0x10020076d82aece0 0x80801003b6c15767 0x7efee0fff87fffff 0x7bf7f707ffc3ffff

def z126 : W := mkw 0xc21873d43a07a800 0x3610c39ea1d03d40 0x32727ff03807e019 0xc99393ff81c03f00

def z127 : W := mkw 0x49f92f1b7ffe1766 0x4a4fc978dbfff0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z128 : W := mkw 0xd4820176dbbfefeb 0xd6a4100bb6ddff7f 0xffffe0ffffffffff 0x7fffff07ffffffff

def z129 : W := mkw 0x040095b1982f61a0 0x802004ad8cc17b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z130 : W := mkw 0x00000000080a0020 0x0000000000405001 0x64d6a001f87e01f3 0x1b26b5000fc3f00f

def z131 : W := mkw 0xc5fffffff7750101 0x462fffffffbba808 0xc39fbffffff80001 0xfe1cfdffffffc000

def z132 : W := mkw 0x8638d0f49221e881 0xb431c687a4910f44 0x122040f00001e008 0x4091020780000f00

def z133 : W := mkw 0x11fffefff7f08e4a 0x108ffff7ffbf8472 0xcb9fbffffff81e05 0xfe5cfdffffffc0f0

def z134 : W := mkw 0xca597f8924451104 0x6e52cbfc49222888 0x00001f0000000000 0x800000f800000000

def z135 : W := mkw 0xc638fbfcbea7fa81 0xbe31c7dfe5f53fd4 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z136 : W := mkw 0x7c47af2bedde57e6 0x4be23d795f6ef2bf 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z137 : W := mkw 0x0028221030600000 0x0001411081830000 0x4082800038780000 0x0a04140001c3c000

def z138 : W := mkw 0x3606d0e48001c880 0x01b0368724000e44 0x122040f00001e008 0x4091020780000f00

def z139 : W := mkw 0xc20001000887ba00 0x3e10000800443dd0 0x386040000007fe1c 0x01c3020000003ff0

def z140 : W := mkw 0xfe9fffffffbfffea 0xbff4fffffffdffff 0xffffffffffffffff 0xffffffffffffffff

def z141 : W := mkw 0xc00833b0b82f60a0 0x8600419d85c17b05 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z142 : W := mkw 0x18830d7fdbbeffea 0x90c4186bfeddf7ff 0xffffffffffffffff 0xffffffffffffffff

def z143 : W := mkw 0xfe0001000887ffc0 0x3ff0000800443ffe 0x3c6040000007fffe 0x01e3020000003fff

def z144 : W := mkw 0xce79ffffffffffe7 0xfe73cfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z145 : W := mkw 0xc57dffb9bc6f61a1 0xc62beffdcde37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z146 : W := mkw 0xc2187b8824051000 0x2e10c3dc41202880 0x00001f0000000000 0x800000f800000000

def z147 : W := mkw 0xc428b78120450101 0x462145bc09022808 0x00001f0000000000 0x800000f800000000

def z148 : W := mkw 0xfe000100080ffde1 0xc7f0000800407fef 0x3c6040000007fffe 0x01e3020000003fff

def z149 : W := mkw 0xfffffffffff7ffc0 0x3fffffffffffbffe 0xffffffffffffffff 0xffffffffffffffff

def z150 : W := mkw 0x7e412f0b6ddfdfe6 0x4bf209785b6efeff 0xfdffff0fffffffff 0xbfeffff87fffffff

def z151 : W := mkw 0x3e47ffefe555ddc0 0x01f23fff7f2aaeee 0xffffffffffffffff 0xffffffffffffffff

def z152 : W := mkw 0x497dff8924441104 0x4a4beffc49222088 0x00001f0000000000 0x800000f800000000

def z153 : W := mkw 0x842890b0982b60a1 0x8421448584c15b05 0x76f6e0f1f87fe1fb 0x5bb7b7078fc3ff0f

def z154 : W := mkw 0x01fffeffff7a60a0 0x800ffff7fffbd305 0xf7ffffffffffe1fb 0xffbfffffffffff0f

def z155 : W := mkw 0x01f8b6b1b7700000 0x000fc5b58dbb8000 0xc397bff1fff80001 0xde1cbdff8fffc000

def z156 : W := mkw 0x3a07484e40009c40 0x01d03a42720004e2 0x0808000e00001e04 0x20404000700000f0

def z157 : W := mkw 0x50822b7effbefeea 0x9a84115bf7fdf7f7 0xffffffffffffffff 0xffffffffffffffff

def z158 : W := mkw 0x929a50f6dbbbeeea 0xb494d287b6dddf77 0xffffe0ffffffffff 0x7fffff07ffffffff

def z159 : W := mkw 0x108200464b9a8e6a 0x10841002325cd473 0xeddfa00ffffe1ff7 0x3f6efd007ffff0ff

def z160 : W := mkw 0xffffffffff7ffde1 0xc7fffffffffbffef 0xffffffffffffffff 0xffffffffffffffff

def z161 : W := mkw 0x40002b0a6d9e1662 0x0a000158536cf0b3 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z162 : W := mkw 0x10820022c13844ea 0x808410011609c227 0x44848001c07801e2 0x122424000e03c00f

def z163 : W := mkw 0x00820076dbba0662 0x00041003b6ddd033 0xefdfa0fffffe1ff7 0x7f7efd07fffff0ff

def z164 : W := mkw 0x40002b5c3e86ba00 0x1a00015ae1f435d0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z165 : W := mkw 0xc628fffdb86ff9a1 0xc63147ffedc37fcd 0x7efefffff87fffff 0xfbf7f7ffffc3ffff

def z166 : W := mkw 0x3e820176dbbfffea 0x91f4100bb6ddffff 0xffffe0ffffffffff 0x7fffff07ffffffff

def z167 : W := mkw 0xc210494c0e87ba00 0x3e10824a60743dd0 0xb969400e0787fe1c 0x25cb4a00703c3ff0

def z168 : W := mkw 0x03fffffff7759800 0x001fffffffbbacc0 0xfbfffffffffffe1d 0xffdffffffffffff0

def z169 : W := mkw 0xc408b7b1b8076180 0x062045bd8dc03b0c 0x36767ff1f807e1fb 0xd9b3b3ff8fc03f0f

def z170 : W := mkw 0xc2187bde7f9fbe62 0x3e10c3def3fcfdf3 0xffffffffffffffff 0xffffffffffffffff

def z171 : W := mkw 0x1292484e47909e4a 0x38949242723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z172 : W := mkw 0x04208421806841a1 0xc02104210c03420d 0x44848001c07801e2 0x122424000e03c00f

def z173 : W := mkw 0x0007dcefc0000000 0x00003ee77e000000 0x021c3fffc0000001 0xf010e1fffe000000

def z174 : W := mkw 0x0428b7b1b0654180 0x002145bd8d832a0c 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z175 : W := mkw 0x09d7484e47901646 0x084eba42723c80b2 0x8909000e07801e04 0x24484800703c00f0

def z176 : W := mkw 0xfe07ddefc887ffc0 0x3ff03eef7e443ffe 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z177 : W := mkw 0x821850d41a83aa00 0x3410c286a0d41d50 0xbb7b60fe3f87fe1d 0x6ddbdb07f1fc3ff0

def z178 : W := mkw 0xc2387bdc3eefba21 0xfe11c3dee1f77dd1 0xfbfbfffe3ffffe1d 0xefdfdffff1fffff0

def z179 : W := mkw 0x0c618423c17845e7 0xc0630c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z180 : W := mkw 0x017dfe8924400000 0x000beff449220000 0x00001f0000000000 0x800000f800000000

def z181 : W := mkw 0xfe07ddefc80ffde1 0xc7f03eef7e407fef 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z182 : W := mkw 0x11fffefff77844ea 0x808ffff7ffbbc227 0xc79fbffffff801e3 0xfe3cfdffffffc00f

def z183 : W := mkw 0x00000000088a0662 0x0000000000445033 0x2c40000000061ff6 0x01620000000030ff

def z184 : W := mkw 0x100000541a8aeeea 0x90800002a0d45777 0xbf7b60fe3f87ffff 0x6dfbdb07f1fc3fff

def z185 : W := mkw 0x3fd7ddefc715ddc0 0x01febeef7e38aeee 0xbf7d7fffc787ffff 0xf5fbebfffe3c3fff

def z186 : W := mkw 0x0000000008820200 0x0000000000441010 0xa95b200e3f861e15 0x2d4ad90071fc30f0

def z187 : W := mkw 0x1082004402008808 0x1084100220100440 0x0000000000000000 0x0000000000000000

def z188 : W := mkw 0x404022002dda0226 0x4a020110016ed011 0xc18380003ff80000 0x0e0c1c0001ffc000

def z189 : W := mkw 0x09fffefff7780566 0x404ffff7ffbbc02b 0xc79fbffffff801e3 0xfe3cfdffffffc00f

def z190 : W := mkw 0x18c30423c17845ee 0xc0c618211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z191 : W := mkw 0x85bed0f492216081 0x842df687a4910b04 0x122040f00001e008 0x4091020780000f00

def z192 : W := mkw 0x3e17ddefc685dfc0 0x39f0beef7e342efe 0xbf7d7fffc787ffff 0xf5fbebfffe3c3fff

def z193 : W := mkw 0x3a47484e45909e46 0x09d23a42722c84f2 0x8909000e07801e04 0x24484800703c00f0

def z194 : W := mkw 0xcc69bfbbfdff77e7 0xce634dfddfeffbbf 0xffffffffffffffff 0xffffffffffffffff

def z195 : W := mkw 0xc469bfbbfd7f61a1 0xc6234dfddfebfb0d 0xf7ffffffffffe1fb 0xffbfffffffffff0f

def z196 : W := mkw 0x008000101bba222a 0x9004000080ddd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z197 : W := mkw 0x48412f0924441104 0x4a42097849222088 0x00001f0000000000 0x800000f800000000

def z198 : W := mkw 0x01fffefffff2aa00 0x100ffff7ffff9550 0xfbfffffffffffe1d 0xffdffffffffffff0

def z199 : W := mkw 0x0000004402808a00 0x1000000220140450 0x8909000e07801e04 0x24484800703c00f0

def z200 : W := mkw 0x8028001010202001 0x8401400080810100 0x0000000000000000 0x0000000000000000

def z201 : W := mkw 0x148295f7dbbfefea 0x90a414afbeddff7f 0xffffffffffffffff 0xffffffffffffffff

def z202 : W := mkw 0xcc000100088f77e7 0xce60000800447bbf 0x3c6040000007fffe 0x01e3020000003fff

def z203 : W := mkw 0x00000032d9ba66e2 0x8000000196cdd337 0xffffe0ffffffffff 0x7fffff07ffffffff

def z204 : W := mkw 0x4847ffefedde1766 0x4a423fff7f6ef0bb 0xefdfbffffffe1ff7 0xff7efdfffffff0ff

def z205 : W := mkw 0x0200000000809a00 0x38100000000404d0 0x0800000000001e04 0x00400000000000f0

def z206 : W := mkw 0xc2987bdc3fbfba2a 0xbe14c3dee1fdfdd1 0xfbfbfffe3ffffe1d 0xefdfdffff1fffff0

def z207 : W := mkw 0x00187adc3e82aa00 0x1000c3d6e1f41550 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z208 : W := mkw 0xc000000008822200 0x3e00000000441110 0x0000000000000000 0x0000000000000000

def z209 : W := mkw 0x2e05dd8900051100 0x01702eec48002888 0x00001f0000000000 0x800000f800000000

def z210 : W := mkw 0x01e7ae2be5700000 0x000f3d715f2b8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z211 : W := mkw 0x4c61af2bedfe57e7 0xca630d795f6ff2bf 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z212 : W := mkw 0x11e78423c17844ea 0x808f3c211e0bc227 0x44848001c07801e2 0x122424000e03c00f

def z213 : W := mkw 0x01fffefffffa222a 0x900ffff7ffffd111 0xc39fbffffff80001 0xfe1cfdffffffc000

def z214 : W := mkw 0x008000000138002a 0x800400000009c001 0x4080800000780000 0x020404000003c000

def z215 : W := mkw 0x3dfffefff77045c0 0x01effff7ffbb822e 0xc79fbffffff801e3 0xfe3cfdffffffc00f

def z216 : W := mkw 0x7e07ffefe84fdde0 0x43f03fff7f427eef 0x7efefffff87fffff 0xfbf7f7ffffc3ffff

def z217 : W := mkw 0x0069bebbf5700000 0x00034df5dfab8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z218 : W := mkw 0x0000003090200000 0x0000000184810000 0x4296a0f1f8780001 0x5a14b5078fc3c000

def z219 : W := mkw 0x00412e0b6dda0662 0x000209705b6ed033 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z220 : W := mkw 0x40187bdc3e861200 0x0a00c3dee1f43090 0xab5b3ffe3f861e15 0xed5ad9fff1fc30f0

def z221 : W := mkw 0x4a417fcf6ddf9f66 0x4a520bfe7b6efcfb 0xffffffffffffffff 0xffffffffffffffff

def z222 : W := mkw 0x108200565b92ae4a 0x10841002b2dc9572 0xbb7b60fe3f87fe1d 0x6ddbdb07f1fc3ff0

def z223 : W := mkw 0x01f822103ffa222a 0x900fc11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z224 : W := mkw 0x100000000000ccc0 0x0080000000000666 0x3c6040000007fffe 0x01e3020000003fff

def z225 : W := mkw 0x01e78423c1700000 0x000f3c211e0b8000 0x40848001c0780000 0x120424000e03c000

def z226 : W := mkw 0x0155480804000000 0x000aaa4040200000 0x0000000000000000 0x0000000000000000

def z227 : W := mkw 0x3e07dded8005d980 0x01f03eef6c002ecc 0x12205ff00001e008 0xc09102ff80000f00

def z228 : W := mkw 0x0841000241100446 0x0042080012088022 0x0000000000000000 0x0000000000000000

def z229 : W := mkw 0x08412e0b65d01646 0x084209705b2e80b2 0xc99fbf0ffff81e05 0xbe4cfdf87fffc0f0

def z230 : W := mkw 0xc6187bdc3e8ffba1 0xfe30c3dee1f47fdd 0xbf7b7ffe3f87ffff 0xedfbdbfff1fc3fff

def z231 : W := mkw 0x0a51484e47909e46 0x38528a42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z232 : W := mkw 0x10000000000844ea 0x8080000000004227 0x04000000000001e2 0x002000000000000f

def z233 : W := mkw 0xc028b6b1b86a2021 0xc60145b58dc35101 0x4296bff1f8780001 0xda14b5ff8fc3c000

def z234 : W := mkw 0xc1f822103f7a2021 0xc60fc11081fbd101 0xc18380003ff80000 0x0e0c1c0001ffc000

def z235 : W := mkw 0x3e07ddffd82ffde0 0x81f03eeffec17fef 0x7efefffff87fffff 0xfbf7f7ffffc3ffff

def z236 : W := mkw 0x128259fedbbffeea 0x909412cff6ddfff7 0xffffffffffffffff 0xffffffffffffffff

def z237 : W := mkw 0xc8692f1b7dfe3767 0xce434978dbeff1bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z238 : W := mkw 0x4800010000041104 0x4a40000800002088 0x0000000000000000 0x0000000000000000

def z239 : W := mkw 0xc400010000050101 0x4620000800002808 0x0000000000000000 0x0000000000000000

def z240 : W := mkw 0x0028b68120400000 0x000145b409020000 0x00001f0000000000 0x800000f800000000

def z241 : W := mkw 0x48412f0b65541104 0x4a4209785b2aa088 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z242 : W := mkw 0x3e87ddffd335ddc0 0x01f43eeffe99aeee 0xffffffffffffffff 0xffffffffffffffff

def z243 : W := mkw 0x0040000005900206 0x08020000002c8010 0x8101000007800000 0x04080800003c0000

def z244 : W := mkw 0xc1fffeffff7a2021 0xc60ffff7fffbd101 0xc39fbffffff80001 0xfe1cfdffffffc000

def z245 : W := mkw 0xca597bde7f97be46 0x3e52cbdef3fcbdf2 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z246 : W := mkw 0x01d0000007100000 0x000e800000388000 0x8101000007800000 0x04080800003c0000

def z247 : W := mkw 0xc00833d43a87aa00 0x1600419ea1d43d50 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z248 : W := mkw 0x10020066c99acee2 0x00801003364cd677 0xffffe0ffffffffff 0x7fffff07ffffffff

def z249 : W := mkw 0x040090a080014080 0x0020048504000a04 0x122040f00001e008 0x4091020780000f00

def z250 : W := mkw 0x3e0059cc0005ddc0 0x01f002ce60002eee 0x3e787ffe0007ffff 0xe1f3c3fff0003fff

def z251 : W := mkw 0x14a28423c17845eb 0xc0a514211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z252 : W := mkw 0xc0182b183e863200 0x3e00c158c1f43190 0xa95b3f0e3f861e15 0xad4ad9f871fc30f0

def z253 : W := mkw 0x0400842180004180 0x002004210c00020c 0x04040001c00001e2 0x102020000e00000f

def z254 : W := mkw 0x40000000088a0226 0x4a00000000445011 0x0000000000000000 0x0000000000000000

def z255 : W := mkw 0x40412e0b6dda0226 0x4a0209705b6ed011 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z256 : W := mkw 0x18030d6fc004ddc0 0x00c0186b7e0026ee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z257 : W := mkw 0x48412f0b65d41746 0x4a4209785b2ea0ba 0x89091f0e07801e04 0xa44848f8703c00f0

def z258 : W := mkw 0x01f7cc6fc7700000 0x000fbe637e3b8000 0xc18d800fc7f80000 0x360c6c007e3fc000

def z259 : W := mkw 0x108200024110044a 0x0084100012088022 0x0000000000000000 0x0000000000000000

def z260 : W := mkw 0x42007bcc2c879a00 0x0a1003de61643cd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z261 : W := mkw 0x7fffffffffffdfe6 0x4bfffffffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z262 : W := mkw 0x0040220025500000 0x00020110012a8000 0xc18380003ff80000 0x0e0c1c0001ffc000

def z263 : W := mkw 0x0400010000054180 0x0020000800002a0c 0x346040000007e1fa 0x01a3020000003f0f

def z264 : W := mkw 0x8428b6b1b0616081 0x842145b58d830b04 0x52b6fff1f879e009 0xda95b7ff8fc3cf00

def z265 : W := mkw 0x3e078523c005ddc0 0x01f03c291e002eee 0x3c644001c007fffe 0x11e322000e003fff

def z266 : W := mkw 0x000000541a82aa00 0x10000002a0d41550 0xbb7b60fe3f87fe1d 0x6ddbdb07f1fc3ff0

def z267 : W := mkw 0x484126036dda0766 0x4a4209301b6ed03b 0xc5878001fff801e2 0x1e2c3c000fffc00f

def z268 : W := mkw 0x01df7ade77100000 0x000efbd6f3b88000 0x831b3ffe3f800001 0xec18d9fff1fc0000

def z269 : W := mkw 0xc428b7b1b0656181 0xc62145bd8d832b0c 0x12205ff00001e008 0xc09102ff80000f00

def z270 : W := mkw 0x821859dc1205b800 0x3410c2cee0902dc0 0x3a787ffe0007fe1d 0xe1d3c3fff0003ff0

def z271 : W := mkw 0xfc2fb7b3f86f65e1 0xc7e17dbd9fc37b2f 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z272 : W := mkw 0x01ffd4f7d3700000 0x000ffea7be9b8000 0x428480f1c0780000 0x521424078e03c000

def z273 : W := mkw 0x05e78423c17841a1 0xc02f3c211e0bc20d 0x44848001c07801e2 0x122424000e03c00f

def z274 : W := mkw 0x0000003090206080 0x8000000184810304 0x122040f00001e008 0x4091020780000f00

def z275 : W := mkw 0x1000000000808e4a 0x1080000000040472 0x0800000000001e04 0x00400000000000f0

def z276 : W := mkw 0x01fffefffffa0662 0x000ffff7ffffd033 0xefdfbffffffe1ff7 0xff7efdfffffff0ff

def z277 : W := mkw 0xc028220020400001 0x4601411001020000 0x0000000000000000 0x0000000000000000

def z278 : W := mkw 0x3c278423c06845e1 0xc1e13c211e03422f 0x44848001c07801e2 0x122424000e03c00f

def z279 : W := mkw 0x8008109010012000 0x0400408480800900 0x122040f00001e008 0x4091020780000f00

def z280 : W := mkw 0x0087dcffd3300000 0x00043ee7fe998000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z281 : W := mkw 0x58000100088effee 0xdac00008004477ff 0x3c6040000007fffe 0x01e3020000003fff

def z282 : W := mkw 0x009a7afef7300000 0x0004d3d7f7b98000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z283 : W := mkw 0xc05822103fda2226 0x7e02c11081fed111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z284 : W := mkw 0xc0187adc3e822200 0x3e00c3d6e1f41110 0x831b3ffe3f800001 0xec18d9fff1fc0000

def z285 : W := mkw 0x820000000001a800 0x3410000000000d40 0x102040000001e008 0x0081020000000f00

def z286 : W := mkw 0x3c878423c13845ea 0x81e43c211e09c22f 0x44848001c07801e2 0x122424000e03c00f

def z287 : W := mkw 0x01e78477d3700000 0x000f3c23be9b8000 0xc39fa0fffff80001 0x7e1cfd07ffffc000

def z288 : W := mkw 0x4c41bfabeddf57e6 0x4a620dfd5f6efabf 0xffffffffffffffff 0xffffffffffffffff

def z289 : W := mkw 0x0018221036000000 0x0000c11081b00000 0x810300003f800000 0x0c08180001fc0000

def z290 : W := mkw 0x0800000000801646 0x08400000000400b2 0x0800000000001e04 0x00400000000000f0

def z291 : W := mkw 0x0028b6b1b86a60a0 0x800145b58dc35305 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z292 : W := mkw 0x00c32e7ff7700000 0x00061973ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z293 : W := mkw 0x01fef2f4b7700000 0x000ff797a5bb8000 0xc38380f03ff80000 0x4e1c1c0781ffc000

def z294 : W := mkw 0xc468b7b1bdff63a7 0xce2345bd8deffb1d 0xf7f7fff1ffffe1fb 0xdfbfbfff8fffff0f

def z295 : W := mkw 0xd42ab7f7f86fede1 0xc6a155bfbfc37f6f 0x7efefffff87fffff 0xfbf7f7ffffc3ffff

def z296 : W := mkw 0x08410c0b45d81766 0x484208605a2ec0bb 0xcd8d800fc7f81fe6 0x366c6c007e3fc0ff

def z297 : W := mkw 0x10820032d93a64ea 0x8084100196c9d327 0x76f6e0f1f87fe1fb 0x5bb7b7078fc3ff0f

def z298 : W := mkw 0xc018220024000000 0x2e00c11001200000 0x0000000000000000 0x0000000000000000

def z299 : W := mkw 0x10820032dbba66ea 0x9084100196ddd337 0xc5878001fff801e2 0x1e2c3c000fffc00f

def z300 : W := mkw 0x000094a180000000 0x000004a50c000000 0x02143ff1c0000001 0xd010a1ff8e000000

def z301 : W := mkw 0x10820022c9baeeea 0x90841001164dd777 0x7ce4c001c07ffffe 0x13e726000e03ffff

def z302 : W := mkw 0x020059dc1a87ba00 0x101002cee0d43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z303 : W := mkw 0xfeaffffffbffffeb 0xd7f57fffffdfffff 0xffffffffffffffff 0xffffffffffffffff

def z304 : W := mkw 0x2ffffffff7751100 0x017fffffffbba888 0xc39fbffffff80001 0xfe1cfdffffffc000

def z305 : W := mkw 0x0010484c06000000 0x0000824260300000 0x8109000e07800000 0x24084800703c0000

def z306 : W := mkw 0x58820176dbbeffee 0xdac4100bb6ddf7ff 0xffffe0ffffffffff 0x7fffff07ffffffff

def z307 : W := mkw 0xc57dff8924450101 0x462beffc49222808 0x00001f0000000000 0x800000f800000000

def z308 : W := mkw 0x3c878477dbbaefea 0x91e43c23beddd77f 0xffffe0ffffffffff 0x7fffff07ffffffff

def z309 : W := mkw 0x04208431986a61a1 0xc02104218cc3530d 0x76f6e0f1f87fe1fb 0x5bb7b7078fc3ff0f

def z310 : W := mkw 0xb62ed0f49021e881 0x85b17687a4810f44 0x122040f00001e008 0x4091020780000f00

def z311 : W := mkw 0x00597edf77500000 0x0002cbf6fbba8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z312 : W := mkw 0x0196404402000000 0x000cb20220100000 0x0000000000000000 0x0000000000000000

def z313 : W := mkw 0x40002731b86e61a0 0xc20001398dc3730d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z314 : W := mkw 0x3607dcefc001c880 0x01b03ee77e000e44 0x123c7fffc001e009 0xf091e3fffe000f00

def z315 : W := mkw 0x48c32f7ffffe1766 0x4a46197bfffff0bb 0xefdfbffffffe1ff7 0xff7efdfffffff0ff

def z316 : W := mkw 0x3fe7ddefc175ddc0 0x01ff3eef7e0baeee 0x7efcffffc07fffff 0xf3f7e7fffe03ffff

def z317 : W := mkw 0x0400958100050100 0x002004ac08002808 0x00001f0000000000 0x800000f800000000

def z318 : W := mkw 0x108200749aa2ea88 0x90841003a4d51754 0xbb7b60fe3f87fe1d 0x6ddbdb07f1fc3ff0

def z319 : W := mkw 0x85fffefff7716081 0x842ffff7ffbb8b04 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z320 : W := mkw 0x0200010000059800 0x0010000800002cc0 0x386040000007fe1c 0x01c3020000003ff0

def z321 : W := mkw 0x0000005412000000 0x00000002a0900000 0x831b20fe3f800001 0x6c18d907f1fc0000

def z322 : W := mkw 0x0800000000080566 0x404000000000402b 0x04000000000001e2 0x002000000000000f

def z323 : W := mkw 0x3bfffefff7709c40 0x01dffff7ffbb84e2 0xcb9fbffffff81e05 0xfe5cfdffffffc0f0

def z324 : W := mkw 0x000058cc00000000 0x000002c660000000 0x02183ffe00000001 0xe010c1fff0000000

def z325 : W := mkw 0x3a00000000009c40 0x01d00000000004e2 0x0800000000001e04 0x00400000000000f0

def z326 : W := mkw 0x4028b7b1b86e0120 0x420145bd8dc37009 0x66d6bff1f87e01f3 0xdb36b5ff8fc3f00f

def z327 : W := mkw 0x10020022c00044c0 0x0080100116000226 0x04040001c00001e2 0x102020000e00000f

def z328 : W := mkw 0x00aab6f7f3700000 0x000555b7bf9b8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z329 : W := mkw 0x0047feefe5500000 0x00023ff77f2a8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z330 : W := mkw 0x10820076d330e888 0x90841003b6998744 0xd3bfe0fffff9e009 0x7e9dff07ffffcf00

def z331 : W := mkw 0xee1dffdd3e87bb00 0x3f70effee9f43dd8 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z332 : W := mkw 0x10820022c9ba46ea 0x80841001164dd237 0xeddfa00ffffe1ff7 0x3f6efd007ffff0ff

def z333 : W := mkw 0xc2187b882c87ba00 0x3e10c3dc41643dd0 0x38605f000007fe1c 0x81c302f800003ff0

def z334 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z335 : W := mkw 0x11d7487edfbaeeea 0x908eba43f6fdd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z336 : W := mkw 0xd4aab7b3f97f65eb 0xc6a555bd9fcbfb2f 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z337 : W := mkw 0x40002b0824041000 0x0a00015841202080 0x00001f0000000000 0x800000f800000000

def z338 : W := mkw 0x0801040340000540 0x004008201a00002a 0x04040001c00001e2 0x102020000e00000f

def z339 : W := mkw 0x37fffefff771c880 0x01bffff7ffbb8e44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z340 : W := mkw 0x08010d0b499e1762 0x004008685a4cf0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z341 : W := mkw 0xc0a822103bfa222b 0xd605411081dfd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z342 : W := mkw 0x008000000390020a 0x10040000001c8010 0x8101000007800000 0x04080800003c0000

def z343 : W := mkw 0xee2dffb9b86f71a1 0xc7716ffdcdc37b8d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z344 : W := mkw 0x0038fefdb6600000 0x0001c7f7edb30000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z345 : W := mkw 0x0210485c1e82ba00 0x38108242e0f415d0 0xbb7b60fe3f87fe1d 0x6ddbdb07f1fc3ff0

def z346 : W := mkw 0xee1dff8924051100 0x2f70effc49202888 0x00001f0000000000 0x800000f800000000

def z347 : W := mkw 0x2e07ddefc0051100 0x01703eef7e002888 0x021c3fffc0000001 0xf010e1fffe000000

def z348 : W := mkw 0x1082002080204088 0x8084100104010204 0x0000000000000000 0x0000000000000000

def z349 : W := mkw 0x842894b1906961a1 0xc42144a58c834b0d 0x56a4c0f1c079e1ea 0x52b526078e03cf0f

def z350 : W := mkw 0xc4282310386f61a1 0xc621411881c37b0d 0x74e2c000387fe1fa 0x0ba7160001c3ff0f

def z351 : W := mkw 0x4800270128ce1766 0x4a400138094670bb 0x6cd6bf01f87e1ff7 0x9b66b5f80fc3f0ff

def z352 : W := mkw 0x01bef6f5b2600000 0x000df7b7ad930000 0x4296bff1f8780001 0xda14b5ff8fc3c000

def z353 : W := mkw 0x11bed0f6dbbaeeea 0x908df687b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z354 : W := mkw 0x4a516f4f6fde9f66 0x7a528b7a7b7ef4fb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z355 : W := mkw 0x83bed0f49221a800 0x341df687a4910d40 0x122040f00001e008 0x4091020780000f00

def z356 : W := mkw 0x08010d0900041100 0x0040086848002088 0x00001f0000000000 0x800000f800000000

def z357 : W := mkw 0xca000100088fbf66 0x7e50000800447dfb 0x3c6040000007fffe 0x01e3020000003fff

def z358 : W := mkw 0x108000101bbaeeea 0x9084000080ddd777 0xfde3c0003ffffffe 0x0fef1e0001ffffff

def z359 : W := mkw 0x4869bfbbfdfe1766 0x4a434dfddfeff0bb 0xefdfbffffffe1ff7 0xff7efdfffffff0ff

def z360 : W := mkw 0x3686d0f6dbbbeeea 0x91b43687b6dddf77 0xffffe0ffffffffff 0x7fffff07ffffffff

def z361 : W := mkw 0x00412e0924400000 0x0002097049220000 0x00001f0000000000 0x800000f800000000

def z362 : W := mkw 0x7e07ddefc88fdfe6 0x4bf03eef7e447eff 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z363 : W := mkw 0x6e45ff8b6ddf1766 0x4b722ffc5b6ef8bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z364 : W := mkw 0x01f87adc37700000 0x000fc3d6e1bb8000 0xc39bbffe3ff80001 0xee1cddfff1ffc000

def z365 : W := mkw 0xc438b7b1beef63a1 0xfe21c5bd8df77b1d 0xf7f7fff1ffffe1fb 0xdfbfbfff8fffff0f

def z366 : W := mkw 0x00820022c1300000 0x0004100116098000 0x40848001c0780000 0x120424000e03c000

def z367 : W := mkw 0x017dfedd36400000 0x000beff6e9b20000 0x831b3ffe3f800001 0xec18d9fff1fc0000

def z368 : W := mkw 0x01bed0f6d3300000 0x000df687b6998000 0xc39fa0fffff80001 0x7e1cfd07ffffc000

def z369 : W := mkw 0x48412b0a6d961646 0x0a420958536cb0b2 0xa95b3f0e3f861e15 0xad4ad9f871fc30f0

def z370 : W := mkw 0x02187bdc36059800 0x0010c3dee1b02cc0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z371 : W := mkw 0xc0187bdc3e072000 0x0600c3dee1f03900 0xb37b7ffe3f87e019 0xed9bdbfff1fc3f00

def z372 : W := mkw 0xc428b781284f0121 0x462145bc09427809 0x64d6bf01f87e01f3 0x9b26b5f80fc3f00f

def z373 : W := mkw 0x0210480804001000 0x2810824040200080 0x0000000000000000 0x0000000000000000

def z374 : W := mkw 0x41ffffffff7e0120 0x420ffffffffbf009 0xe7dfbffffffe01f3 0xff3efdfffffff00f

def z375 : W := mkw 0x0600dded8005d980 0x003006ef6c002ecc 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z376 : W := mkw 0x3e06d1e48005ddc0 0x01f0368f24002eee 0x3e6040f00007fffe 0x41f3020780003fff

def z377 : W := mkw 0xc2187b983e873200 0x3e10c3dcc1f43990 0x81031f003f800000 0x8c0818f801fc0000

def z378 : W := mkw 0x58412f0b6ddeffee 0xdac209785b6ef7ff 0xfdffff0fffffffff 0xbfeffff87fffffff

def z379 : W := mkw 0xcdffffffffff77e7 0xce6ffffffffffbbf 0xffffffffffffffff 0xffffffffffffffff

def z380 : W := mkw 0x00000000099a0222 0x00000000004cd011 0xc18380003ff80000 0x0e0c1c0001ffc000

def z381 : W := mkw 0x404022026dda0666 0x4a020110136ed033 0xeddfa00ffffe1ff7 0x3f6efd007ffff0ff

def z382 : W := mkw 0xc09822103fba222a 0xbe04c11081fdd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z383 : W := mkw 0x40002f092cce1320 0x4a00017849667099 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z384 : W := mkw 0x00000000080a60a0 0x8000000000405305 0x346040000007e1fa 0x01a3020000003f0f

def z385 : W := mkw 0x0041080a45100000 0x0002084052288000 0x8109000e07800000 0x24084800703c0000

def z386 : W := mkw 0x40c022103ffa222e 0xda06011081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z387 : W := mkw 0x3e47ddefc595dfc6 0x09f23eef7e2caefe 0xbf7d7fffc787ffff 0xf5fbebfffe3c3fff

def z388 : W := mkw 0xc6000100088ffba1 0xfe30000800447fdd 0x3c6040000007fffe 0x01e3020000003fff

def z389 : W := mkw 0x01fffefdb6600000 0x000ffff7edb30000 0x02001ff000000000 0xc01000ff80000000

def z390 : W := mkw 0x7e47ffefe445ddc4 0x4bf23fff7f222eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z391 : W := mkw 0xc7fffffffffffba1 0xfe3fffffffffffdd 0xffffffffffffffff 0xffffffffffffffff

def z392 : W := mkw 0xc3fffffff7751000 0x2e1fffffffbba880 0xc39fbffffff80001 0xfe1cfdffffffc000

def z393 : W := mkw 0x108200749bbaeaaa 0x90841003a4ddd755 0xd3a3c0f03ff9e008 0x4e9d1e0781ffcf00

def z394 : W := mkw 0xbe1fddffd205fdc0 0x35f0feeffe902fee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z395 : W := mkw 0x3e47ddefc15ddde6 0x41f23eef7e0aeeef 0x7efcffffc07fffff 0xf3f7e7fffe03ffff

def z396 : W := mkw 0x01c7000241100000 0x000e380012088000 0x0000000000000000 0x0000000000000000

def z397 : W := mkw 0x3c478423c15845e6 0x41e23c211e0ac22f 0x44848001c07801e2 0x122424000e03c00f

def z398 : W := mkw 0xc428b3b0b8276081 0x8621459d85c13b04 0x32727ff03807e019 0xc99393ff81c03f00

def z399 : W := mkw 0x3c078467c000cdc0 0x01e03c233e00066e 0x3e7c60ffc007ffff 0x71f3e307fe003fff

def z400 : W := mkw 0x2e05dda980055180 0x01702eed4c002a8c 0x36747ff1c007e1fb 0xd1b3a3ff8e003f0f

def z401 : W := mkw 0xfe0ffffff807fdc0 0x07f07fffffc03fee 0x3e7e7ffff807ffff 0xf9f3f3ffffc03fff

def z402 : W := mkw 0xd2187bdc3e8ffeea 0xbe90c3dee1f47ff7 0xbf7b7ffe3f87ffff 0xedfbdbfff1fc3fff

def z403 : W := mkw 0xc4208521886f61a1 0xc62104290c437b0d 0x74e4c001c07fe1fa 0x13a726000e03ff0f

def z404 : W := mkw 0x2e05ddcd00059900 0x01702eee68002cc8 0x3a787ffe0007fe1d 0xe1d3c3fff0003ff0

def z405 : W := mkw 0xc428bfb9bcef73a1 0xce2145fdcde77b9d 0xffffffffffffffff 0xffffffffffffffff

def z406 : W := mkw 0x108200749a2ae8a8 0x90841003a4d15745 0x76f6e0f1f87fe1fb 0x5bb7b7078fc3ff0f

def z407 : W := mkw 0x3e07cc6fc000ddc0 0x01f03e637e0006ee 0x0c0c000fc0001fe6 0x306060007e0000ff

def z408 : W := mkw 0x3e000100088fffea 0x91f0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z409 : W := mkw 0x2c05840100000100 0x01602c2008000008 0x0000000000000000 0x0000000000000000

def z410 : W := mkw 0x020050c400018800 0x0010028620000c40 0x122040f00001e008 0x4091020780000f00

def z411 : W := mkw 0x01ffd8fed7300000 0x000ffec7f6b98000 0x830900fe07800000 0x64184807f03c0000

def z412 : W := mkw 0x3a074d4f40049d40 0x01d03a6a7a0024ea 0x2c5c3f0fc0061ff7 0xb162e1f87e0030ff

def z413 : W := mkw 0x2f7dff8924451100 0x017beffc49222888 0x00001f0000000000 0x800000f800000000

def z414 : W := mkw 0x01ffa633f7700000 0x000ffd319fbb8000 0xc1878001fff80000 0x1e0c3c000fffc000

def z415 : W := mkw 0x00078423c0000000 0x00003c211e000000 0x00040001c0000000 0x100020000e000000

def z416 : W := mkw 0xc2187b882c871200 0x2e10c3dc41643890 0xa95b3f0e3f861e15 0xad4ad9f871fc30f0

def z417 : W := mkw 0x842895b190256181 0x842144ad8c812b0c 0x36747ff1c007e1fb 0xd1b3a3ff8e003f0f

def z418 : W := mkw 0xc8592f1b7fde3766 0x7e42c978dbfef1bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z419 : W := mkw 0x0041040341500000 0x000208201a0a8000 0x40848001c0780000 0x120424000e03c000

def z420 : W := mkw 0xd2820176dbbffeea 0xbe94100bb6ddfff7 0xffffe0ffffffffff 0x7fffff07ffffffff

def z421 : W := mkw 0x0000002080004080 0x0000000104000204 0x367460f1c007e1fb 0x51b3a3078e003f0f

def z422 : W := mkw 0x00000000088a222a 0x9000000000445111 0x0000000000000000 0x0000000000000000

def z423 : W := mkw 0x3a07486ec000dcc0 0x01d03a43760006e6 0x3e7c60ffc007ffff 0x71f3e307fe003fff

def z424 : W := mkw 0x0000090800041000 0x0000004840002080 0x28583f0e00061e15 0xa142c1f8700030f0

def z425 : W := mkw 0xc06822103dfa2227 0xce03411081efd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z426 : W := mkw 0x100200648000c880 0x0080100324000644 0x122040f00001e008 0x4091020780000f00

def z427 : W := mkw 0x2a05480800001000 0x01502a4040000080 0x0000000000000000 0x0000000000000000

def z428 : W := mkw 0x0841040349da0766 0x404208201a4ed03b 0xeddfa00ffffe1ff7 0x3f6efd007ffff0ff

def z429 : W := mkw 0xc20001541a87ba00 0x3e10000aa0d43dd0 0xbb7b60fe3f87fe1d 0x6ddbdb07f1fc3ff0

def z430 : W := mkw 0x7e000100088fdfe6 0x4bf0000800447eff 0x3c6040000007fffe 0x01e3020000003fff

def z431 : W := mkw 0x10820076d3b0eeca 0x90841003b69d8776 0x9b2940fe0781fe0c 0x64d94a07f03c0ff0

def z432 : W := mkw 0x6e45ff8924451104 0x4b722ffc49222888 0x00001f0000000000 0x800000f800000000

def z433 : W := mkw 0x01efb6b3f1700000 0x000f7db59f8b8000 0x4296bff1f8780001 0xda14b5ff8fc3c000

def z434 : W := mkw 0xc438fffdbe6f61a1 0xc621c7ffedf37b0d 0xf7ffffffffffe1fb 0xffbfffffffffff0f

def z435 : W := mkw 0xca412f0b6ddfbf66 0x7e5209785b6efdfb 0xfdffff0fffffffff 0xbfeffff87fffffff

def z436 : W := mkw 0xfe6ffffffdffffe7 0xcff37fffffefffff 0xffffffffffffffff 0xffffffffffffffff

def z437 : W := mkw 0x4841090a4d9e1766 0x4a420848526cf0bb 0xad49000e07861ff6 0x256a4800703c30ff

def z438 : W := mkw 0x8428908000010001 0x0421448400000800 0x0000000000000000 0x0000000000000000

def z439 : W := mkw 0x3e87ddefc13dddea 0x81f43eef7e09eeef 0x7efcffffc07fffff 0xf3f7e7fffe03ffff

def z440 : W := mkw 0x017dfeb9b4600000 0x000beff5cda30000 0x4296bff1f8780001 0xda14b5ff8fc3c000

def z441 : W := mkw 0x10820076d220ecc8 0x90841003b6910766 0x3e7c60ffc007ffff 0x71f3e307fe003fff

def z442 : W := mkw 0x0007484e40000000 0x00003a4272000000 0x0008000e00000000 0x2000400070000000

def z443 : W := mkw 0x09fffffff7741540 0x004fffffffbba0aa 0xefdfbffffffe1ff7 0xff7efdfffffff0ff

def z444 : W := mkw 0x11bed0f49220e888 0x908df687a4910744 0x122040f00001e008 0x4091020780000f00

def z445 : W := mkw 0xd29a7bfcbea7fa88 0xbe94d3dfe5f53fd4 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z446 : W := mkw 0x0841040100400104 0x4042082008020008 0x0000000000000000 0x0000000000000000

def z447 : W := mkw 0xc2187bcc26859a00 0x3e10c3de61342cd0 0x89091f0e07801e04 0xa44848f8703c00f0

def z448 : W := mkw 0xc428b7b3f9ff67e3 0xc62145bd9fcffb3f 0xffffffffffffffff 0xffffffffffffffff

def z449 : W := mkw 0x3e27ddefc06ddde1 0xc1f13eef7e036eef 0x7efcffffc07fffff 0xf3f7e7fffe03ffff

def z450 : W := mkw 0xd2000100088ffeea 0xbe90000800447ff7 0x3c6040000007fffe 0x01e3020000003fff

def z451 : W := mkw 0x48412f092c4e1124 0x4a42097849627089 0x64d6bf01f87e01f3 0x9b26b5f80fc3f00f

def z452 : W := mkw 0x01e7dcefc1700000 0x000f3ee77e0b8000 0x429cbfffc0780001 0xf214e5fffe03c000

def z453 : W := mkw 0x00187a8824000000 0x0000c3d441200000 0x00001f0000000000 0x800000f800000000

def z454 : W := mkw 0x49fffffff7741104 0x4a4fffffffbba088 0xc39fbffffff80001 0xfe1cfdffffffc000

def z455 : W := mkw 0x59fffffffffeffee 0xdacffffffffff7ff 0xffffffffffffffff 0xffffffffffffffff

def z456 : W := mkw 0x08412e0b65580566 0x404209705b2ac02b 0xc59fbf0ffff801e3 0xbe2cfdf87fffc00f

def z457 : W := mkw 0x3606d0e6c001ccc0 0x01b0368736000e66 0x3e7c60ffc007ffff 0x71f3e307fe003fff

def z458 : W := mkw 0x4000270120440100 0x4200013809022008 0x00001f0000000000 0x800000f800000000

def z459 : W := mkw 0xee2dff8920451101 0x47716ffc49022888 0x00001f0000000000 0x800000f800000000

def z460 : W := mkw 0x0082004643100000 0x0004100232188000 0x8109000e07800000 0x24084800703c0000

def z461 : W := mkw 0x3c000000000045c0 0x01e000000000022e 0x04000000000001e2 0x002000000000000f

def z462 : W := mkw 0xc638ffb9bc6f71a1 0xee31c7fdcde37b8d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z463 : W := mkw 0xcc28b7b1b8ef77e7 0xce6145bd8dc77bbf 0x7ef6fff1f87fffff 0xdbf7b7ff8fc3ffff

def z464 : W := mkw 0x2604d08000010000 0x0130268400000800 0x0000000000000000 0x0000000000000000

def z465 : W := mkw 0xc428a631b86a61a1 0xc62145318dc3530d 0x44868001f87801e2 0x1a2434000fc3c00f

def z466 : W := mkw 0xc01833903e872200 0x3e00c19c81f43910 0xb3737ff03f87e019 0xcd9b9bff81fc3f00

def z467 : W := mkw 0x48412f092cce1766 0x4a420978496670bb 0x2c401f0000061ff6 0x816200f8000030ff

def z468 : W := mkw 0xc0000000080a2021 0xc600000000405101 0x0000000000000000 0x0000000000000000

def z469 : W := mkw 0x1000003098aaeeea 0x9080000184c55777 0x7ef6e0f1f87fffff 0x5bf7b7078fc3ffff

def z470 : W := mkw 0x0000050100040100 0x0000002808002008 0x24543f01c00601f3 0x9122a1f80e00300f

def z471 : W := mkw 0x00002a0824000000 0x0000015041200000 0x811b3f0e3f800001 0xac08d9f871fc0000

def z472 : W := mkw 0x11e78477dbfaeeea 0x908f3c23bedfd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z473 : W := mkw 0x01bfdcffd2200000 0x000dfee7fe910000 0x021c3fffc0000001 0xf010e1fffe000000

def z474 : W := mkw 0xc8493f9b7ddf3766 0x4e4249fcdbeef9bb 0xffffffffffffffff 0xffffffffffffffff

def z475 : W := mkw 0x18c30477dbfaefee 0xd0c61823bedfd77f 0xffffe0ffffffffff 0x7fffff07ffffffff

def z476 : W := mkw 0xca197fdf7e87bf40 0x3e50cbfefbf43dfa 0xbf7f7fffff87ffff 0xfdfbfbfffffc3fff

def z477 : W := mkw 0x0008329030000000 0x0000419481800000 0x02123ff038000001 0xc81091ff81c00000

def z478 : W := mkw 0xdcebbfffffffffef 0xdee75dffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z479 : W := mkw 0x7e07ffefec87dfc0 0x0bf03fff7f643efe 0xbf7f7fffff87ffff 0xfdfbfbfffffc3fff

def z480 : W := mkw 0x108200749aaaeeea 0x90841003a4d55777 0x3e6040f00007fffe 0x41f3020780003fff

def z481 : W := mkw 0xc2087bdc3807b800 0x061043dee1c03dc0 0x3a7a7ffe3807fe1d 0xe9d3d3fff1c03ff0

def z482 : W := mkw 0x3e07ddefc99fdfe2 0x01f03eef7e4cfeff 0xffffffffffffffff 0xffffffffffffffff

def z483 : W := mkw 0x0178220024400000 0x000bc11001220000 0x0000000000000000 0x0000000000000000

def z484 : W := mkw 0x0801080a40001440 0x00400840520000a2 0x0808000e00001e04 0x20404000700000f0

def z485 : W := mkw 0xc000010008072000 0x0600000800403900 0x306040000007e018 0x0183020000003f00

def z486 : W := mkw 0xc2186a5c3e82ba00 0x3e10c352e1f415d0 0x890b000e3f801e04 0x2c48580071fc00f0

def z487 : W := mkw 0x01befafcb6200000 0x000df7d7e5b10000 0x831b3ffe3f800001 0xec18d9fff1fc0000

def z488 : W := mkw 0x3c078d2bc00455c0 0x01e03c695e0022ae 0x2c5c3f0fc0061ff7 0xb162e1f87e0030ff

def z489 : W := mkw 0xca187bdc3e8fbf66 0x7e50c3dee1f47dfb 0xbf7b7ffe3f87ffff 0xedfbdbfff1fc3fff

def z490 : W := mkw 0x000000565b9aae62 0x10000002b2dcd573 0xffffe0ffffffffff 0x7fffff07ffffffff

def z491 : W := mkw 0x3a87487edbbafeea 0x91d43a43f6ddd7f7 0xffffe0ffffffffff 0x7fffff07ffffffff

def z492 : W := mkw 0x05fffefff77841a1 0xc02ffff7ffbbc20d 0xc79fbffffff801e3 0xfe3cfdffffffc00f

def z493 : W := mkw 0x48000102499e1766 0x4a400008124cf0bb 0xeddfa00ffffe1ff7 0x3f6efd007ffff0ff

def z494 : W := mkw 0x0200598800051000 0x001002cc40002880 0x00001f0000000000 0x800000f800000000

def z495 : W := mkw 0xc618fffdbe87fb80 0x3e30c7ffedf43fdc 0xbf7f7fffff87ffff 0xfdfbfbfffffc3fff

def z496 : W := mkw 0x41fffffffff61200 0x0a0fffffffffb090 0xebdfbffffffe1e15 0xff5efdfffffff0f0

def z497 : W := mkw 0x0000260120400000 0x0000013009020000 0x4096bf01f8780001 0x9a04b5f80fc3c000

def z498 : W := mkw 0xc428b781284f61a1 0xc62145bc09427b0d 0x34605f000007e1fa 0x81a302f800003f0f

def z499 : W := mkw 0xc3f87bdc3ff7ba00 0x3e1fc3dee1ffbdd0 0xfbfbfffe3ffffe1d 0xefdfdffff1fffff0

def z500 : W := mkw 0x48412a0a6dda1666 0x4a420950536ed0b3 0xc98b800e3ff81e04 0x2e4c5c0071ffc0f0

def z501 : W := mkw 0x01fffecf67500000 0x000ffff67b3a8000 0x81091f0e07800000 0xa40848f8703c0000

def z502 : W := mkw 0xc0283390386f2021 0xc601419c81c37901 0x72f2fff0387fe019 0xcb9797ff81c3ff00

def z503 : W := mkw 0x404027012dde0326 0x4a020138096ef019 0xe5d7bf01fffe01f3 0x9f2ebdf80ffff00f

def z504 : W := mkw 0x10820066c390ceca 0x10841003361c8676 0xbf7d60ffc787ffff 0x75fbeb07fe3c3fff

def z505 : W := mkw 0xd428b7b1b8efefeb 0xd6a145bd8dc77f7f 0x7ef6fff1f87fffff 0xdbf7b7ff8fc3ffff

def z506 : W := mkw 0x3e010d0b4005ddc0 0x01f008685a002eee 0x3c7c7f0fc007ffff 0xb1e3e3f87e003fff

def z507 : W := mkw 0x10820076d338ecea 0x90841003b699c767 0x56a4c0f1c079e1ea 0x52b526078e03cf0f

def z508 : W := mkw 0xc03822103eea2221 0xfe01c11081f75111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z509 : W := mkw 0x1087dcffdbbaeeea 0x90843ee7feddd777 0xffffffffffffffff 0xffffffffffffffff

def z510 : W := mkw 0x18c3087edfbafeee 0x98c61843f6fdd7f7 0xffffe0ffffffffff 0x7fffff07ffffffff

def z511 : W := mkw 0x0000000241100000 0x0000000012088000 0xc19fa00ffff80001 0x3e0cfd007fffc000

def z512 : W := mkw 0x48597fdf7fde1766 0x4a42cbfefbfef0bb 0xefdfbffffffe1ff7 0xff7efdfffffff0ff

def z513 : W := mkw 0x0407ddefc0054180 0x00203eef7e002a0c 0x367c7fffc007e1fb 0xf1b3e3fffe003f0f

def z514 : W := mkw 0xfe3ffffffeefffe1 0xfff1fffffff77fff 0xffffffffffffffff 0xffffffffffffffff

def z515 : W := mkw 0x008000309bba62aa 0x9004000184ddd315 0xf7f7e0f1ffffe1fb 0x5fbfbf078fffff0f

def z516 : W := mkw 0x08410d0b45941746 0x084208685a2ca0ba 0xad5d3f0fc7861ff7 0xb56ae9f87e3c30ff

def z517 : W := mkw 0xc2597fdf7fd7ba00 0x3e12cbfefbfebdd0 0xfbfffffffffffe1d 0xffdffffffffffff0

def z518 : W := mkw 0xfe2fffefe045ddc1 0x47f17fff7f022eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z519 : W := mkw 0xcc29bfbbf86f75e1 0xc6614dfddfc37baf 0x7efefffff87fffff 0xfbf7f7ffffc3ffff

def z520 : W := mkw 0x000000000882aa00 0x1000000000441550 0x386040000007fe1c 0x01c3020000003ff0

def z521 : W := mkw 0xc5bef7f5ba6f61a1 0xc62df7bfadd37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z522 : W := mkw 0xc4002701284f61a1 0xc620013809427b0d 0x74f6ff01f87fe1fb 0x9ba7b7f80fc3ff0f

def z523 : W := mkw 0xcc69bfb9bc6f71a5 0xce634dfdcde37b8d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z524 : W := mkw 0x08412f0b65541540 0x004209785b2aa0aa 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z525 : W := mkw 0xc21872d43e83aa00 0x3e10c396a1f41d50 0x932340f03f81e008 0x4c991a0781fc0f00

def z526 : W := mkw 0xc42891b0982f61a1 0xc621448d84c17b0d 0x366040f00007e1fa 0x41b3020780003f0f

def z527 : W := mkw 0xc42ffffff86f61a1 0xc6217fffffc37b0d 0x76fefffff87fe1fb 0xfbb7f7ffffc3ff0f

def z528 : W := mkw 0x0000004400008800 0x0000000220000440 0x3a7860fe0007fe1d 0x61d3c307f0003ff0

def z529 : W := mkw 0xc428b791386f2121 0xc62145bc89c37909 0x40829f0038780000 0x8a0414f801c3c000

def z530 : W := mkw 0x0800010000041540 0x00400008000020aa 0x2c40000000061ff6 0x01620000000030ff

def z531 : W := mkw 0x48412f0b655c1566 0x4a4209785b2ae0ab 0x44849f01c07801e2 0x922424f80e03c00f

def z532 : W := mkw 0x3c0795a3c00545c0 0x01e03cad1e002a2e 0x36747ff1c007e1fb 0xd1b3a3ff8e003f0f

def z533 : W := mkw 0x3a07dcefc0009c40 0x01d03ee77e0004e2 0x0a1c3fffc0001e05 0xf050e1fffe0000f0

def z534 : W := mkw 0x0000000240000440 0x0000000012000022 0x2c5c200fc0061ff7 0x3162e1007e0030ff

def z535 : W := mkw 0xc428b79138472101 0x462145bc89c23908 0x32727ff03807e019 0xc99393ff81c03f00

def z536 : W := mkw 0xd3fffffffffffeea 0xbe9ffffffffffff7 0xffffffffffffffff 0xffffffffffffffff

def z537 : W := mkw 0xc4000130982f61a1 0xc620000984c17b0d 0x76f6e0f1f87fe1fb 0x5bb7b7078fc3ff0f

def z538 : W := mkw 0x10820076d33844ea 0x80841003b699c227 0xc79fa0fffff801e3 0x7e3cfd07ffffc00f

def z539 : W := mkw 0xc238fffdbee7ba00 0x3e11c7ffedf73dd0 0xfbfffffffffffe1d 0xffdffffffffffff0

def z540 : W := mkw 0x48412f0b64441544 0x4a4209785b2220aa 0x2c5c3f0fc0061ff7 0xb162e1f87e0030ff

def z541 : W := mkw 0x10820066c138ccea 0x808410033609c667 0x7efce0ffc07fffff 0x73f7e707fe03ffff

def z542 : W := mkw 0x01d7dcefc7100000 0x000ebee77e388000 0x831d3fffc7800001 0xf418e9fffe3c0000

def z543 : W := mkw 0x10820066c3b8ceea 0x90841003361dc677 0xcd8d800fc7f81fe6 0x366c6c007e3fc0ff

def z544 : W := mkw 0xc4aab7f7fb7f61a1 0xc62555bfbfdbfb0d 0xf7ffffffffffe1fb 0xffbfffffffffff0f

def z545 : W := mkw 0x8218508000010000 0x2410c28400000800 0x0000000000000000 0x0000000000000000

def z546 : W := mkw 0xc2187b983c073000 0x2e10c3dcc1e03980 0x32727ff03807e019 0xc99393ff81c03f00

def z547 : W := mkw 0xfe28b7b1b86ffde1 0xc7f145bd8dc37fef 0x7ef6fff1f87fffff 0xdbf7b7ff8fc3ffff

def z548 : W := mkw 0x3e07d8eec001dcc0 0x01f03ec776000ee6 0x1a2840fe0001fe0c 0x60d14207f0000ff0

def z549 : W := mkw 0xc20833903887ba00 0x3e10419c81c43dd0 0x3a727ff03807fe1d 0xc9d393ff81c03ff0

def z550 : W := mkw 0x8018001012002000 0x3400c00080900100 0x0000000000000000 0x0000000000000000

def z551 : W := mkw 0x50822777fbfeefea 0xd284113bbfdff77f 0xffffffffffffffff 0xffffffffffffffff

def z552 : W := mkw 0x4000230028060000 0x0200011801403000 0x20523f0038060011 0x890291f801c03000

def z553 : W := mkw 0x3a0759ce40059c40 0x01d03ace72002ce2 0x3a787ffe0007fe1d 0xe1d3c3fff0003ff0

def z554 : W := mkw 0x11fa2276fffaeeea 0x908fd113b7ffd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z555 : W := mkw 0x0207ddefc0059800 0x00103eef7e002cc0 0x3a7c7fffc007fe1d 0xf1d3e3fffe003ff0

def z556 : W := mkw 0xc01822543e82aa00 0x3e00c112a1f41550 0xbb7b60fe3f87fe1d 0x6ddbdb07f1fc3ff0

def z557 : W := mkw 0x3807000240000440 0x01c0380012000022 0x0000000000000000 0x0000000000000000

def z558 : W := mkw 0xd09a2276ffbaeeea 0xbe84d113b7fdd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z559 : W := mkw 0xcc69b7b3f97f65e7 0xc6634dbd9fcbfb2f 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z560 : W := mkw 0x00020066c0000000 0x0000100336000000 0x021c20ffc0000001 0x7010e107fe000000

def z561 : W := mkw 0x0428b6b1b06841a1 0xc02145b58d83420d 0x4696bff1f87801e3 0xda34b5ff8fc3c00f

def z562 : W := mkw 0xfe1fffefe405ddc0 0x2ff0ffff7f202eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z563 : W := mkw 0x08410d0b415c1566 0x404208685a0ae0ab 0x6cdcbf0fc07e1ff7 0xb366e5f87e03f0ff

def z564 : W := mkw 0x3fffffffffffffea 0x91ffffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z565 : W := mkw 0x01fffeabe5700000 0x000ffff55f2b8000 0x40849f01c0780000 0x920424f80e03c000

def z566 : W := mkw 0xf62ef7f5b86fe9a1 0xc7b177bfadc37f4d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z567 : W := mkw 0x10820076d3b08e4a 0x10841003b69d8472 0xcb9fa0fffff81e05 0x7e5cfd07ffffc0f0

def z568 : W := mkw 0xd6baffffffffffeb 0xfeb5d7ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z569 : W := mkw 0xc37dffdd3ec7ba00 0x3e1beffee9f63dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z570 : W := mkw 0x0080001013300000 0x0004000080998000 0xc18380003ff80000 0x0e0c1c0001ffc000

def z571 : W := mkw 0x3e07494e4005ddc0 0x01f03a4a72002eee 0x3c68400e0007fffe 0x21e3420070003fff

def z572 : W := mkw 0x3fbfddffd225ddc0 0x01fdfeeffe912eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z573 : W := mkw 0x3a87484e43909e4a 0x11d43a42721c84f2 0x8909000e07801e04 0x24484800703c00f0

def z574 : W := mkw 0xc2187bdc3605b800 0x3e10c3dee1b02dc0 0x12205ff00001e008 0xc09102ff80000f00

def z575 : W := mkw 0xc428b2b0b86b60a1 0xc621459585c35b05 0x52a2c0f03879e008 0x4a95160781c3cf00

def z576 : W := mkw 0xca597fdd3ec7bb04 0x7e52cbfee9f63dd8 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z577 : W := mkw 0x42106b4c2e869a00 0x3a10835a617434d0 0xa95b3f0e3f861e15 0xad4ad9f871fc30f0

def z578 : W := mkw 0x0841080a4d9a1666 0x08420840526cd0b3 0xeddfa00ffffe1ff7 0x3f6efd007ffff0ff

def z579 : W := mkw 0x3686d0f49221e888 0x91b43687a4910f44 0x122040f00001e008 0x4091020780000f00

def z580 : W := mkw 0xc2002b082c87ba00 0x3e10015841643dd0 0xb97b7f0e3f87fe1d 0xadcbdbf871fc3ff0

def z581 : W := mkw 0x8400000000016081 0x8420000000000b04 0x102040000001e008 0x0081020000000f00

def z582 : W := mkw 0x01ff6a5e77700000 0x000ffb52f3bb8000 0xc18b800e3ff80000 0x2e0c5c0071ffc000

def z583 : W := mkw 0x02187adc36809a00 0x3810c3d6e1b404d0 0x8b1b3ffe3f801e05 0xec58d9fff1fc00f0

def z584 : W := mkw 0x002890b090200000 0x0001448584810000 0x020000f000000000 0x4010000780000000

def z585 : W := mkw 0x0010000006800200 0x3800800000340010 0x8101000007800000 0x04080800003c0000

def z586 : W := mkw 0xcc69bf8924451105 0x4e634dfc49222888 0x00001f0000000000 0x800000f800000000

def z587 : W := mkw 0x00010c0b40000000 0x000008605a000000 0x001c3f0fc0000001 0xb000e1f87e000000

def z588 : W := mkw 0x01a6802080200000 0x000d340104010000 0x0000000000000000 0x0000000000000000

def z589 : W := mkw 0x04000000000841a1 0xc02000000000420d 0x04000000000001e2 0x002000000000000f

def z590 : W := mkw 0xc200010000051000 0x2e10000800002880 0x0000000000000000 0x0000000000000000

def z591 : W := mkw 0x1002004640008c40 0x0080100232000462 0x0808000e00001e04 0x20404000700000f0

def z592 : W := mkw 0xdadb7fffffffffee 0xfed6dbffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z593 : W := mkw 0xd4aab7f5ba6fe9a9 0xd6a555bfadd37f4d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z594 : W := mkw 0xcc69bf8b6ddf1767 0x4e634dfc5b6ef8bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z595 : W := mkw 0x01e0000001700000 0x000f0000000b8000 0x4080800000780000 0x020404000003c000

def z596 : W := mkw 0x0841080804001004 0x0842084040200080 0x0000000000000000 0x0000000000000000

def z597 : W := mkw 0x821858dc1681ba00 0x3c10c2c6e0b40dd0 0x9b2940fe0781fe0c 0x64d94a07f03c0ff0

def z598 : W := mkw 0x0000001018022000 0x0000000080c01100 0x327260f03807e019 0x4993930781c03f00

def z599 : W := mkw 0x58c32f2bedfe57ee 0xcac619795f6ff2bf 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z600 : W := mkw 0x3e07d4e7c001cdc0 0x01f03ea73e000e6e 0x162440f1c001e1ea 0x50b122078e000f0f

def z601 : W := mkw 0x09e78423c1780566 0x404f3c211e0bc02b 0x44848001c07801e2 0x122424000e03c00f

def z602 : W := mkw 0x48002b082c8e1766 0x4a400158416470bb 0xad5b3f0e3f861ff7 0xad6ad9f871fc30ff

def z603 : W := mkw 0x0080001012202008 0x9004000080910100 0x0000000000000000 0x0000000000000000

def z604 : W := mkw 0x00000020802840a0 0x8000000104014205 0x44848001c07801e2 0x122424000e03c00f

def z605 : W := mkw 0x3e1ffffff605ddc0 0x01f0ffffffb02eee 0xbf7f7fffff87ffff 0xfdfbfbfffffc3fff

def z606 : W := mkw 0xc2187bcc24059800 0x2e10c3de61202cc0 0x3a787ffe0007fe1d 0xe1d3c3fff0003ff0

def z607 : W := mkw 0x41fffefffffa0226 0x4a0ffff7ffffd011 0xc39fbffffff80001 0xfe1cfdffffffc000

def z608 : W := mkw 0x37bed0f49221c880 0x01bdf687a4910e44 0x122040f00001e008 0x4091020780000f00

def z609 : W := mkw 0x0020842180600000 0x000104210c030000 0x40848001c0780000 0x120424000e03c000

def z610 : W := mkw 0x00820076db3a60a0 0x80041003b6d9d305 0xf7ffe0ffffffe1fb 0x7fbfff07ffffff0f

def z611 : W := mkw 0x000000541200a800 0x10000002a0900540 0x122040f00001e008 0x4091020780000f00

def z612 : W := mkw 0x4000270369de0762 0x420001381b4ef03b 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z613 : W := mkw 0x58c32f4f6fde9f6e 0x5ac6197a7b7ef4fb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z614 : W := mkw 0x008000541bbaaa2a 0x90040002a0ddd551 0xfbfbe0fe3ffffe1d 0x6fdfdf07f1fffff0

def z615 : W := mkw 0x10000002499aeeea 0x90800000124cd777 0xfdffe00fffffffff 0x3fefff007fffffff

def z616 : W := mkw 0x40412f0b6d5e0120 0x420209785b6af009 0xe5dfbf0ffffe01f3 0xbf2efdf87ffff00f

def z617 : W := mkw 0xc1f822103ff22200 0x3e0fc11081ff9110 0xc18380003ff80000 0x0e0c1c0001ffc000

def z618 : W := mkw 0x0040000001580026 0x40020000000ac001 0x4080800000780000 0x020404000003c000

def z619 : W := mkw 0x48012f0b6c861740 0x0a4009785b6430ba 0xad5f3f0fff861ff7 0xbd6af9f87ffc30ff

def z620 : W := mkw 0xd29a7bde7f97be4a 0x3e94d3def3fcbdf2 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z621 : W := mkw 0x008000125bba266a 0x9004000092ddd133 0xeddfa00ffffe1ff7 0x3f6efd007ffff0ff

def z622 : W := mkw 0xc1fffefffff22200 0x3e0ffff7ffff9110 0xc39fbffffff80001 0xfe1cfdffffffc000

def z623 : W := mkw 0x14a28477dbfaefeb 0xd0a51423bedfd77f 0xffffe0ffffffffff 0x7fffff07ffffffff

def z624 : W := mkw 0xc4083390380f61a1 0xc620419c81c07b0d 0x36727ff03807e1fb 0xc9b393ff81c03f0f

def z625 : W := mkw 0x48c12f1b7ffe376e 0xda460978dbfff1bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z626 : W := mkw 0x002ffefff0600000 0x00017ff7ff830000 0x429ebffff8780001 0xfa14f5ffffc3c000

def z627 : W := mkw 0x48012f0b684e1560 0x424009785b4270ab 0x6cdebf0ff87e1ff7 0xbb66f5f87fc3f0ff

def z628 : W := mkw 0x0807ddefc0041540 0x00403eef7e0020aa 0x2e5c3fffc0061ff7 0xf172e1fffe0030ff

def z629 : W := mkw 0xc2187bfcbeaffaa0 0xbe10c3dfe5f57fd5 0xffffffffffffffff 0xffffffffffffffff

def z630 : W := mkw 0xd08a33f6fbbfeeea 0x9684519fb7ddff77 0xffffffffffffffff 0xffffffffffffffff

def z631 : W := mkw 0x01d7487ed7300000 0x000eba43f6b98000 0xc39fa0fffff80001 0x7e1cfd07ffffc000

def z632 : W := mkw 0xb61ed0f49201e880 0x35b0f687a4900f44 0x122040f00001e008 0x4091020780000f00

def z633 : W := mkw 0x100000000000e888 0x9080000000000744 0x102040000001e008 0x0081020000000f00

def z634 : W := mkw 0x3e2ffffff065ddc0 0x01f17fffff832eee 0x7efefffff87fffff 0xfbf7f7ffffc3ffff

def z635 : W := mkw 0xc0282230b86a60a1 0xc601411185c35305 0x76f6e0f1f87fe1fb 0x5bb7b7078fc3ff0f

def z636 : W := mkw 0x0165840100400000 0x000b2c2008020000 0x0000000000000000 0x0000000000000000

def z637 : W := mkw 0x00000010182a2020 0x8000000080c15101 0x4082800038780000 0x0a04140001c3c000

def z638 : W := mkw 0x50c22276fffaeeee 0xda861113b7ffd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z639 : W := mkw 0xc21823103e87ba00 0x3e10c11881f43dd0 0xb96340003f87fe1c 0x0dcb1a0001fc3ff0

def z640 : W := mkw 0x4420a721a86e41a1 0xc22105390d43720d 0x64d6bf01f87e01f3 0x9b26b5f80fc3f00f

def z641 : W := mkw 0xc2187bdc36051000 0x2e10c3dee1b02880 0x831b3ffe3f800001 0xec18d9fff1fc0000

def z642 : W := mkw 0x00820076dbba222a 0x90041003b6ddd111 0xc39fa0fffff80001 0x7e1cfd07ffffc000

def z643 : W := mkw 0x108200464b9aeeea 0x90841002325cd777 0xbd69400e0787fffe 0x25eb4a00703c3fff

def z644 : W := mkw 0x49d76f4f6fde1766 0x4a4ebb7a7b7ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z645 : W := mkw 0x3e87ddffd225fdc8 0x91f43eeffe912fee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z646 : W := mkw 0xc29a7bfeffb7ba00 0x3e14d3dff7fdbdd0 0xfbfffffffffffe1d 0xffdffffffffffff0

def z647 : W := mkw 0xc5f8b7b1bf7f61a1 0xc62fc5bd8dfbfb0d 0xf7f7fff1ffffe1fb 0xdfbfbfff8fffff0f

def z648 : W := mkw 0xfe187bdc3e87ffc0 0x3ff0c3dee1f43ffe 0xbf7b7ffe3f87ffff 0xedfbdbfff1fc3fff

def z649 : W := mkw 0x48010d0b488e1766 0x4a4008685a4470bb 0x2c5c3f0fc0061ff7 0xb162e1f87e0030ff

def z650 : W := mkw 0x3c07dcefc00045c0 0x01e03ee77e00022e 0x061c3fffc00001e3 0xf030e1fffe00000f

def z651 : W := mkw 0xbe2fddffd025fdc1 0x85f17eeffe812fee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z652 : W := mkw 0x58432f6feddedfe6 0x4ac2197b7f6ef6ff 0xffffffffffffffff 0xffffffffffffffff

def z653 : W := mkw 0xd0aa2276fbfaeeeb 0xd6855113b7dfd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z654 : W := mkw 0x49e7af2bedfe1766 0x4a4f3d795f6ff0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z655 : W := mkw 0xcc412f0b6ddf77e7 0xce6209785b6efbbf 0xfdffff0fffffffff 0xbfeffff87fffffff

def z656 : W := mkw 0x400022002c820200 0x0a00011001641010 0x810300003f800000 0x0c08180001fc0000

def z657 : W := mkw 0x3f7fffefe445ddc0 0x01fbffff7f222eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z658 : W := mkw 0xc40095a1880f61a1 0xc62004ad0c407b0d 0x36747ff1c007e1fb 0xd1b3a3ff8e003f0f

def z659 : W := mkw 0x48412f3bfdfe77e6 0xca420979dfeff3bf 0xffffffffffffffff 0xffffffffffffffff

def z660 : W := mkw 0x40002200284a0020 0x4200011001425001 0x4082800038780000 0x0a04140001c3c000

def z661 : W := mkw 0x3606d9ec8005d880 0x01b036cf64002ec4 0x3a787ffe0007fe1d 0xe1d3c3fff0003ff0

def z662 : W := mkw 0x1292487edfbafeea 0xb8949243f6fdd7f7 0xffffe0ffffffffff 0x7fffff07ffffffff

def z663 : W := mkw 0x3406802080004080 0x01a0340104000204 0x0000000000000000 0x0000000000000000

def z664 : W := mkw 0x94aa90f6dbbbeeeb 0x94a55487b6dddf77 0xffffe0ffffffffff 0x7fffff07ffffffff

def z665 : W := mkw 0x10c32e7ffffaeeea 0x90861973ffffd777 0xffffffffffffffff 0xffffffffffffffff

def z666 : W := mkw 0xc3df7bde7f97ba00 0x3e1efbdef3fcbdd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z667 : W := mkw 0x2e05dd8b40051540 0x01702eec5a0028aa 0x2c5c3f0fc0061ff7 0xb162e1f87e0030ff

def z668 : W := mkw 0x48412f5f7fdebf66 0x5a42097afbfef5fb 0xffffffffffffffff 0xffffffffffffffff

def z669 : W := mkw 0xc37dff8924451000 0x2e1beffc49222880 0x00001f0000000000 0x800000f800000000

def z670 : W := mkw 0x3e07ddffda87ffc0 0x11f03eeffed43ffe 0xbf7f7fffff87ffff 0xfdfbfbfffffc3fff

def z671 : W := mkw 0x3e07ddabc00555c0 0x01f03eed5e002aae 0x04041f01c00001e2 0x902020f80e00000f

def z672 : W := mkw 0x3e07ddcf40059d40 0x01f03eee7a002cea 0x08081f0e00001e04 0xa04040f8700000f0

def z673 : W := mkw 0x497dff8b6dde1766 0x4a4beffc5b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z674 : W := mkw 0x0000000241180462 0x000000001208c023 0x44848001c07801e2 0x122424000e03c00f

def z675 : W := mkw 0xc3befbfcbea7ba00 0x3e1df7dfe5f53dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z676 : W := mkw 0x0200484c00009800 0x00100242600004c0 0x0808000e00001e04 0x20404000700000f0

def z677 : W := mkw 0x3a17484e46809e40 0x39d0ba42723404f2 0x8909000e07801e04 0x24484800703c00f0

def z678 : W := mkw 0xc638ffdd3ec7bb01 0x7e31c7fee9f63dd8 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z679 : W := mkw 0xc20059cc0887ba00 0x3e1002ce60443dd0 0x3a787ffe0007fe1d 0xe1d3c3fff0003ff0

def z680 : W := mkw 0x360000000001c880 0x01b0000000000e44 0x102040000001e008 0x0081020000000f00

def z681 : W := mkw 0x41f822103ffa0226 0x4a0fc11081ffd011 0xc18380003ff80000 0x0e0c1c0001ffc000

def z682 : W := mkw 0xc428b7a1a06d41a1 0xc62145bd0d036a0d 0x44849f01c07801e2 0x922424f80e03c00f

def z683 : W := mkw 0xc028b7b1b8672000 0x060145bd8dc33900 0x72f6fff1f87fe019 0xdb97b7ff8fc3ff00

def z684 : W := mkw 0xc428b7f5baefeba1 0xd62145bfadd77f5d 0xffffffffffffffff 0xffffffffffffffff

def z685 : W := mkw 0x03fffefff7f09a00 0x381ffff7ffbf84d0 0xcb9fbffffff81e05 0xfe5cfdffffffc0f0

def z686 : W := mkw 0x01fa2276f7700000 0x000fd113b7bb8000 0xc39fa0fffff80001 0x7e1cfd07ffffc000

def z687 : W := mkw 0xc008338020050000 0x0600419c01002800 0x00001f0000000000 0x800000f800000000

def z688 : W := mkw 0xc0282711386e2121 0xc601413889c37109 0x64d6bf01f87e01f3 0x9b26b5f80fc3f00f

def z689 : W := mkw 0x0210404402008800 0x3010820220100440 0x0000000000000000 0x0000000000000000

def z690 : W := mkw 0x3e07ddefc88fffea 0x91f03eef7e447fff 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z691 : W := mkw 0x7ec7ffffffffffee 0xdbf63fffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z692 : W := mkw 0xc1ffffffff772000 0x060ffffffffbb900 0xf3ffffffffffe019 0xff9fffffffffff00

def z693 : W := mkw 0xc428b7a1a0454181 0x462145bd0d022a0c 0x36747ff1c007e1fb 0xd1b3a3ff8e003f0f

def z694 : W := mkw 0x40402b082dde1226 0x4a020158416ef091 0xe9dbbf0e3ffe1e15 0xaf4eddf871fff0f0

def z695 : W := mkw 0xd21a7bfefe87fec0 0x3e90d3dff7f43ff6 0xbf7f7fffff87ffff 0xfdfbfbfffffc3fff

def z696 : W := mkw 0x3e87ddefc395dfca 0x11f43eef7e1caefe 0xbf7d7fffc787ffff 0xf5fbebfffe3c3fff

def z697 : W := mkw 0x108200565bbaae6a 0x90841002b2ddd573 0xc98b800e3ff81e04 0x2e4c5c0071ffc0f0

def z698 : W := mkw 0xfa1f7bde7e87be40 0x3fd0fbdef3f43df2 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z699 : W := mkw 0x484023002dde1766 0x4a420118016ef0bb 0xedc380003ffe1ff6 0x0f6e1c0001fff0ff

def z700 : W := mkw 0x0000000241900642 0x00000000120c8032 0x8909000e07801e04 0x24484800703c00f0

def z701 : W := mkw 0x0420840100400101 0x4021042008020008 0x0000000000000000 0x0000000000000000

def z702 : W := mkw 0x0000118000050000 0x0000008c00002800 0x32707ff00007e019 0xc19383ff80003f00

def z703 : W := mkw 0x001ffefff6000000 0x0000fff7ffb00000 0x831f3fffff800001 0xfc18f9fffffc0000

def z704 : W := mkw 0x013cd08000000000 0x0009e68400000000 0x0000000000000000 0x0000000000000000

def z705 : W := mkw 0x10aab6f7fbfaeeea 0x908555b7bfdfd777 0xffffffffffffffff 0xffffffffffffffff

def z706 : W := mkw 0x0000040100480120 0x4000002008024009 0x44848001c07801e2 0x122424000e03c00f

def z707 : W := mkw 0x6f7dff8924451104 0x4b7beffc49222888 0x00001f0000000000 0x800000f800000000

def z708 : W := mkw 0x3ca78423c17845eb 0xc1e53c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z709 : W := mkw 0x000832b0b82a60a0 0x8000419585c15305 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z710 : W := mkw 0x000000541a8aaa20 0x10000002a0d45551 0xffffe0ffffffffff 0x7fffff07ffffffff

def z711 : W := mkw 0x3ff823103775ddc0 0x01ffc11881bbaeee 0xfde3c0003ffffffe 0x0fef1e0001ffffff

def z712 : W := mkw 0x3e47ddefc515ddc0 0x01f23eef7e28aeee 0xbf7d7fffc787ffff 0xf5fbebfffe3c3fff

def z713 : W := mkw 0x10c30423c17844ea 0x808618211e0bc227 0x44848001c07801e2 0x122424000e03c00f

def z714 : W := mkw 0x01556e0b65500000 0x000aab705b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z715 : W := mkw 0x0000260361500000 0x000001301b0a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z716 : W := mkw 0x3e06d9ec8005ddc0 0x01f036cf64002eee 0x3e787ffe0007ffff 0xe1f3c3fff0003fff

def z717 : W := mkw 0xc3e78523c9f7ba00 0x3e1f3c291e4fbdd0 0x78e4c001c07ffe1c 0x13c726000e03fff0

def z718 : W := mkw 0x060059cc0005d980 0x003002ce60002ecc 0x3e787ffe0007ffff 0xe1f3c3fff0003fff

def z719 : W := mkw 0xc0083bdc3e87ba00 0x1e0041dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z720 : W := mkw 0xf21e7bdc3e87ba00 0x3f90f3dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z721 : W := mkw 0x0028b6f5b2600000 0x000145b7ad930000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z722 : W := mkw 0xd4aab7c763d58f4b 0x56a555be3b1eac7a 0x89091f0e07801e04 0xa44848f8703c00f0

def z723 : W := mkw 0x18830423c13845ea 0x80c418211e09c22f 0x44848001c07801e2 0x122424000e03c00f

def z724 : W := mkw 0xfe000100088fffe1 0xfff0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z725 : W := mkw 0x40003b882c871200 0x0a0001dc41643890 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z726 : W := mkw 0x117dfe892ccaeeea 0x908beff449665777 0x3c605f000007fffe 0x81e302f800003fff

def z727 : W := mkw 0x82187bdc3605b800 0x3410c3dee1b02dc0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z728 : W := mkw 0xc428b7a1a06d41a1 0xc62145bd0d036a0d 0x76f4fff1c07fe1fb 0xd3b7a7ff8e03ff0f

def z729 : W := mkw 0x6c45af0b6dde1766 0x4b622d785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z730 : W := mkw 0xc33cfbdc3e87ba00 0x3e19e7dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z731 : W := mkw 0x42007bdc3e87ba00 0x1a1003dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z732 : W := mkw 0x00000022c99a46e2 0x00000001164cd237 0xffffe0ffffffffff 0x7fffff07ffffffff

def z733 : W := mkw 0xc028b7b1b86f60a0 0x860145bd8dc37b05 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z734 : W := mkw 0x40000100088e1320 0x4a00000800447099 0x2c40000000061ff6 0x01620000000030ff

def z735 : W := mkw 0x01d12e0b67500000 0x000e89705b3a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z736 : W := mkw 0x10820076d330ecc8 0x90841003b6998766 0xffffe0ffffffffff 0x7fffff07ffffffff

def z737 : W := mkw 0x05fffefff7704180 0x002ffff7ffbb820c 0xc79fbffffff801e3 0xfe3cfdffffffc00f

def z738 : W := mkw 0xc5b8b7b1ba6f61a1 0xc62dc5bd8dd37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z739 : W := mkw 0x10820032d9ba66ea 0x8084100196cdd337 0xffffe0ffffffffff 0x7fffff07ffffffff

def z740 : W := mkw 0x3f67ddefc045ddc0 0x01fb3eef7e022eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z741 : W := mkw 0x11ba0076dbbaeeea 0x908dd003b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z742 : W := mkw 0x49c72f0b6dde1766 0x4a4e39785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z743 : W := mkw 0x484023002cce1766 0x4a420118016670bb 0x2c40000000061ff6 0x01620000000030ff

def z744 : W := mkw 0x0038b6b1b6600000 0x0001c5b58db30000 0xc397bff1fff80001 0xde1cbdff8fffc000

def z745 : W := mkw 0x0028b6b1b0604080 0x000145b58d830204 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z746 : W := mkw 0x7e000100088fffee 0xdbf0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z747 : W := mkw 0x3606d5e7c005cdc0 0x01b036af3e002e6e 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z748 : W := mkw 0x00822a7ef7300000 0x00041153f7b98000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z749 : W := mkw 0x01efbebbf5700000 0x000f7df5dfab8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z750 : W := mkw 0x00412e5f77500000 0x00020972fbba8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z751 : W := mkw 0xc2000100088fba21 0xfe10000800447dd1 0x386040000007fe1c 0x01c3020000003ff0

def z752 : W := mkw 0x00000012599a2662 0x0000000092ccd133 0xffffe0ffffffffff 0x7fffff07ffffffff

def z753 : W := mkw 0xc1f822103ffa222b 0xd60fc11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z754 : W := mkw 0x00c32e2be5700000 0x000619715f2b8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z755 : W := mkw 0x3687dcffd331e888 0x91b43ee7fe998f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z756 : W := mkw 0x00affefff3700000 0x00057ff7ff9b8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z757 : W := mkw 0x3c478423c15045c0 0x01e23c211e0a822e 0x44848001c07801e2 0x122424000e03c00f

def z758 : W := mkw 0x09fffefff7701004 0x084ffff7ffbb8080 0xc39fbffffff80001 0xfe1cfdffffffc000

def z759 : W := mkw 0x006ffefff5700000 0x00037ff7ffab8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z760 : W := mkw 0xc2187f8924451100 0x6e10c3fc49222888 0x00001f0000000000 0x800000f800000000

def z761 : W := mkw 0x7646f2e4addbcaa6 0x4bb23797256ede55 0xd3a3c0f03ff9e008 0x4e9d1e0781ffcf00

def z762 : W := mkw 0x10c3084e47908e4a 0x10861842723c8472 0x8909000e07801e04 0x24484800703c00f0

def z763 : W := mkw 0x0047ae2be5500000 0x00023d715f2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z764 : W := mkw 0xc02822103cea2221 0xce01411081e75111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z765 : W := mkw 0x909a0076dbbaeeea 0xb484d003b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z766 : W := mkw 0xc428b7b1b8ef73a1 0xce2145bd8dc77b9d 0x7ef6fff1f87fffff 0xdbf7b7ff8fc3ffff

def z767 : W := mkw 0x01c72e0b65500000 0x000e39705b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z768 : W := mkw 0xc428b7b1b8ef63a7 0xce2145bd8dc77b1d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z769 : W := mkw 0xc028221038ea2227 0xce01411081c75111 0x4082800038780000 0x0a04140001c3c000

def z770 : W := mkw 0xc00837b1b86f61a0 0xc60041bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z771 : W := mkw 0xcc000100088f1767 0x4e600008004478bb 0x2c40000000061ff6 0x01620000000030ff

def z772 : W := mkw 0x821859dc1a87ba00 0x3410c2cee0d43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z773 : W := mkw 0x3e17ddefc405ddc0 0x29f0beef7e202eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z774 : W := mkw 0x58000100088edfe6 0x4ac00008004476ff 0x3c6040000007fffe 0x01e3020000003fff

def z775 : W := mkw 0x48012f0b6cce1760 0x4a4009785b6670bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z776 : W := mkw 0x020059ce40059c40 0x001002ce72002ce2 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z777 : W := mkw 0x404022103dfa2226 0xca02011081efd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z778 : W := mkw 0x03fffefff7709800 0x001ffff7ffbb84c0 0xcb9fbffffff81e05 0xfe5cfdffffffc0f0

def z779 : W := mkw 0x08011d8b40051540 0x004008ec5a0028aa 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z780 : W := mkw 0x49bed1f49aae1766 0x4a4df68fa4d570bb 0x2e4000f000061ff6 0x41720007800030ff

def z781 : W := mkw 0x10820076dbb2eec0 0x10841003b6dd9776 0xffffe0ffffffffff 0x7fffff07ffffffff

def z782 : W := mkw 0x10020066c110ccc0 0x0080100336088666 0xffffe0ffffffffff 0x7fffff07ffffffff

def z783 : W := mkw 0xea1d7bdc3e87ba00 0x3f50ebdee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z784 : W := mkw 0xd6000100088fffeb 0xfeb0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z785 : W := mkw 0x00597e8b65500000 0x0002cbf45b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z786 : W := mkw 0x3647feefe551c880 0x01b23ff77f2a8e44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z787 : W := mkw 0xcd7dff8924451105 0x4e6beffc49222888 0x00001f0000000000 0x800000f800000000

def z788 : W := mkw 0x3f57ddefc405ddc0 0x01fabeef7e202eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z789 : W := mkw 0x4028b7b1b86e61a0 0xc20145bd8dc3730d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z790 : W := mkw 0xd29a7baae53d54ea 0xae94d3dd5729eaa7 0x44849f01c07801e2 0x922424f80e03c00f

def z791 : W := mkw 0x18430423c15845e6 0x40c218211e0ac22f 0x44848001c07801e2 0x122424000e03c00f

def z792 : W := mkw 0x2bfffefff7701000 0x015ffff7ffbb8080 0xc39fbffffff80001 0xfe1cfdffffffc000

def z793 : W := mkw 0x48012f0b6d9e1762 0x0a4009785b6cf0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z794 : W := mkw 0xc4000100088f63a1 0xfe20000800447b1d 0x346040000007e1fa 0x01a3020000003f0f

def z795 : W := mkw 0x37fffefff771e888 0x91bffff7ffbb8f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z796 : W := mkw 0xc428b7b1baef63a1 0xd62145bd8dd77b1d 0xf7f7fff1ffffe1fb 0xdfbfbfff8fffff0f

def z797 : W := mkw 0x3e47ddefc405ddc4 0x09f23eef7e202eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z798 : W := mkw 0x0040260125500000 0x00020130092a8000 0xc197bf01fff80001 0x9e0cbdf80fffc000

def z799 : W := mkw 0x01e7ae7ff7700000 0x000f3d73ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z800 : W := mkw 0x93fffefff771e888 0xb49ffff7ffbb8f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z801 : W := mkw 0xc428b7b1bcef63a1 0xce2145bd8de77b1d 0xf7f7fff1ffffe1fb 0xdfbfbfff8fffff0f

def z802 : W := mkw 0x3e87ddefc115ddca 0x01f43eef7e08aeee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z803 : W := mkw 0x02005dcd00059900 0x001002ee68002cc8 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z804 : W := mkw 0x3ffffefff770ddc0 0x01fffff7ffbb86ee 0xcf9fbffffff81fe7 0xfe7cfdffffffc0ff

def z805 : W := mkw 0x82187adc3e83aa00 0x3410c3d6e1f41d50 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z806 : W := mkw 0x7a07494e488e9f66 0x4bd03a4a724474fb 0x2c48000e00061ff6 0x21624000700030ff

def z807 : W := mkw 0x3e030d6fc005ddc0 0x01f0186b7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z808 : W := mkw 0x3e27ddefc045ddc1 0x41f13eef7e022eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z809 : W := mkw 0xc2187bdc3e07b800 0x0610c3dee1f03dc0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z810 : W := mkw 0xb7bed0f49221e881 0x85bdf687a4910f44 0x122040f00001e008 0x4091020780000f00

def z811 : W := mkw 0xc0187bdc3e873200 0x0e00c3dee1f43990 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z812 : W := mkw 0x821859dc1685ba00 0x3c10c2cee0b42dd0 0xbb797ffe0787fe1d 0xe5dbcbfff03c3ff0

def z813 : W := mkw 0x01df7edf77500000 0x000efbf6fbba8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z814 : W := mkw 0x0630cc6d86e8dba1 0xf83186636c3746dd 0xcd8d800fc7f81fe6 0x366c6c007e3fc0ff

def z815 : W := mkw 0xcc69b7b1b86f61a5 0xc6634dbd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z816 : W := mkw 0x1a035defc005ddc0 0x00d01aef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z817 : W := mkw 0x7e07ddefc005ddc4 0x4bf03eef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z818 : W := mkw 0x01fffefdb7700000 0x000ffff7edbb8000 0xc3839ff03ff80000 0xce1c1cff81ffc000

def z819 : W := mkw 0x3e47ddefc155ddc0 0x01f23eef7e0aaeee 0x7efcffffc07fffff 0xf3f7e7fffe03ffff

def z820 : W := mkw 0xc008339038872200 0x0600419c81c43910 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z821 : W := mkw 0x00187adc36008800 0x0000c3d6e1b00440 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z822 : W := mkw 0x96bad0f49221e889 0xb4b5d687a4910f44 0x122040f00001e008 0x4091020780000f00

def z823 : W := mkw 0x009ffefff7300000 0x0004fff7ffb98000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z824 : W := mkw 0xc408b7b1b84f61a0 0x462045bd8dc27b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z825 : W := mkw 0x8a5954d75359ad66 0x7452caa6ba9acd6b 0x56a4c0f1c079e1ea 0x52b526078e03cf0f

def z826 : W := mkw 0x58020166c88edfe6 0x4ac0100b364476ff 0x3e7c60ffc007ffff 0x71f3e307fe003fff

def z827 : W := mkw 0x0028b6b3f1700000 0x000145b59f8b8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z828 : W := mkw 0x01f97edf77700000 0x000fcbf6fbbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z829 : W := mkw 0x00002e0924400000 0x0000017049220000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z830 : W := mkw 0x01fffefff7700440 0x000ffff7ffbb8022 0xefdfbffffffe1ff7 0xff7efdfffffff0ff

def z831 : W := mkw 0x4c000100088f57e6 0x4a60000800447abf 0x3c6040000007fffe 0x01e3020000003fff

def z832 : W := mkw 0x1082084e47909e4a 0x18841042723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z833 : W := mkw 0x3e05dda98005ddc0 0x01f02eed4c002eee 0x3e747ff1c007ffff 0xd1f3a3ff8e003fff

def z834 : W := mkw 0xef7dff8924451101 0x477beffc49222888 0x00001f0000000000 0x800000f800000000

def z835 : W := mkw 0x2e85dd991bbf332a 0x91742eecc8ddf999 0xc1839f003ff80000 0x8e0c1cf801ffc000

def z836 : W := mkw 0x00800032dbba66ea 0x9004000196ddd337 0xffffe0ffffffffff 0x7fffff07ffffffff

def z837 : W := mkw 0x50000100088eefea 0xd28000080044777f 0x3c6040000007fffe 0x01e3020000003fff

def z838 : W := mkw 0xc2187bdc3e8fba26 0x7e10c3dee1f47dd1 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z839 : W := mkw 0x020059cc08879a00 0x001002ce60443cd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z840 : W := mkw 0x01befafef7300000 0x000df7d7f7b98000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z841 : W := mkw 0x0e01ddefc005ddc0 0x00700eef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z842 : W := mkw 0xc07822103ffa2227 0xfe03c11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z843 : W := mkw 0x11964076dbbaeeea 0x908cb203b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z844 : W := mkw 0x017dfedf77500000 0x000beff6fbba8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z845 : W := mkw 0x000011d41a87aa00 0x1000008ea0d43d50 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z846 : W := mkw 0x10432e6fe550ccc0 0x008219737f2a8666 0xffffffffffffffff 0xffffffffffffffff

def z847 : W := mkw 0x01fffeabe5700000 0x000ffff55f2b8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z848 : W := mkw 0x00516e4f67500000 0x00028b727b3a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z849 : W := mkw 0x82597edf7751a800 0x3412cbf6fbba8d40 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z850 : W := mkw 0xc028b7b1b86f2120 0x460145bd8dc37909 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z851 : W := mkw 0x01f82a1837700000 0x000fc150c1bb8000 0xc19bbf0e3ff80001 0xae0cddf871ffc000

def z852 : W := mkw 0x3e87ddefc135ddc0 0x01f43eef7e09aeee 0x7efcffffc07fffff 0xf3f7e7fffe03ffff

def z853 : W := mkw 0xcc28b7b1b86f71a5 0xce6145bd8dc37b8d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z854 : W := mkw 0xee3dff8924451101 0x6f71effc49222888 0x00001f0000000000 0x800000f800000000

def z855 : W := mkw 0xca597bdc3e87ba04 0x3e52cbdee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z856 : W := mkw 0x40402f092dde1326 0x4a020178496ef099 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z857 : W := mkw 0x3f3fddefc005ddc0 0x01f9feef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z858 : W := mkw 0xc2083b983c87ba00 0x3e1041dcc1e43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z859 : W := mkw 0x3a97484e47909e4a 0x39d4ba42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z860 : W := mkw 0xfa2f6a5e786abc61 0xc7d17b52f3c355e3 0x488a800e38781e04 0x2a44540071c3c0f0

def z861 : W := mkw 0xc4a8b7b1ba6f61a9 0xd62545bd8dd37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z862 : W := mkw 0x00002a5c3e82aa00 0x10000152e1f41550 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z863 : W := mkw 0x18000100088effea 0x90c00008004477ff 0x3c6040000007fffe 0x01e3020000003fff

def z864 : W := mkw 0xc428bf8924451101 0x4e2145fc49222888 0x00001f0000000000 0x800000f800000000

def z865 : W := mkw 0x00822677f3700000 0x00041133bf9b8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z866 : W := mkw 0x020059dc12059800 0x001002cee0902cc0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z867 : W := mkw 0xc428b7b1b8ef63ab 0xd62145bd8dc77b1d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z868 : W := mkw 0xc2187bdc3e8fba21 0xfe10c3dee1f47dd1 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z869 : W := mkw 0x08412e0b6dda1666 0x084209705b6ed0b3 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z870 : W := mkw 0x3e17ddefc605ddc0 0x01f0beef7e302eee 0xbf7d7fffc787ffff 0xf5fbebfffe3c3fff

def z871 : W := mkw 0x4801090a488e1766 0x4a400848524470bb 0x2c48000e00061ff6 0x21624000700030ff

def z872 : W := mkw 0x3a87484e41109c4a 0x01d43a42720884e2 0x0808000e00001e04 0x20404000700000f0

def z873 : W := mkw 0x33fffefff7708800 0x019ffff7ffbb8440 0xc39fbffffff80001 0xfe1cfdffffffc000

def z874 : W := mkw 0x18c30076dbbaeeee 0x90c61803b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z875 : W := mkw 0x08412f0b6dde1762 0x004209785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z876 : W := mkw 0x08000100088e1762 0x00400008004470bb 0x2c40000000061ff6 0x01620000000030ff

def z877 : W := mkw 0x93bed0f49221e888 0xb49df687a4910f44 0x122040f00001e008 0x4091020780000f00

def z878 : W := mkw 0x50000100088efeea 0x9a800008004477f7 0x3c6040000007fffe 0x01e3020000003fff

def z879 : W := mkw 0x3e07dded8005ddc0 0x01f03eef6c002eee 0x3e605ff00007fffe 0xc1f302ff80003fff

def z880 : W := mkw 0xfe000100088fffe7 0xcff0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z881 : W := mkw 0x3bd7484e47909e4a 0x11deba42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z882 : W := mkw 0x00c12e1b77700000 0x00060970dbbb8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z883 : W := mkw 0x00187ade77100000 0x0000c3d6f3b88000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z884 : W := mkw 0xc438b7b1be6f61a1 0xc621c5bd8df37b0d 0xf7f7fff1ffffe1fb 0xdfbfbfff8fffff0f

def z885 : W := mkw 0x3a47484e45109c40 0x01d23a42722884e2 0x8909000e07801e04 0x24484800703c00f0

def z886 : W := mkw 0x0c07ddefc00555c0 0x00603eef7e002aae 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z887 : W := mkw 0xd0820076dbbaeeea 0xbe841003b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z888 : W := mkw 0xfc1fa633fe8267c0 0x3fe0fd319ff4133e 0x85070001ff8001e2 0x1c2838000ffc000f

def z889 : W := mkw 0x48410102499e1766 0x4a420808124cf0bb 0x2c40000000061ff6 0x01620000000030ff

def z890 : W := mkw 0x3ac7484e47909e4e 0x19d63a42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z891 : W := mkw 0x3de78423c17845e1 0xc1ef3c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z892 : W := mkw 0x3e019dabc005ddc0 0x01f00ced5e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z893 : W := mkw 0x040095a1804d41a0 0x402004ad0c026a0d 0x76f4fff1c07fe1fb 0xd3b7a7ff8e03ff0f

def z894 : W := mkw 0x03fffefff7708800 0x301ffff7ffbb8440 0xc39fbffffff80001 0xfe1cfdffffffc000

def z895 : W := mkw 0x08412e0b65501440 0x004209705b2a80a2 0xc99fbf0ffff81e05 0xbe4cfdf87fffc0f0

def z896 : W := mkw 0x01f7ee6fe7700000 0x000fbf737f3b8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z897 : W := mkw 0xc2387bdc3ec7ba01 0x7e11c3dee1f63dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z898 : W := mkw 0xee5dff8924451104 0x6f72effc49222888 0x00001f0000000000 0x800000f800000000

def z899 : W := mkw 0x11fffefff7708c40 0x008ffff7ffbb8462 0xcb9fbffffff81e05 0xfe5cfdffffffc0f0

def z900 : W := mkw 0x00a8b6b1b3700000 0x000545b58d9b8000 0xc397bff1fff80001 0xde1cbdff8fffc000

def z901 : W := mkw 0xc0187adc3e82aa00 0x3e00c3d6e1f41550 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z902 : W := mkw 0x4800270369de1766 0x4a4001381b4ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z903 : W := mkw 0x04208423c17845e3 0xc02104211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z904 : W := mkw 0x0068b6b1b5700000 0x000345b58dab8000 0xc397bff1fff80001 0xde1cbdff8fffc000

def z905 : W := mkw 0x09fffefff7700104 0x404ffff7ffbb8008 0xc39fbffffff80001 0xfe1cfdffffffc000

def z906 : W := mkw 0x58000100088e57ee 0xcac00008004472bf 0x2c40000000061ff6 0x01620000000030ff

def z907 : W := mkw 0x404027036dde0766 0x4a0201381b6ef03b 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z908 : W := mkw 0x8428b6b1b86b60a1 0x842145b58dc35b05 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z909 : W := mkw 0x10020076daaaeee0 0x90801003b6d55777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z910 : W := mkw 0x10820076db3aece0 0x80841003b6d9d767 0xffffe0ffffffffff 0x7fffff07ffffffff

def z911 : W := mkw 0x1002096ec004dcc0 0x0080104b760026e6 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z912 : W := mkw 0x40412e0b65500004 0x4a0209705b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z913 : W := mkw 0x40402b0a6dde1666 0x4a020158536ef0b3 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z914 : W := mkw 0x10aa90f49220e888 0x90855487a4910744 0x122040f00001e008 0x4091020780000f00

def z915 : W := mkw 0x01792e0b65500000 0x000bc9705b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z916 : W := mkw 0xce79ff8924451105 0x6e73cffc49222888 0x00001f0000000000 0x800000f800000000

def z917 : W := mkw 0x3dfffefff770cdc0 0x01effff7ffbb866e 0xffffffffffffffff 0xffffffffffffffff

def z918 : W := mkw 0x03fffefff7701000 0x281ffff7ffbb8080 0xc39fbffffff80001 0xfe1cfdffffffc000

def z919 : W := mkw 0x1c039defc005ddc0 0x00e01cef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z920 : W := mkw 0x87fffefff771e881 0xb43ffff7ffbb8f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z921 : W := mkw 0x00010c0b499a0662 0x000008605a4cd033 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z922 : W := mkw 0x10820423c17845ea 0xc08410211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z923 : W := mkw 0x48412f0b6d5e1560 0x424209785b6af0ab 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z924 : W := mkw 0xe62cf7b1b86f61a1 0xc73167bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z925 : W := mkw 0x008a32f6f3300000 0x00045197b7998000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z926 : W := mkw 0x3e820176d335ddc0 0x01f4100bb699aeee 0xffffe0ffffffffff 0x7fffff07ffffffff

def z927 : W := mkw 0xb7bed0f49221e880 0x35bdf687a4910f44 0x122040f00001e008 0x4091020780000f00

def z928 : W := mkw 0x3c47ae2be55045c0 0x01e23d715f2a822e 0xc59fbf0ffff801e3 0xbe2cfdf87fffc00f

def z929 : W := mkw 0xca412f0b6ddf1766 0x6e5209785b6ef8bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z930 : W := mkw 0x85fffefff7710001 0x042ffff7ffbb8800 0xc39fbffffff80001 0xfe1cfdffffffc000

def z931 : W := mkw 0xc3b87bdc3ea7ba00 0x3e1dc3dee1f53dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z932 : W := mkw 0x01f9bebbf7700000 0x000fcdf5dfbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z933 : W := mkw 0x100258eec000ccc0 0x008012c776000666 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z934 : W := mkw 0xc5d7494e4f1f61a1 0xc62eba4a7278fb0d 0xb569400e0787e1fa 0x25ab4a00703c3f0f

def z935 : W := mkw 0x40002721a84e41a0 0x420001390d42720d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z936 : W := mkw 0xc468b7b1bc6f61a5 0xce2345bd8de37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z937 : W := mkw 0x40000100088e1226 0x4a00000800447091 0x2840000000061e14 0x01420000000030f0

def z938 : W := mkw 0xc2187b983c873200 0x2e10c3dcc1e43990 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z939 : W := mkw 0x0a41484e45909e46 0x08520a42722c84f2 0x8909000e07801e04 0x24484800703c00f0

def z940 : W := mkw 0x2e45ff8924451100 0x01722ffc49222888 0x00001f0000000000 0x800000f800000000

def z941 : W := mkw 0x842890f49221e881 0x94214487a4910f44 0x122040f00001e008 0x4091020780000f00

def z942 : W := mkw 0xb6aed0f49221e889 0x95b57687a4910f44 0x122040f00001e008 0x4091020780000f00

def z943 : W := mkw 0x842895b1906d61a1 0xc42144ad8c836b0d 0x76f4fff1c07fe1fb 0xd3b7a7ff8e03ff0f

def z944 : W := mkw 0xc4000100088f73a1 0xce20000800447b9d 0x3c6040000007fffe 0x01e3020000003fff

def z945 : W := mkw 0x0079fefff7700000 0x0003cff7ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z946 : W := mkw 0xc40833b0b82f61a1 0xc620419d85c17b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z947 : W := mkw 0x01bef6f7f3700000 0x000df7b7bf9b8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z948 : W := mkw 0x3a476e4f65509c40 0x01d23b727b2a84e2 0xc99fbf0ffff81e05 0xbe4cfdf87fffc0f0

def z949 : W := mkw 0x588201749aaeffee 0xdac4100ba4d577ff 0x3e6040f00007fffe 0x41f3020780003fff

def z950 : W := mkw 0xc2002b5c3e87ba00 0x3e10015ae1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z951 : W := mkw 0x021059cc06059800 0x001082ce60302cc0 0xbb797ffe0787fe1d 0xe5dbcbfff03c3ff0

def z952 : W := mkw 0xc2187bdc3ecfba20 0x7e10c3dee1f67dd1 0xfbfbfffe3ffffe1d 0xefdfdffff1fffff0

def z953 : W := mkw 0x87bed0f49221e881 0xb43df687a4910f44 0x122040f00001e008 0x4091020780000f00

def z954 : W := mkw 0x3c878423c11045ca 0x01e43c211e08822e 0x04040001c00001e2 0x102020000e00000f

def z955 : W := mkw 0x48000100088e1326 0x4a40000800447099 0x0000000000000000 0x0000000000000000

def z956 : W := mkw 0x01f8fefdb7700000 0x000fc7f7edbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z957 : W := mkw 0x00692e1b75700000 0x00034970dbab8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z958 : W := mkw 0x48000102488e1766 0x4a400008124470bb 0x2c5c200fc0061ff7 0x3162e1007e0030ff

def z959 : W := mkw 0xc4000100088f67e3 0xc620000800447b3f 0x3c6040000007fffe 0x01e3020000003fff

def z960 : W := mkw 0xc21059cc0e87ba00 0x3e1082ce60743dd0 0xbb797ffe0787fe1d 0xe5dbcbfff03c3ff0

def z961 : W := mkw 0x01fdfe9b77700000 0x000feff4dbbb8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z962 : W := mkw 0xc0183b983e873200 0x3e00c1dcc1f43990 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z963 : W := mkw 0x7c000100088e57e6 0x4be00008004472bf 0x2c40000000061ff6 0x01620000000030ff

def z964 : W := mkw 0x8c6998bad5b176c7 0x8c634cc5d6ad8bb6 0x9b2940fe0781fe0c 0x64d94a07f03c0ff0

def z965 : W := mkw 0x00002631b86a60a0 0x800001318dc35305 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z966 : W := mkw 0xc02822103aea2221 0xd601411081d75111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z967 : W := mkw 0x408022103fba222a 0x9a04011081fdd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z968 : W := mkw 0x10020567c004cdc0 0x0080102b3e00266e 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z969 : W := mkw 0x08412e0b65500446 0x004209705b2a8022 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z970 : W := mkw 0x49556f0b6dde1766 0x4a4aab785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z971 : W := mkw 0x3e06d5e58005ddc0 0x01f036af2c002eee 0x3e747ff1c007ffff 0xd1f3a3ff8e003fff

def z972 : W := mkw 0x12000100088ffeea 0x9090000800447ff7 0x3c6040000007fffe 0x01e3020000003fff

def z973 : W := mkw 0x00000503499e0762 0x000000281a4cf03b 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z974 : W := mkw 0xc1fffefff7700000 0x2e0ffff7ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z975 : W := mkw 0x3fc7ddefc115ddc0 0x01fe3eef7e08aeee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z976 : W := mkw 0x08412e0b6dda0766 0x404209705b6ed03b 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z977 : W := mkw 0x10020076db9aeee2 0x10801003b6dcd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z978 : W := mkw 0x128250f49221e888 0x90941287a4910f44 0x122040f00001e008 0x4091020780000f00

def z979 : W := mkw 0x008000749bbaeaaa 0x90040003a4ddd755 0xffffe0ffffffffff 0x7fffff07ffffffff

def z980 : W := mkw 0xc400b7a1a84f61a1 0xc62005bd0d427b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z981 : W := mkw 0xfe07ddefc005ddc0 0x2ff03eef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z982 : W := mkw 0x008294f7d3300000 0x000414a7be998000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z983 : W := mkw 0x00387adc36600000 0x0001c3d6e1b30000 0xc39bbffe3ff80001 0xee1cddfff1ffc000

def z984 : W := mkw 0x12924076dbbaeeea 0xb0949203b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z985 : W := mkw 0x58c32f7db664f98c 0xdac6197bedb327cc 0x12205ff00001e008 0xc09102ff80000f00

def z986 : W := mkw 0x3e015dcf4005ddc0 0x01f00aee7a002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z987 : W := mkw 0xfe000100088fffea 0xbff0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z988 : W := mkw 0x0007dcefc1100000 0x00003ee77e088000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z989 : W := mkw 0x020059ec8005d880 0x001002cf64002ec4 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z990 : W := mkw 0xc1f822103ffa2227 0xce0fc11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z991 : W := mkw 0x01efb6f7f3700000 0x000f7db7bf9b8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z992 : W := mkw 0xee28b7b1b86f71a1 0xc77145bd8dc37b8d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z993 : W := mkw 0xc8412f0b6ddf3766 0x4e4209785b6ef9bb 0xfdffff0fffffffff 0xbfeffff87fffffff

def z994 : W := mkw 0x42106b5c3e86ba00 0x3a10835ae1f435d0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z995 : W := mkw 0xc4000100088f63a7 0xce20000800447b1d 0x346040000007e1fa 0x01a3020000003f0f

def z996 : W := mkw 0x0c418423c15845e6 0x40620c211e0ac22f 0x44848001c07801e2 0x122424000e03c00f

def z997 : W := mkw 0x4c000100088e57e7 0xca600008004472bf 0x2c40000000061ff6 0x01620000000030ff

def z998 : W := mkw 0x00c022103ffa222a 0x9006011081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z999 : W := mkw 0x0bd7484e47909e46 0x385eba42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1000 : W := mkw 0x94aab6f7f371e889 0x94a555b7bf9b8f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1001 : W := mkw 0x40000100088e1662 0x0a000008004470b3 0x2c40000000061ff6 0x01620000000030ff

def z1002 : W := mkw 0x060095a18005d980 0x003004ad0c002ecc 0x3e747ff1c007ffff 0xd1f3a3ff8e003fff

def z1003 : W := mkw 0xc01822103e8a2226 0x7e00c11081f45111 0x810300003f800000 0x0c08180001fc0000

def z1004 : W := mkw 0x3c878423c13045c0 0x01e43c211e09822e 0x44848001c07801e2 0x122424000e03c00f

def z1005 : W := mkw 0x10020066c99aeeea 0x90801003364cd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1006 : W := mkw 0x01ffb6b3f7700000 0x000ffdb59fbb8000 0xc397bff1fff80001 0xde1cbdff8fffc000

def z1007 : W := mkw 0x02187bdc3e87ba00 0x1010c3dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1008 : W := mkw 0x100294e7c000ccc0 0x008014a73e000666 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1009 : W := mkw 0xc428b7a1a84f41a1 0x462145bd0d427a0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1010 : W := mkw 0x01f87a9837700000 0x000fc3d4c1bb8000 0xc1839f003ff80000 0x8e0c1cf801ffc000

def z1011 : W := mkw 0x2e05ddabc00555c0 0x01702eed5e002aae 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1012 : W := mkw 0x1883084e43909e4a 0x10c41842721c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1013 : W := mkw 0x821850f49221e880 0xb410c287a4910f44 0x122040f00001e008 0x4091020780000f00

def z1014 : W := mkw 0x37bed0f49221e888 0x91bdf687a4910f44 0x122040f00001e008 0x4091020780000f00

def z1015 : W := mkw 0x40000100088e0762 0x420000080044703b 0x2c40000000061ff6 0x01620000000030ff

def z1016 : W := mkw 0x0069be8b65500000 0x00034df45b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1017 : W := mkw 0x48002b0a6d9e1766 0x4a400158536cf0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1018 : W := mkw 0x02007bcc24059800 0x001003de61202cc0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1019 : W := mkw 0x0165ae0b65500000 0x000b2d705b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1020 : W := mkw 0x40002302699e0662 0x02000118134cf033 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1021 : W := mkw 0x19e78423c17845ee 0xc0cf3c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z1022 : W := mkw 0x0a0059cc00059d40 0x005002ce60002cea 0x3e787ffe0007ffff 0xe1f3c3fff0003fff

def z1023 : W := mkw 0x00db7efff7700000 0x0006dbf7ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1024 : W := mkw 0xc53cf7b1b86f61a1 0xc629e7bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1025 : W := mkw 0x15e78423c17845eb 0xc0af3c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z1026 : W := mkw 0xcb7dff8924451104 0x6e5beffc49222888 0x00001f0000000000 0x800000f800000000

def z1027 : W := mkw 0x4000270128ce0320 0x4200013809467019 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1028 : W := mkw 0x400023543a86aa00 0x1200011aa1d43550 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1029 : W := mkw 0xc8412f0b6dde3767 0xce4209785b6ef1bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1030 : W := mkw 0xc408b7b1b82f61a0 0x862045bd8dc17b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1031 : W := mkw 0x01f92e1937700000 0x000fc970c9bb8000 0xc1839f003ff80000 0x8e0c1cf801ffc000

def z1032 : W := mkw 0x005ffefff7500000 0x0002fff7ffba8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1033 : W := mkw 0x01fa7afef7700000 0x000fd3d7f7bb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1034 : W := mkw 0xc56db7b1b86f61a1 0xc62b6dbd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1035 : W := mkw 0x82187adc3681ba00 0x3c10c3d6e1b40dd0 0x9b3b7ffe3f81fe0d 0xecd9dbfff1fc0ff0

def z1036 : W := mkw 0x00412e0b65500440 0x000209705b2a8022 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1037 : W := mkw 0x404022103fda2226 0x5a02011081fed111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1038 : W := mkw 0x00417ecf65500000 0x00020bf67b2a8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1039 : W := mkw 0xc02833b0b86f60a1 0xc601419d85c37b05 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1040 : W := mkw 0x95fffefff771e889 0x94affff7ffbb8f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1041 : W := mkw 0x05fffefff7714080 0x002ffff7ffbb8a04 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1042 : W := mkw 0x8469bebbf5716081 0x84234df5dfab8b04 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1043 : W := mkw 0x10c32e7ff770e888 0x90861973ffbb8744 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1044 : W := mkw 0x000832d43a82aa00 0x10004196a1d41550 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1045 : W := mkw 0x00c32e4f67500000 0x000619727b3a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1046 : W := mkw 0x3606dded8005d980 0x01b036ef6c002ecc 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1047 : W := mkw 0x3e0759ce4005ddc0 0x01f03ace72002eee 0x3e787ffe0007ffff 0xe1f3c3fff0003fff

def z1048 : W := mkw 0x01fffefff7708800 0x000ffff7ffbb8440 0xfbfffffffffffe1d 0xffdffffffffffff0

def z1049 : W := mkw 0x042095a180654180 0x002104ad0c032a0c 0x76f4fff1c07fe1fb 0xd3b7a7ff8e03ff0f

def z1050 : W := mkw 0x3e87ddefc315ddc0 0x01f43eef7e18aeee 0xbf7d7fffc787ffff 0xf5fbebfffe3c3fff

def z1051 : W := mkw 0x00402a0825500000 0x00020150412a8000 0xc19bbf0e3ff80001 0xae0cddf871ffc000

def z1052 : W := mkw 0xc8692f0b6dde1767 0x4e4349785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1053 : W := mkw 0x01fb2e7ff7700000 0x000fd973ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1054 : W := mkw 0x3606d9eec005dcc0 0x01b036cf76002ee6 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1055 : W := mkw 0x08412e0b65500540 0x004209705b2a802a 0xc59fbf0ffff801e3 0xbe2cfdf87fffc00f

def z1056 : W := mkw 0x0400b7a1a0454180 0x002005bd0d022a0c 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1057 : W := mkw 0xc428b3b0b82f60a1 0x8621459d85c17b05 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1058 : W := mkw 0x00000531982e61a0 0x800000298cc1730d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1059 : W := mkw 0x11d7484e47108c40 0x008eba4272388462 0x8909000e07801e04 0x24484800703c00f0

def z1060 : W := mkw 0x484109080c8e1766 0x4a420848406470bb 0x2c40000000061ff6 0x01620000000030ff

def z1061 : W := mkw 0x10020076d9baeee2 0x80801003b6cdd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1062 : W := mkw 0x3e07ddefc115ddc0 0x01f03eef7e08aeee 0xffffffffffffffff 0xffffffffffffffff

def z1063 : W := mkw 0xc21873d43a87aa00 0x3610c39ea1d43d50 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1064 : W := mkw 0xc3787bdc3ec7ba00 0x3e1bc3dee1f63dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1065 : W := mkw 0x3686d0f49221c880 0x01b43687a4910e44 0x122040f00001e008 0x4091020780000f00

def z1066 : W := mkw 0xca187bdc3e87bb04 0x7e50c3dee1f43dd8 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1067 : W := mkw 0x40002711384e2120 0x4200013889c27109 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1068 : W := mkw 0xc4002731b86f61a1 0xc62001398dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1069 : W := mkw 0xcc2891b098af77e7 0xce61448d84c57bbf 0x3e6040f00007fffe 0x41f3020780003fff

def z1070 : W := mkw 0x40002f0b6dde1762 0x4a0001785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1071 : W := mkw 0x017dfefdb6600000 0x000beff7edb30000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1072 : W := mkw 0x2dfffefff7700100 0x016ffff7ffbb8008 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1073 : W := mkw 0x148290f49221e888 0x90a41487a4910f44 0x122040f00001e008 0x4091020780000f00

def z1074 : W := mkw 0x81fffefff7712000 0x040ffff7ffbb8900 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1075 : W := mkw 0xc2000100088fbb20 0x7e10000800447dd9 0x3c6040000007fffe 0x01e3020000003fff

def z1076 : W := mkw 0x08010d0b41141540 0x004008685a08a0aa 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1077 : W := mkw 0x00002a0a6d9a0662 0x00000150536cd033 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1078 : W := mkw 0xc6187bdc3e87bb01 0x7e30c3dee1f43dd8 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1079 : W := mkw 0x3e86d1f49aafffea 0x91f4368fa4d57fff 0x3e6040f00007fffe 0x41f3020780003fff

def z1080 : W := mkw 0xce000100088fffe7 0xfe70000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z1081 : W := mkw 0x3cc78423c17845ee 0xc1e63c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z1082 : W := mkw 0xfe000100088fffe6 0x7ff0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z1083 : W := mkw 0x05fffefff7704081 0x802ffff7ffbb8204 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1084 : W := mkw 0x4400b7b1b86f61a0 0xc22005bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1085 : W := mkw 0x01e7feefe5700000 0x000f3ff77f2b8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1086 : W := mkw 0x3c079dabc00555c0 0x01e03ced5e002aae 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1087 : W := mkw 0x00412e3bf5700000 0x00020971dfab8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1088 : W := mkw 0xc8000100088e3767 0xce400008004471bb 0x2c40000000061ff6 0x01620000000030ff

def z1089 : W := mkw 0x00010c0b41100000 0x000008605a088000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1090 : W := mkw 0xc2587bdc3ec7ba04 0x7e12c3dee1f63dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1091 : W := mkw 0x08412e0b65d81766 0x484209705b2ec0bb 0xcd9fbf0ffff81fe7 0xbe6cfdf87fffc0ff

def z1092 : W := mkw 0x10a28423c17844ea 0x808514211e0bc227 0x44848001c07801e2 0x122424000e03c00f

def z1093 : W := mkw 0xd0000100088feeea 0x9680000800447f77 0x3c6040000007fffe 0x01e3020000003fff

def z1094 : W := mkw 0xc5aeb7b1b86f61a1 0xc62d75bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1095 : W := mkw 0xca000100088f1766 0x6e500008004478bb 0x2c40000000061ff6 0x01620000000030ff

def z1096 : W := mkw 0x3e17ddefc205ddc0 0x31f0beef7e102eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1097 : W := mkw 0x10820076d3b0ceca 0x10841003b69d8676 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1098 : W := mkw 0x00000076dbbaeee2 0x90000003b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1099 : W := mkw 0xc2187bdc36059800 0x2e10c3dee1b02cc0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1100 : W := mkw 0xc428b7b1b8ef63a1 0xfe2145bd8dc77b1d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1101 : W := mkw 0x11fffefff770c880 0x008ffff7ffbb8644 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1102 : W := mkw 0x08010d4f40049d40 0x0040086a7a0024ea 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1103 : W := mkw 0x3c678423c17845e7 0xc1e33c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z1104 : W := mkw 0x3ffffefff771cdc0 0x01fffff7ffbb8e6e 0xd7bffffffff9e1eb 0xfebdffffffffcf0f

def z1105 : W := mkw 0xc1f822103ffa2226 0x7e0fc11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1106 : W := mkw 0x40412e0b6dda0666 0x4a0209705b6ed033 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1107 : W := mkw 0x4420a731b86e61a1 0xc22105398dc3730d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1108 : W := mkw 0x48412f0b65541544 0x4a4209785b2aa0aa 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1109 : W := mkw 0x3e87ddefc025ddc8 0x81f43eef7e012eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1110 : W := mkw 0x10820066cb9aceea 0x10841003365cd677 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1111 : W := mkw 0xc428b7b1b8ef63a1 0xc62145bd8dc77b1d 0xffffffffffffffff 0xffffffffffffffff

def z1112 : W := mkw 0x4c61af0b6dde1767 0x4a630d785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1113 : W := mkw 0x3607dcefc001ccc0 0x01b03ee77e000e66 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1114 : W := mkw 0x020059cc04859a00 0x081002ce60242cd0 0xbb797ffe0787fe1d 0xe5dbcbfff03c3ff0

def z1115 : W := mkw 0x40412f0b6dde1320 0x4a0209785b6ef099 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1116 : W := mkw 0x02187bdc36859a00 0x3810c3dee1b42cd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1117 : W := mkw 0xc0e822103ffa222f 0xde07411081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1118 : W := mkw 0x09fffefff7701440 0x004ffff7ffbb80a2 0xcb9fbffffff81e05 0xfe5cfdffffffc0f0

def z1119 : W := mkw 0xd0820076dbbaeeeb 0xd6841003b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1120 : W := mkw 0x00187afcb6200000 0x0000c3d7e5b10000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1121 : W := mkw 0x04009da980055180 0x002004ed4c002a8c 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1122 : W := mkw 0x3f97ddefc205ddc0 0x01fcbeef7e102eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1123 : W := mkw 0x01fef6f5b7700000 0x000ff7b7adbb8000 0xc397bff1fff80001 0xde1cbdff8fffc000

def z1124 : W := mkw 0xfe07ddefc005ddc1 0x47f03eef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1125 : W := mkw 0x11fffefff7704088 0x808ffff7ffbb8204 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1126 : W := mkw 0x08010d2bc00455c0 0x004008695e0022ae 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1127 : W := mkw 0x3bd7484e47909e40 0x39deba42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1128 : W := mkw 0x37fffefff771ccc0 0x01bffff7ffbb8e66 0xffffffffffffffff 0xffffffffffffffff

def z1129 : W := mkw 0x08410d0b4d9e1766 0x084208685a6cf0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1130 : W := mkw 0xc77dff8924451101 0x6e3beffc49222888 0x00001f0000000000 0x800000f800000000

def z1131 : W := mkw 0x41fffefff7700004 0x4a0ffff7ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1132 : W := mkw 0x1ce38423c17845ef 0xc0e71c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z1133 : W := mkw 0x3dc78423c11045c0 0x01ee3c211e08822e 0x04040001c00001e2 0x102020000e00000f

def z1134 : W := mkw 0x01fffecf67500000 0x000ffff67b3a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1135 : W := mkw 0x00820076dbbaae62 0x10041003b6ddd573 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1136 : W := mkw 0xc2187bdc3e8fbb20 0x7e10c3dee1f47dd9 0xbf7b7ffe3f87ffff 0xedfbdbfff1fc3fff

def z1137 : W := mkw 0x3bc7484e41109c40 0x01de3a42720884e2 0x0808000e00001e04 0x20404000700000f0

def z1138 : W := mkw 0x0428b7b1b06d41a1 0xc02145bd8d836a0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1139 : W := mkw 0xc0187bdc3e87aa00 0x1600c3dee1f43d50 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1140 : W := mkw 0x32864076dbbaeeea 0x91943203b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1141 : W := mkw 0xc8412f0b6dde3766 0x7e4209785b6ef1bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1142 : W := mkw 0xc428b7b1b0654181 0x462145bd8d832a0c 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1143 : W := mkw 0x100000749aaaeeea 0x90800003a4d55777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1144 : W := mkw 0x08410d0b49de1766 0x404208685a4ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1145 : W := mkw 0x00002a0a65100000 0x0000015053288000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1146 : W := mkw 0x0041beabe5500000 0x00020df55f2a8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1147 : W := mkw 0xc01822103e8a222a 0xbe00c11081f45111 0x810300003f800000 0x0c08180001fc0000

def z1148 : W := mkw 0x040095a3c00545c0 0x002004ad1e002a2e 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1149 : W := mkw 0x8428b7b1b0656181 0x842145bd8d832b0c 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1150 : W := mkw 0x11e78423c17044c0 0x008f3c211e0b8226 0x44848001c07801e2 0x122424000e03c00f

def z1151 : W := mkw 0x000011b0982f60a0 0x8000008d84c17b05 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1152 : W := mkw 0x3e05ddcd0005ddc0 0x01f02eee68002eee 0x3e787ffe0007ffff 0xe1f3c3fff0003fff

def z1153 : W := mkw 0xc638f7b1b86f61a1 0xe631c7bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1154 : W := mkw 0x1407ddefc005cdc0 0x00a03eef7e002e6e 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1155 : W := mkw 0xc39e7bdc3e87ba00 0x3e1cf3dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1156 : W := mkw 0x48000100088e376e 0xda400008004471bb 0x2c40000000061ff6 0x01620000000030ff

def z1157 : W := mkw 0xc8000100088f3766 0x4e400008004479bb 0x3c6040000007fffe 0x01e3020000003fff

def z1158 : W := mkw 0x3c0795e7c005cdc0 0x01e03caf3e002e6e 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1159 : W := mkw 0xc8493f8924451104 0x4e4249fc49222888 0x00001f0000000000 0x800000f800000000

def z1160 : W := mkw 0x7e06d1e4888fdfe6 0x4bf0368f24447eff 0x3e6040f00007fffe 0x41f3020780003fff

def z1161 : W := mkw 0x3a074d6fc004ddc0 0x01d03a6b7e0026ee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1162 : W := mkw 0x10030c6fc000ccc0 0x008018637e000666 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1163 : W := mkw 0xc01822103f9a2222 0x3e00c11081fcd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1164 : W := mkw 0x0000095c1a86ba00 0x1000004ae0d435d0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1165 : W := mkw 0x4965af0b6dde1766 0x4a4b2d785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1166 : W := mkw 0x8428b6b1b06961a1 0xc42145b58d834b0d 0x56b6fff1f879e1eb 0xdab5b7ff8fc3cf0f

def z1167 : W := mkw 0x05fffefff7700101 0x402ffff7ffbb8008 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1168 : W := mkw 0x0000003098aa62a0 0x8000000184c55315 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1169 : W := mkw 0x08412e0b65501004 0x084209705b2a8080 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1170 : W := mkw 0x42187bdc3e879a00 0x0a10c3dee1f43cd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1171 : W := mkw 0xc578b7b1bc6f61a1 0xc62bc5bd8de37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1172 : W := mkw 0x48010d0b499e1766 0x4a4008685a4cf0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1173 : W := mkw 0x929a7afef731e888 0xb494d3d7f7b98f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1174 : W := mkw 0x08410423c17845e6 0xc04208211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z1175 : W := mkw 0x40002b082c8e1220 0x0a00015841647091 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1176 : W := mkw 0x01fdfedd37700000 0x000feff6e9bb8000 0xc39bbffe3ff80001 0xee1cddfff1ffc000

def z1177 : W := mkw 0x908a10f49221e888 0x94845087a4910f44 0x122040f00001e008 0x4091020780000f00

def z1178 : W := mkw 0x10820076dbbacee2 0x00841003b6ddd677 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1179 : W := mkw 0xb69ed0f49221e888 0xb5b4f687a4910f44 0x122040f00001e008 0x4091020780000f00

def z1180 : W := mkw 0xdc000100088fffef 0xdee0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z1181 : W := mkw 0x3e47ddefc045ddc4 0x41f23eef7e022eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1182 : W := mkw 0x01ff6e5f77700000 0x000ffb72fbbb8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1183 : W := mkw 0x78472f0b6dde1766 0x4bc239785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1184 : W := mkw 0xe61cfbdc3e87ba00 0x3f30e7dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1185 : W := mkw 0x017dfebbf5700000 0x000beff5dfab8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1186 : W := mkw 0x4a516f0b6dde1766 0x6a528b785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1187 : W := mkw 0xc438b7b1ba6f61a1 0xf621c5bd8dd37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1188 : W := mkw 0xc028221038ea2221 0xfe01411081c75111 0x4082800038780000 0x0a04140001c3c000

def z1189 : W := mkw 0xc438b7b1bc6f61a1 0xee21c5bd8de37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1190 : W := mkw 0x41f822103ffa222e 0xda0fc11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1191 : W := mkw 0xc628b7b1b86f71a1 0xee3145bd8dc37b8d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1192 : W := mkw 0x01ffae3bf7700000 0x000ffd71dfbb8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1193 : W := mkw 0x27fffefff7710000 0x013ffff7ffbb8800 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1194 : W := mkw 0x3e47ddefc115ddc6 0x01f23eef7e08aeee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1195 : W := mkw 0x0428b6b1b86a61a1 0xc02145b58dc3530d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1196 : W := mkw 0x83fffefff7710000 0x241ffff7ffbb8800 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1197 : W := mkw 0x58000100088e9f6e 0x5ac00008004474fb 0x2c40000000061ff6 0x01620000000030ff

def z1198 : W := mkw 0x0000260369da0662 0x000001301b4ed033 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1199 : W := mkw 0xbe2fddefc005ddc1 0x05f17eef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1200 : W := mkw 0xc01822103e8a2221 0xfe00c11081f45111 0x810300003f800000 0x0c08180001fc0000

def z1201 : W := mkw 0x10820066c9baceea 0x80841003364dd677 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1202 : W := mkw 0x0a07ddefc0059d40 0x00503eef7e002cea 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1203 : W := mkw 0x842895b1982f61a1 0x842144ad8cc17b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1204 : W := mkw 0x6e412f0b6ddf1766 0x4b7209785b6ef8bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1205 : W := mkw 0x11c70076dbbaeeea 0x908e3803b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1206 : W := mkw 0xc1fffefff7700001 0x460ffff7ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1207 : W := mkw 0x00bafefff7700000 0x0005d7f7ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1208 : W := mkw 0x42107bcc2e879a00 0x3a1083de61743cd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1209 : W := mkw 0x3c07dcefc000cdc0 0x01e03ee77e00066e 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1210 : W := mkw 0x120059cc0005dcc0 0x009002ce60002ee6 0x3e787ffe0007ffff 0xe1f3c3fff0003fff

def z1211 : W := mkw 0xc2187bdc3eafba20 0xbe10c3dee1f57dd1 0xfbfbfffe3ffffe1d 0xefdfdffff1fffff0

def z1212 : W := mkw 0x3a87484e43109c40 0x01d43a42721884e2 0x8909000e07801e04 0x24484800703c00f0

def z1213 : W := mkw 0x00987adc37300000 0x0004c3d6e1b98000 0xc39bbffe3ff80001 0xee1cddfff1ffc000

def z1214 : W := mkw 0x01d76e7ff7700000 0x000ebb73ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1215 : W := mkw 0x4841270369de0766 0x424209381b4ef03b 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1216 : W := mkw 0x4a417f8924451104 0x4a520bfc49222888 0x00001f0000000000 0x800000f800000000

def z1217 : W := mkw 0x0028beb9b4600000 0x000145f5cda30000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1218 : W := mkw 0x10000032d9baeeea 0x9080000196cdd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1219 : W := mkw 0x10878423c13844ea 0x80843c211e09c227 0x44848001c07801e2 0x122424000e03c00f

def z1220 : W := mkw 0xfe000100088fffeb 0xd7f0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z1221 : W := mkw 0xc0282731b86e61a1 0xc60141398dc3730d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1222 : W := mkw 0x3e27ddefc025ddc1 0x81f13eef7e012eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1223 : W := mkw 0x10820076d338ccea 0x80841003b699c667 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1224 : W := mkw 0xc2187bcc26859a00 0x3e10c3de61342cd0 0xbb797ffe0787fe1d 0xe5dbcbfff03c3ff0

def z1225 : W := mkw 0xc01833d43e87aa00 0x3e00c19ea1f43d50 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1226 : W := mkw 0xc01822103eca2220 0x7e00c11081f65111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1227 : W := mkw 0x0428b7b1b86f61a0 0x802145bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1228 : W := mkw 0x4420b7a1a86f41a1 0xc22105bd0d437a0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1229 : W := mkw 0xc20059dc1a87ba00 0x3e1002cee0d43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1230 : W := mkw 0x01f8261137700000 0x000fc13089bb8000 0xc197bf01fff80001 0x9e0cbdf80fffc000

def z1231 : W := mkw 0x00412e0925500000 0x00020970492a8000 0xc1839f003ff80000 0x8e0c1cf801ffc000

def z1232 : W := mkw 0x00592e1b77500000 0x0002c970dbba8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1233 : W := mkw 0x1087484e43908e4a 0x10843a42721c8472 0x8909000e07801e04 0x24484800703c00f0

def z1234 : W := mkw 0x03fffefff7718800 0x001ffff7ffbb8c40 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1235 : W := mkw 0x00820076dbba66e2 0x80041003b6ddd337 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1236 : W := mkw 0x3e000100088fdfe2 0x01f0000800447eff 0x3c6040000007fffe 0x01e3020000003fff

def z1237 : W := mkw 0x81fffefff7702001 0x840ffff7ffbb8100 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1238 : W := mkw 0x01ff7ade77700000 0x000ffbd6f3bb8000 0xc39bbffe3ff80001 0xee1cddfff1ffc000

def z1239 : W := mkw 0x40187bdc3e86ba00 0x1a00c3dee1f435d0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1240 : W := mkw 0x00ebbefff7700000 0x00075df7ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1241 : W := mkw 0x40002b183c863200 0x0a000158c1e43190 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1242 : W := mkw 0x40002b4c2c869a00 0x0a00015a616434d0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1243 : W := mkw 0x39fffefff7700440 0x01cffff7ffbb8022 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1244 : W := mkw 0xc01822103eaa2220 0xbe00c11081f55111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1245 : W := mkw 0x01fffefff770a800 0x100ffff7ffbb8540 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1246 : W := mkw 0xc2387bdc3ea7ba01 0xbe11c3dee1f53dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1247 : W := mkw 0xc1f822103ffa222a 0xbe0fc11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1248 : W := mkw 0x3e0295e7c005ddc0 0x01f014af3e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1249 : W := mkw 0x1092484e47908e4a 0x10849242723c8472 0x8909000e07801e04 0x24484800703c00f0

def z1250 : W := mkw 0x4a000100088f9f66 0x4a50000800447cfb 0x3c6040000007fffe 0x01e3020000003fff

def z1251 : W := mkw 0xc8592f0b6dde1766 0x6e42c9785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1252 : W := mkw 0x14828423c13845ea 0x80a414211e09c22f 0x44848001c07801e2 0x122424000e03c00f

def z1253 : W := mkw 0xc2007bcc2c87ba00 0x3e1003de61643dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1254 : W := mkw 0x01fdfeb9b7700000 0x000feff5cdbb8000 0xc397bff1fff80001 0xde1cbdff8fffc000

def z1255 : W := mkw 0x3c078d6fc004ddc0 0x01e03c6b7e0026ee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1256 : W := mkw 0xb7fffefff771e881 0x85bffff7ffbb8f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1257 : W := mkw 0x13d7484e47909e4a 0x389eba42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1258 : W := mkw 0x00432e6fe5500000 0x000219737f2a8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1259 : W := mkw 0x3a07484e41909e42 0x01d03a42720c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1260 : W := mkw 0x48000100088ebf66 0x5a400008004475fb 0x3c6040000007fffe 0x01e3020000003fff

def z1261 : W := mkw 0x14000100088fefea 0x90a0000800447f7f 0x3c6040000007fffe 0x01e3020000003fff

def z1262 : W := mkw 0x109a50f49220e888 0x9084d287a4910744 0x122040f00001e008 0x4091020780000f00

def z1263 : W := mkw 0x01e7dcffd3700000 0x000f3ee7fe9b8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1264 : W := mkw 0x3a0759eec005dcc0 0x01d03acf76002ee6 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1265 : W := mkw 0x8638fefdb661e881 0xb431c7f7edb30f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1266 : W := mkw 0x1843084e45909e46 0x08c21842722c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1267 : W := mkw 0x90aa0076dbbaeeeb 0x94855003b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1268 : W := mkw 0x01fffedf77700000 0x000ffff6fbbb8000 0xc18b9f0e3ff80000 0xae0c5cf871ffc000

def z1269 : W := mkw 0x01d7feefe7500000 0x000ebff77f3a8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1270 : W := mkw 0x1807ddefc004ddc0 0x00c03eef7e0026ee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1271 : W := mkw 0x0045fe8b65500000 0x00022ff45b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1272 : W := mkw 0x108200565b9aae6a 0x10841002b2dcd573 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1273 : W := mkw 0x02187adc3e82ba00 0x3810c3d6e1f415d0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1274 : W := mkw 0x2e05dded8005d980 0x01702eef6c002ecc 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1275 : W := mkw 0xc4000100088feba1 0xd620000800447f5d 0x3c6040000007fffe 0x01e3020000003fff

def z1276 : W := mkw 0x040095a1802d41a0 0x802004ad0c016a0d 0x76f4fff1c07fe1fb 0xd3b7a7ff8e03ff0f

def z1277 : W := mkw 0x48412f092cce1324 0x4a42097849667099 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1278 : W := mkw 0xc2187bdc3e8fba2a 0xbe10c3dee1f47dd1 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1279 : W := mkw 0xc4000100088f63ab 0xd620000800447b1d 0x346040000007e1fa 0x01a3020000003f0f

def z1280 : W := mkw 0x08412f0b65d41746 0x084209785b2ea0ba 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1281 : W := mkw 0xc028221039fa2223 0xc601411081cfd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1282 : W := mkw 0x3ff7ddefc775ddc0 0x01ffbeef7e3baeee 0xfffdffffc7ffffff 0xf7ffeffffe3fffff

def z1283 : W := mkw 0xc2000100088fba26 0x7e10000800447dd1 0x386040000007fe1c 0x01c3020000003ff0

def z1284 : W := mkw 0x0c0095a1800555c0 0x006004ad0c002aae 0x3e747ff1c007ffff 0xd1f3a3ff8e003fff

def z1285 : W := mkw 0x0de78423c17845e7 0xc06f3c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z1286 : W := mkw 0x00187edd36400000 0x0000c3f6e9b20000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1287 : W := mkw 0x40003781284f0120 0x420001bc09427809 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1288 : W := mkw 0x09fffefff7700446 0x004ffff7ffbb8022 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1289 : W := mkw 0x3e0259eec005ddc0 0x01f012cf76002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1290 : W := mkw 0xc638fbdc3e87ba01 0x3e31c7dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1291 : W := mkw 0x7a000100088e9f66 0x4bd00008004474fb 0x2c40000000061ff6 0x01620000000030ff

def z1292 : W := mkw 0x01e12e0b65700000 0x000f09705b2b8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1293 : W := mkw 0xd29a51f49aaffeea 0xbe94d28fa4d57ff7 0x3e6040f00007fffe 0x41f3020780003fff

def z1294 : W := mkw 0xc2087bdc3a87ba00 0x161043dee1d43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1295 : W := mkw 0xc2000100088fbe62 0x3e10000800447df3 0x3c6040000007fffe 0x01e3020000003fff

def z1296 : W := mkw 0x38870076dbbaeeea 0x91c43803b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1297 : W := mkw 0x6a456f0b6dde1766 0x4b522b785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1298 : W := mkw 0x008258fed3300000 0x000412c7f6998000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1299 : W := mkw 0xc8000100088e3766 0x7e400008004471bb 0x2c40000000061ff6 0x01620000000030ff

def z1300 : W := mkw 0xc1f822103ffa2221 0xfe0fc11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1301 : W := mkw 0xd4aa91f49aafefeb 0xd6a5548fa4d57f7f 0x3e6040f00007fffe 0x41f3020780003fff

def z1302 : W := mkw 0x00820076dbbaeaa0 0x90041003b6ddd755 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1303 : W := mkw 0x1007dcefc88aeeea 0x90803ee77e445777 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1304 : W := mkw 0x040095b190254180 0x002004ad8c812a0c 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1305 : W := mkw 0xc0083390380f2020 0x0600419c81c07901 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1306 : W := mkw 0x1207ddefc005dcc0 0x00903eef7e002ee6 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1307 : W := mkw 0x4428b7b1b86f41a0 0x422145bd8dc37a0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1308 : W := mkw 0x48412f0b6dde376e 0xda4209785b6ef1bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1309 : W := mkw 0x08412e0b65500104 0x404209705b2a8008 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1310 : W := mkw 0x00587adc37500000 0x0002c3d6e1ba8000 0xc39bbffe3ff80001 0xee1cddfff1ffc000

def z1311 : W := mkw 0x50820076dbbaeeee 0xda841003b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1312 : W := mkw 0x008000565bbaae6a 0x90040002b2ddd573 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1313 : W := mkw 0x00000046499a8e62 0x00000002324cd473 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1314 : W := mkw 0x3e0011800005ddc0 0x01f0008c00002eee 0x3e707ff00007ffff 0xc1f383ff80003fff

def z1315 : W := mkw 0x08412f0b655c1566 0x404209785b2ae0ab 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1316 : W := mkw 0xc0182b5c3e86ba00 0x3e00c15ae1f435d0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1317 : W := mkw 0x4841050108ce1766 0x4a420828084670bb 0x2c40000000061ff6 0x01620000000030ff

def z1318 : W := mkw 0x00830c7fd3300000 0x00041863fe998000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1319 : W := mkw 0x003ffefff6600000 0x0001fff7ffb30000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1320 : W := mkw 0xc40095b1982f61a1 0xc62004ad8cc17b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1321 : W := mkw 0x021059dc1e87ba00 0x381082cee0f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1322 : W := mkw 0x040095a1880f41a0 0x002004ad0c407a0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1323 : W := mkw 0xc0b822103ffa222b 0xfe05c11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1324 : W := mkw 0xf42eb7b1b86f61a1 0xc7a175bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1325 : W := mkw 0x0841084e47909e46 0x18420842723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1326 : W := mkw 0x0607ddefc005d980 0x00303eef7e002ecc 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1327 : W := mkw 0xc2000100088fba2a 0xbe10000800447dd1 0x386040000007fe1c 0x01c3020000003ff0

def z1328 : W := mkw 0x1086d0f49220e888 0x90843687a4910744 0x122040f00001e008 0x4091020780000f00

def z1329 : W := mkw 0xc42095a1886f61a1 0xc62104ad0c437b0d 0x76f4fff1c07fe1fb 0xd3b7a7ff8e03ff0f

def z1330 : W := mkw 0x40412f0b6dde1662 0x0a0209785b6ef0b3 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1331 : W := mkw 0x48002f092cce1766 0x4a400178496670bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1332 : W := mkw 0x01d7dcffd7300000 0x000ebee7feb98000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1333 : W := mkw 0xee6dff8924451105 0x4f736ffc49222888 0x00001f0000000000 0x800000f800000000

def z1334 : W := mkw 0x040095e58005c980 0x002004af2c002e4c 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1335 : W := mkw 0x14a28076dbbaeeeb 0x90a51403b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1336 : W := mkw 0xcc412f0b6ddf1767 0x4e6209785b6ef8bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1337 : W := mkw 0x2e05ddcf40059d40 0x01702eee7a002cea 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1338 : W := mkw 0x48010503488e1766 0x4a4008281a4470bb 0x2c440001c0061ff6 0x116220000e0030ff

def z1339 : W := mkw 0xc2387bdc3ee7ba00 0x3e11c3dee1f73dd0 0xfbfbfffe3ffffe1d 0xefdfdffff1fffff0

def z1340 : W := mkw 0x3a57484e47909e46 0x39d2ba42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1341 : W := mkw 0x01befefdb6600000 0x000df7f7edb30000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1342 : W := mkw 0x0210484e47909e42 0x38108242723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1343 : W := mkw 0x58c32f0b6dde176e 0x4ac619785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1344 : W := mkw 0xca1851d41a8fbf66 0x7e50c28ea0d47dfb 0x3e6040f00007fffe 0x41f3020780003fff

def z1345 : W := mkw 0x042095b1986f61a1 0xc02104ad8cc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1346 : W := mkw 0x1602ddefc005ddc0 0x00b016ef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1347 : W := mkw 0x3e27ddefc065ddc0 0x01f13eef7e032eee 0x7efcffffc07fffff 0xf3f7e7fffe03ffff

def z1348 : W := mkw 0x408022103bfa222a 0xd204011081dfd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1349 : W := mkw 0x95bed0f49221e889 0x94adf687a4910f44 0x122040f00001e008 0x4091020780000f00

def z1350 : W := mkw 0x3ffffefff771dcc0 0x01fffff7ffbb8ee6 0xdbbffffffff9fe0d 0xfeddffffffffcff0

def z1351 : W := mkw 0x01fffebbf7700000 0x000ffff5dfbb8000 0xc1879f01fff80000 0x9e0c3cf80fffc000

def z1352 : W := mkw 0xc0d822103ffa222e 0xfe06c11081ffd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1353 : W := mkw 0x11bed0f49220c880 0x008df687a4910644 0x122040f00001e008 0x4091020780000f00

def z1354 : W := mkw 0x3a47484e41109c46 0x01d23a42720884e2 0x0808000e00001e04 0x20404000700000f0

def z1355 : W := mkw 0x6e000100088f1766 0x4b700008004478bb 0x2c40000000061ff6 0x01620000000030ff

def z1356 : W := mkw 0x01fffefff7706080 0x800ffff7ffbb8304 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1357 : W := mkw 0x40002330b82e60a0 0x8200011985c17305 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1358 : W := mkw 0x19d7484e47909e4e 0x18ceba42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1359 : W := mkw 0xc028221038ea222b 0xd601411081c75111 0x4082800038780000 0x0a04140001c3c000

def z1360 : W := mkw 0xc35d7bdc3e87ba00 0x3e1aebdee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1361 : W := mkw 0x48412b0a6d9e1666 0x0a420958536cf0b3 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1362 : W := mkw 0xc2187bdc3e8fba20 0x3e10c3dee1f47dd1 0xffffffffffffffff 0xffffffffffffffff

def z1363 : W := mkw 0x3bfffefff770dcc0 0x01dffff7ffbb86e6 0xffffffffffffffff 0xffffffffffffffff

def z1364 : W := mkw 0x81fffefff7702000 0x340ffff7ffbb8100 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1365 : W := mkw 0x1ad3484e47909e4e 0x38d69a42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1366 : W := mkw 0x3bd7484e47909e46 0x09deba42723c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1367 : W := mkw 0x00a822103bfa222a 0x9005411081dfd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1368 : W := mkw 0xc428b7b1b06d61a1 0xc62145bd8d836b0d 0x56a4dff1c079e1ea 0xd2b526ff8e03cf0f

def z1369 : W := mkw 0x3a07dcefc000dcc0 0x01d03ee77e0006e6 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1370 : W := mkw 0x01fefafcb7700000 0x000ff7d7e5bb8000 0xc39bbffe3ff80001 0xee1cddfff1ffc000

def z1371 : W := mkw 0x35fffefff7704080 0x01affff7ffbb8204 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1372 : W := mkw 0xc638d1f49aaffba1 0xfe31c68fa4d57fdd 0x3e6040f00007fffe 0x41f3020780003fff

def z1373 : W := mkw 0x3e87ddefc205ddc8 0x11f43eef7e102eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1374 : W := mkw 0xee187bdc3e87bb00 0x3f70c3dee1f43dd8 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1375 : W := mkw 0xc428b791384f2121 0x462145bc89c27909 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1376 : W := mkw 0x3de78423c17845e6 0x41ef3c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z1377 : W := mkw 0xc0283791386f2121 0xc60141bc89c37909 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1378 : W := mkw 0xc028b6b1b86a60a1 0xc60145b58dc35305 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1379 : W := mkw 0x09fffefff7700540 0x004ffff7ffbb802a 0xc79fbffffff801e3 0xfe3cfdffffffc00f

def z1380 : W := mkw 0x0000090a499e1662 0x00000048524cf0b3 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1381 : W := mkw 0xb7fffefff771e880 0x35bffff7ffbb8f44 0xd3bffffffff9e009 0xfe9dffffffffcf00

def z1382 : W := mkw 0x4c41bf8924451104 0x4a620dfc49222888 0x00001f0000000000 0x800000f800000000

def z1383 : W := mkw 0xc2187bdc3685ba00 0x3e10c3dee1b42dd0 0x9b295ffe0781fe0c 0xe4d94afff03c0ff0

def z1384 : W := mkw 0x01df7afef7300000 0x000efbd7f7b98000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1385 : W := mkw 0x3de78423c17845ea 0x81ef3c211e0bc22f 0x44848001c07801e2 0x122424000e03c00f

def z1386 : W := mkw 0x48012f0b69de1762 0x424009785b4ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1387 : W := mkw 0x11fffefff770ecc8 0x908ffff7ffbb8766 0xffffffffffffffff 0xffffffffffffffff

def z1388 : W := mkw 0x00476e4f65500000 0x00023b727b2a8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1389 : W := mkw 0xc20833d43a87ba00 0x3e10419ea1d43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1390 : W := mkw 0xec2db7b1b86f61a1 0xc7616dbd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1391 : W := mkw 0x40412f0b6dde0762 0x420209785b6ef03b 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1392 : W := mkw 0x3e00dded8005ddc0 0x01f006ef6c002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1393 : W := mkw 0x01f8329037700000 0x000fc19481bb8000 0xc393bff03ff80001 0xce1c9dff81ffc000

def z1394 : W := mkw 0xb63ed0f49221e881 0xb5b1f687a4910f44 0x122040f00001e008 0x4091020780000f00

def z1395 : W := mkw 0x48412f0b6dd61740 0x0a4209785b6eb0ba 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1396 : W := mkw 0x000094b1982a60a0 0x800004a58cc15305 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1397 : W := mkw 0xc2987bdc3ea7ba08 0xbe14c3dee1f53dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1398 : W := mkw 0x3fa7ddefc025ddc0 0x01fd3eef7e012eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1399 : W := mkw 0x00c7fefff7700000 0x00063ff7ffbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1400 : W := mkw 0x48000100088e77e6 0xca400008004473bf 0x3c6040000007fffe 0x01e3020000003fff

def z1401 : W := mkw 0x49792f0b6dde1766 0x4a4bc9785b6ef0bb 0xeddfbf0ffffe1ff7 0xbf6efdf87ffff0ff

def z1402 : W := mkw 0x0061ae2be5700000 0x00030d715f2b8000 0xc19fbf0ffff80001 0xbe0cfdf87fffc000

def z1403 : W := mkw 0xc2187bcc2c879a00 0x2e10c3de61643cd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1404 : W := mkw 0xda000100088fffee 0xfed0000800447fff 0x3c6040000007fffe 0x01e3020000003fff

def z1405 : W := mkw 0xd4aab7b1b86f61a9 0xc6a555bd8dc37b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1406 : W := mkw 0xc08822103bba222a 0x9604411081ddd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1407 : W := mkw 0x01bfdcffd3300000 0x000dfee7fe998000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1408 : W := mkw 0x000058dc1a82aa00 0x100002c6e0d41550 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1409 : W := mkw 0x01f8b69137700000 0x000fc5b489bb8000 0xc1839f003ff80000 0x8e0c1cf801ffc000

def z1410 : W := mkw 0x3a075dcf40059d40 0x01d03aee7a002cea 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1411 : W := mkw 0x108200749aaaeaa8 0x90841003a4d55755 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1412 : W := mkw 0x11a68076dbbaeeea 0x908d3403b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1413 : W := mkw 0xc2000100088ffaa0 0xbe10000800447fd5 0x3c6040000007fffe 0x01e3020000003fff

def z1414 : W := mkw 0x017dfe8925500000 0x000beff4492a8000 0xc1839f003ff80000 0x8e0c1cf801ffc000

def z1415 : W := mkw 0x140095a18005cdc0 0x00a004ad0c002e6e 0x3e747ff1c007ffff 0xd1f3a3ff8e003fff

def z1416 : W := mkw 0x11fffefff770044a 0x008ffff7ffbb8022 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1417 : W := mkw 0xef7dff8924451100 0x2f7beffc49222888 0x00001f0000000000 0x800000f800000000

def z1418 : W := mkw 0x11fffefff77044c0 0x008ffff7ffbb8226 0xc79fbffffff801e3 0xfe3cfdffffffc00f

def z1419 : W := mkw 0x3e0795a3c005ddc0 0x01f03cad1e002eee 0x3e747ff1c007ffff 0xd1f3a3ff8e003fff

def z1420 : W := mkw 0x020059cc02859a00 0x101002ce60142cd0 0xbb797ffe0787fe1d 0xe5dbcbfff03c3ff0

def z1421 : W := mkw 0x00493e9b75500000 0x000249f4dbaa8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1422 : W := mkw 0xc04822103dda2226 0x4e02411081eed111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1423 : W := mkw 0xbe1fddefc005ddc0 0x25f0feef7e002eee 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1424 : W := mkw 0xc2087bdc3c87ba00 0x0e1043dee1e43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

def z1425 : W := mkw 0x40000100088e0326 0x4a00000800447019 0x24400000000601f2 0x012200000000300f

def z1426 : W := mkw 0x100000565b9aeeea 0x90800002b2dcd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1427 : W := mkw 0x1282484e43909e4a 0x10941242721c84f2 0x8909000e07801e04 0x24484800703c00f0

def z1428 : W := mkw 0x01fffefff7704080 0x000ffff7ffbb8204 0xf7ffffffffffe1fb 0xffbfffffffffff0f

def z1429 : W := mkw 0x100211e6c005ccc0 0x0080108f36002e66 0x3e7c7fffc007ffff 0xf1f3e3fffe003fff

def z1430 : W := mkw 0x34868076dbbaeeea 0x91a43403b6ddd777 0xffffe0ffffffffff 0x7fffff07ffffffff

def z1431 : W := mkw 0x7c078523c88e57e6 0x4be03c291e4472bf 0x2c440001c0061ff6 0x116220000e0030ff

def z1432 : W := mkw 0x3c078423c11845e2 0x01e03c211e08c22f 0x44848001c07801e2 0x122424000e03c00f

def z1433 : W := mkw 0x009822103fba222a 0x9004c11081fdd111 0xc18380003ff80000 0x0e0c1c0001ffc000

def z1434 : W := mkw 0x01fab6f7f7700000 0x000fd5b7bfbb8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1435 : W := mkw 0x11fffefff7708808 0x108ffff7ffbb8440 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1436 : W := mkw 0x4a000100088e9f66 0x7a500008004474fb 0x2c40000000061ff6 0x01620000000030ff

def z1437 : W := mkw 0xc4083791384f61a1 0xc62041bc89c27b0d 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1438 : W := mkw 0xc428b7b1b8676180 0x062145bd8dc33b0c 0x76f6fff1f87fe1fb 0xdbb7b7ff8fc3ff0f

def z1439 : W := mkw 0x01fffefff7702008 0x900ffff7ffbb8100 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1440 : W := mkw 0x017ffeefe5500000 0x000bfff77f2a8000 0xc39fbffffff80001 0xfe1cfdffffffc000

def z1441 : W := mkw 0x3c478423c11045c6 0x01e23c211e08822e 0x04040001c00001e2 0x102020000e00000f

def z1442 : W := mkw 0xd29a7bdc3e87ba08 0x3e94d3dee1f43dd0 0xbb7b7ffe3f87fe1d 0xeddbdbfff1fc3ff0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z7,z6]),(0,[z8,z9,z2,z3,z4,z5,z6]),(0,[z2,z3,z10,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z12]),(0,[z13,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z14]),(0,[z1,z2,z3,z15,z4,z5,z6]),(0,[z1,z2,z3,z16,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z17]),(0,[z1,z18,z2,z3,z4,z19,z5])],[(0,[z1,z2,z20,z3,z4,z5,z6]),(0,[z1,z2,z21,z3,z4,z5,z6]),(0,[z1,z2,z22,z3,z23,z4,z6]),(0,[z8,z2,z3,z4,z19,z5,z6]),(1,[z8,z2,z3,z24,z5,z6]),(0,[z1,z25,z2,z4,z26,z5,z6]),(0,[z1,z27,z2,z28,z3,z4,z6]),(0,[z1,z9,z2,z3,z4,z5,z29])],[(0,[z2,z3,z11,z4,z30,z5,z6]),(0,[z31,z1,z9,z2,z3,z4,z5]),(0,[z32,z1,z2,z3,z33,z5,z6]),(0,[z1,z34,z2,z3,z4,z5,z6]),(0,[z1,z35,z2,z3,z4,z26,z5]),(0,[z1,z9,z2,z4,z5,z6,z29]),(0,[z1,z36,z2,z3,z4,z6,z37]),(0,[z1,z2,z38,z3,z4,z5,z6])],[(0,[z39,z2,z3,z4,z5,z40,z6]),(0,[z1,z2,z41,z3,z4,z5,z6]),(1,[z1,z2,z42,z3,z4,z5]),(0,[z1,z2,z3,z43,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z44]),(0,[z1,z2,z3,z4,z45,z5,z6]),(0,[z1,z2,z3,z46,z47,z5,z6]),(0,[z1,z2,z3,z4,z48,z5,z6])],[],[(0,[z8,z2,z3,z4,z49,z5,z6]),(0,[z8,z50,z2,z3,z4,z5,z6]),(0,[z51,z2,z3,z4,z5,z40,z6]),(0,[z1,z2,z3,z4,z5,z6,z52]),(0,[z1,z2,z3,z4,z5,z6,z53]),(0,[z1,z54,z2,z3,z4,z5,z6])],[(0,[z55,z56,z2,z3,z4,z5,z6]),(0,[z1,z57,z2,z3,z4,z5,z6]),(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z59]),(0,[z1,z60,z2,z4,z5,z6,z37]),(1,[z2,z3,z4,z61,z5,z6])]],
   [[(0,[z8,z39,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z62]),(0,[z1,z2,z3,z4,z5,z63,z6]),(0,[z8,z2,z3,z11,z4,z5,z6]),(1,[z64,z2,z3,z11,z5,z6]),(0,[z1,z65,z2,z3,z4,z5,z6]),(0,[z66,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z67,z5,z6,z68]),(0,[z69,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z70,z5,z6]),(0,[z1,z71,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z19,z6,z72]),(1,[z1,z3,z4,z5,z6,z73]),(0,[z1,z2,z3,z74,z4,z5,z6])],[(0,[z75,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z76])],[(1,[z1,z77,z3,z4,z5,z6]),(1,[z2,z78,z3,z4,z5,z6])],[(0,[z1,z79,z2,z80,z4,z5,z6]),(0,[z1,z2,z81,z3,z4,z5,z6]),(0,[z82,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z83,z3,z4,z5,z6])],[(1,[z31,z2,z3,z4,z5,z84]),(0,[z85,z86,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z87,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z88,z5]),(0,[z89,z1,z2,z3,z4,z5,z6])],[(0,[z39,z1,z2,z3,z4,z5,z6]),(0,[z1,z90,z3,z91,z4,z5,z6])],[(0,[z55,z92,z2,z3,z4,z5,z6]),(0,[z93,z8,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z94,z5,z6,z95]),(0,[z1,z2,z96,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z97,z6]),(0,[z1,z2,z3,z4,z98,z5,z6]),(0,[z1,z99,z2,z3,z4,z5,z6])],[(0,[z51,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z100,z4,z5,z6]),(1,[z1,z25,z2,z30,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z101]),(0,[z1,z102,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z80,z3,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z2,z3,z11,z4,z5,z6]),(0,[z51,z1,z2,z103,z4,z5,z6]),(0,[z104,z1,z2,z3,z4,z5,z6]),(1,[z105,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z106,z61,z5,z6])],[(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z8,z2,z108,z3,z4,z5,z6]),(0,[z1,z86,z2,z3,z33,z5,z6]),(1,[z1,z109,z2,z3,z4,z6])],[(0,[z1,z2,z3,z110,z4,z5,z6]),(0,[z32,z93,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z111,z4,z5,z6]),(1,[z112,z1,z3,z4,z5,z6])],[(0,[z113,z1,z2,z3,z4,z5,z6]),(0,[z8,z1,z2,z3,z11,z5,z6]),(0,[z1,z2,z3,z4,z114,z5,z6]),(0,[z93,z1,z2,z3,z115,z4,z5]),(0,[z1,z18,z2,z3,z4,z5,z95]),(0,[z1,z25,z2,z4,z88,z5,z6]),(0,[z1,z36,z2,z28,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z116,z6]),(0,[z1,z50,z2,z3,z47,z5,z6])],[(0,[z90,z2,z117,z3,z4,z5,z6]),(0,[z1,z2,z118,z3,z4,z5,z6]),(1,[z93,z1,z3,z4,z5,z95]),(0,[z1,z119,z2,z3,z4,z6,z120])],[(0,[z121,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z122,z3,z4,z5]),(0,[z55,z2,z3,z4,z5,z123,z6]),(0,[z1,z2,z124,z3,z4,z5,z6]),(0,[z1,z35,z2,z3,z4,z5,z6]),(0,[z1,z125,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z126,z5,z6])],[(0,[z1,z2,z3,z4,z127,z5,z6]),(0,[z2,z3,z11,z4,z5,z123,z6]),(0,[z1,z2,z3,z4,z5,z6,z128]),(1,[z1,z129,z2,z3,z4,z5]),(0,[z130,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z131]),(1,[z1,z2,z3,z132,z5,z6])],[(0,[z1,z25,z86,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z94,z5,z6]),(0,[z1,z2,z133,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z134]),(0,[z1,z2,z3,z4,z5,z6,z135])]],
   [[(0,[z1,z2,z3,z4,z136,z5,z6]),(1,[z1,z2,z3,z4,z48,z6])],[(0,[z137,z1,z2,z3,z4,z5,z6]),(0,[z8,z1,z2,z138,z3,z5,z6]),(0,[z2,z3,z4,z139,z5,z123,z6]),(0,[z1,z2,z3,z4,z5,z6,z140]),(0,[z1,z2,z3,z4,z141,z5,z68]),(0,[z1,z2,z142,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z143]),(0,[z1,z2,z3,z46,z4,z6,z37]),(0,[z1,z2,z3,z4,z5,z6,z144])],[(0,[z1,z2,z3,z4,z5,z6,z145]),(0,[z92,z2,z108,z3,z4,z5,z6]),(0,[z64,z2,z3,z11,z4,z5,z6]),(0,[z32,z2,z3,z11,z4,z5,z6]),(0,[z1,z3,z4,z146,z5,z6,z68]),(0,[z1,z3,z4,z146,z5,z147,z6]),(0,[z1,z2,z3,z4,z5,z6,z148]),(0,[z1,z2,z3,z46,z4,z19,z6])],[(0,[z1,z2,z3,z4,z5,z6,z149]),(0,[z1,z2,z3,z4,z150,z5,z6]),(0,[z1,z2,z3,z151,z4,z5,z6]),(0,[z1,z2,z3,z4,z152,z5,z6]),(0,[z1,z2,z3,z4,z153,z5,z6]),(0,[z1,z154,z2,z3,z4,z5,z6]),(1,[z1,z2,z83,z4,z5,z6]),(0,[z155,z2,z156,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z157,z5,z6]),(0,[z1,z2,z3,z4,z158,z5,z6]),(0,[z1,z159,z2,z3,z4,z5,z6])],[(0,[z8,z2,z80,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z160]),(0,[z1,z2,z3,z161,z5,z6,z68]),(0,[z1,z162,z2,z3,z46,z4,z6]),(0,[z1,z36,z2,z3,z46,z5,z6])],[(0,[z163,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z164,z4,z5,z6]),(0,[z93,z1,z2,z3,z4,z5,z147]),(0,[z1,z2,z3,z4,z5,z6,z95]),(0,[z1,z2,z3,z4,z5,z6,z165]),(1,[z1,z2,z3,z4,z98,z5])],[(0,[z1,z2,z3,z166,z4,z5,z6]),(0,[z9,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z167,z5,z6]),(0,[z1,z168,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z169,z6]),(1,[z1,z35,z2,z3,z4,z5])],[(0,[z2,z3,z11,z4,z5,z6,z72]),(0,[z1,z2,z3,z4,z5,z170,z6]),(0,[z1,z2,z171,z3,z4,z5,z6]),(0,[z1,z172,z2,z3,z4,z19,z5])]],
   [[(0,[z173,z1,z2,z3,z4,z5,z6]),(0,[z1,z174,z2,z3,z23,z4,z5]),(0,[z1,z175,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z176]),(0,[z1,z2,z3,z4,z177,z5,z6]),(0,[z1,z2,z3,z4,z5,z178,z6]),(0,[z1,z179,z2,z3,z4,z5,z6])],[(0,[z8,z180,z2,z3,z4,z5,z6]),(0,[z36,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z181]),(1,[z85,z2,z3,z4,z5,z6]),(0,[z1,z2,z182,z3,z4,z5,z6])],[(0,[z183,z2,z3,z11,z4,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z84]),(0,[z93,z31,z1,z2,z3,z4,z5]),(0,[z93,z1,z18,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z106,z5,z6])],[(0,[z1,z184,z2,z3,z4,z5,z6]),(0,[z51,z1,z2,z185,z4,z5,z6]),(0,[z186,z1,z2,z3,z4,z5,z6]),(0,[z1,z187,z2,z3,z4,z5,z6]),(0,[z1,z172,z2,z3,z46,z4,z6])],[(0,[z1,z77,z3,z23,z4,z5,z6]),(0,[z1,z2,z3,z188,z4,z5,z6]),(0,[z1,z109,z2,z3,z4,z5,z6]),(0,[z1,z189,z2,z3,z4,z5,z6])],[(0,[z64,z1,z2,z3,z11,z5,z6]),(0,[z2,z156,z3,z11,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z123,z6]),(0,[z1,z2,z190,z3,z4,z5,z6]),(0,[z1,z18,z2,z3,z4,z5,z6]),(0,[z1,z18,z3,z4,z5,z147,z6])],[(0,[z1,z2,z3,z4,z191,z5,z6]),(1,[z1,z18,z3,z4,z5,z147]),(0,[z1,z2,z3,z106,z5,z6,z37]),(0,[z1,z2,z3,z192,z4,z5,z6])],[(0,[z8,z2,z28,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z47,z5,z6]),(0,[z55,z2,z3,z4,z5,z40,z6]),(0,[z31,z1,z2,z156,z3,z4,z5]),(0,[z1,z2,z193,z3,z4,z5,z6]),(0,[z1,z2,z3,z115,z4,z5,z194])]],
   [[(0,[z8,z2,z3,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z195]),(0,[z1,z25,z90,z2,z4,z5,z6]),(0,[z196,z1,z2,z4,z26,z5,z6]),(0,[z93,z1,z3,z197,z4,z5,z6]),(0,[z1,z198,z2,z3,z4,z5,z6]),(0,[z199,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z200,z5,z6]),(0,[z1,z2,z201,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z202,z194]),(1,[z203,z1,z3,z4,z5,z6])],[(0,[z180,z1,z56,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z204,z5,z6]),(0,[z1,z174,z2,z3,z4,z5,z6]),(0,[z172,z2,z3,z11,z4,z5,z6]),(0,[z1,z205,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z206,z6])],[(0,[z39,z2,z3,z4,z139,z5,z6]),(0,[z207,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z208,z5,z6]),(0,[z1,z90,z2,z209,z4,z5,z6]),(0,[z32,z1,z209,z3,z4,z5,z6]),(0,[z1,z3,z197,z4,z146,z5,z6]),(0,[z210,z2,z3,z4,z106,z5,z6]),(0,[z1,z3,z4,z5,z6,z73,z72]),(0,[z1,z2,z3,z4,z211,z5,z6])],[(0,[z1,z2,z212,z80,z3,z4,z6]),(0,[z64,z1,z2,z138,z3,z5,z6]),(0,[z2,z3,z4,z139,z5,z40,z6]),(0,[z1,z213,z2,z3,z4,z5,z6]),(0,[z214,z1,z2,z3,z4,z5,z6]),(0,[z32,z1,z2,z138,z3,z5,z6]),(0,[z32,z1,z2,z3,z106,z5,z6]),(1,[z1,z2,z193,z3,z4,z5]),(1,[z2,z215,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z216,z5,z6]),(1,[z217,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z19,z5,z72])],[(0,[z218,z1,z2,z3,z4,z5,z6]),(1,[z219,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z220,z4,z5,z6]),(0,[z1,z2,z3,z4,z221,z5,z6]),(0,[z1,z222,z2,z3,z4,z5,z6])],[(1,[z223,z1,z2,z4,z5,z6]),(0,[z1,z224,z2,z3,z4,z5,z6]),(0,[z8,z1,z25,z2,z3,z5,z6]),(1,[z225,z2,z3,z4,z139,z6]),(0,[z1,z2,z28,z3,z4,z6,z72]),(0,[z1,z9,z2,z3,z115,z4,z5])],[(0,[z226,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(1,[z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z227,z3,z4,z5,z6]),(0,[z105,z2,z138,z3,z4,z5,z6]),(0,[z1,z119,z2,z4,z88,z5,z6]),(0,[z1,z228,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z24,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z229,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z230]),(0,[z104,z90,z2,z3,z4,z5,z6]),(0,[z1,z2,z28,z3,z4,z5,z6]),(0,[z1,z231,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z232,z2,z3,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z209,z3,z4,z5,z6])],[(0,[z8,z56,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z233,z5,z6]),(0,[z8,z2,z156,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z194]),(0,[z1,z2,z3,z4,z234,z5,z6]),(0,[z1,z2,z3,z235,z4,z5,z6]),(0,[z1,z2,z236,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z237])],[(0,[z1,z2,z3,z238,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z239,z6]),(0,[z240,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z241,z4,z5,z6]),(0,[z1,z27,z172,z2,z3,z4,z5])],[(0,[z1,z2,z3,z242,z4,z5,z6]),(0,[z2,z80,z3,z11,z4,z5,z6]),(0,[z243,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z244,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z245])],[(0,[z246,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z247,z6,z95]),(0,[z1,z248,z3,z4,z30,z5,z6]),(0,[z1,z2,z3,z4,z30,z5,z6]),(0,[z1,z249,z2,z3,z4,z5,z6])],[],[(1,[z1,z2,z250,z4,z5,z6]),(0,[z1,z2,z251,z3,z4,z6,z95]),(0,[z1,z2,z3,z4,z252,z5,z6]),(0,[z1,z253,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z254,z4,z5,z6]),(0,[z1,z2,z3,z255,z4,z5,z6]),(1,[z1,z2,z256,z4,z5,z6]),(1,[z1,z2,z3,z161,z5,z6]),(0,[z1,z2,z3,z257,z4,z5,z6]),(0,[z1,z119,z36,z2,z3,z4,z6]),(0,[z258,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z56,z2,z3,z11,z4,z5,z6]),(0,[z8,z92,z2,z3,z4,z5,z6]),(0,[z1,z119,z2,z4,z5,z6,z120]),(1,[z13,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z91,z4,z5,z6]),(0,[z196,z1,z2,z4,z88,z5,z6]),(0,[z1,z86,z2,z138,z3,z5,z6]),(0,[z1,z86,z2,z3,z106,z5,z6]),(0,[z1,z259,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z260,z4,z6]),(0,[z1,z2,z156,z3,z4,z5,z6]),(0,[z13,z2,z3,z4,z47,z5,z6])],[(0,[z1,z2,z3,z4,z261,z5,z6]),(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z1,z263,z2,z3,z4,z5,z6]),(0,[z196,z2,z3,z11,z4,z5,z6]),(0,[z2,z3,z11,z4,z264,z5,z6]),(0,[z1,z2,z265,z3,z4,z5,z6]),(0,[z93,z266,z1,z3,z4,z5,z6]),(0,[z93,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z267,z4,z5,z6]),(0,[z268,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z269,z6]),(0,[z1,z2,z3,z4,z270,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z271]),(0,[z1,z50,z2,z156,z3,z4,z5]),(0,[z272,z1,z2,z3,z4,z5,z6])],[(0,[z1,z273,z2,z3,z4,z5,z6]),(0,[z274,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z115,z4,z19,z5])],[(0,[z1,z275,z2,z3,z4,z5,z6]),(1,[z32,z8,z2,z3,z5,z6]),(0,[z32,z8,z1,z2,z3,z5,z6]),(1,[z51,z2,z3,z4,z5,z40]),(0,[z1,z276,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z164,z4,z6]),(0,[z1,z2,z156,z3,z4,z88,z5])],[(1,[z1,z2,z103,z4,z5,z6]),(0,[z1,z90,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z277,z5,z6]),(0,[z1,z2,z278,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z279,z5,z6])],[(0,[z8,z2,z3,z4,z5,z123,z6]),(0,[z64,z1,z25,z2,z3,z5,z6]),(1,[z280,z2,z3,z4,z5,z6]),(0,[z32,z1,z25,z2,z3,z5,z6]),(1,[z2,z3,z4,z281,z5,z6]),(0,[z282,z2,z3,z4,z5,z6,z68]),(0,[z1,z2,z4,z283,z5,z6,z37])]],
   [[(0,[z173,z8,z2,z3,z4,z5,z6]),(0,[z1,z119,z2,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z284,z5,z6]),(0,[z1,z2,z3,z4,z285,z5,z6]),(1,[z1,z2,z286,z3,z4,z6]),(0,[z287,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z288,z5,z6])],[(0,[z289,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z5,z6,z68]),(0,[z2,z3,z11,z4,z5,z147,z6]),(0,[z1,z290,z2,z3,z4,z5,z6]),(0,[z1,z2,z124,z3,z4,z33,z5])],[(0,[z291,z1,z2,z80,z3,z4,z5]),(0,[z31,z2,z3,z23,z4,z5,z6]),(0,[z1,z2,z3,z185,z4,z5,z6]),(1,[z292,z2,z3,z4,z5,z6]),(0,[z293,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z294]),(1,[z1,z2,z3,z4,z19,z72])],[(1,[z55,z2,z3,z4,z123,z6]),(0,[z1,z2,z3,z4,z5,z6,z295]),(1,[z1,z2,z138,z188,z5,z6]),(0,[z1,z296,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z132,z5,z6,z72]),(0,[z1,z297,z2,z3,z4,z5,z6])],[(0,[z225,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z298,z5,z6]),(0,[z1,z299,z2,z3,z4,z5,z6]),(0,[z155,z1,z2,z3,z4,z5,z6]),(0,[z203,z1,z2,z3,z4,z5,z6])],[(0,[z300,z1,z2,z3,z4,z5,z6]),(0,[z1,z301,z2,z3,z4,z5,z6])],[(0,[z225,z1,z2,z28,z3,z4,z6]),(0,[z1,z302,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z303]),(0,[z1,z2,z304,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z67,z5,z6]),(0,[z1,z2,z3,z115,z5,z6,z194])],[(0,[z1,z2,z3,z4,z5,z123,z6])]],
   [[(0,[z305,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z103,z3,z4,z5,z6])],[(0,[z173,z1,z2,z108,z4,z5,z6]),(0,[z1,z2,z3,z4,z306,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z307]),(0,[z1,z2,z308,z3,z4,z5,z6])],[(0,[z1,z309,z2,z3,z4,z5,z6]),(0,[z1,z2,z188,z4,z26,z5,z6])],[(0,[z219,z1,z2,z80,z3,z5,z6]),(0,[z8,z2,z3,z4,z4,z5,z6]),(0,[z266,z1,z2,z3,z4,z5,z6]),(0,[z266,z1,z3,z4,z5,z6,z68]),(0,[z266,z1,z3,z4,z5,z147,z6]),(0,[z1,z2,z3,z260,z4,z5,z6]),(0,[z1,z50,z2,z3,z115,z5,z6])],[(0,[z56,z2,z80,z3,z4,z5,z6]),(0,[z225,z1,z2,z250,z4,z5,z6]),(0,[z1,z2,z3,z4,z310,z5,z6]),(0,[z311,z2,z3,z4,z5,z6,z37])],[(0,[z312,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z313,z4,z33,z5])],[(0,[z2,z3,z11,z4,z139,z5,z6]),(0,[z1,z2,z314,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z315,z5,z6]),(0,[z1,z2,z3,z316,z4,z5,z6]),(0,[z32,z1,z90,z3,z4,z5,z6]),(0,[z1,z209,z3,z91,z4,z5,z6]),(0,[z1,z317,z2,z3,z4,z5,z6]),(0,[z1,z318,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z47,z319,z5,z6])]],
   [[(0,[z1,z320,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z47,z5,z6]),(0,[z55,z8,z2,z3,z4,z5,z6]),(0,[z292,z2,z3,z4,z33,z5,z6]),(0,[z217,z2,z3,z4,z5,z6,z194])],[(0,[z321,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z22,z3,z4,z6]),(1,[z8,z86,z2,z3,z5,z6]),(0,[z8,z2,z3,z4,z5,z40,z6]),(0,[z55,z31,z2,z3,z4,z5,z6]),(0,[z1,z90,z2,z91,z4,z5,z6])],[(0,[z322,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z323,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z4,z5,z6])],[(0,[z324,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z325,z3,z4,z5,z6]),(0,[z1,z2,z3,z326,z4,z5,z6]),(0,[z1,z327,z2,z3,z4,z5,z6]),(0,[z328,z2,z3,z4,z5,z6,z95]),(1,[z329,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z46,z6,z37])],[(0,[z92,z2,z3,z11,z4,z5,z6]),(0,[z1,z330,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z331]),(0,[z1,z18,z2,z3,z4,z5,z147]),(0,[z1,z332,z2,z3,z4,z5,z6]),(0,[z1,z50,z2,z3,z4,z47,z5])],[(0,[z1,z2,z3,z4,z333,z5,z6]),(0,[z334,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z335,z3,z4,z5,z6]),(0,[z93,z51,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z336])],[(0,[z8,z2,z3,z151,z4,z5,z6]),(0,[z2,z3,z11,z4,z26,z5,z6]),(0,[z1,z322,z2,z3,z4,z5,z6]),(0,[z280,z2,z3,z91,z4,z5,z6]),(0,[z1,z2,z3,z337,z4,z5,z6]),(0,[z1,z338,z2,z3,z4,z5,z6]),(1,[z2,z339,z3,z4,z5,z6])],[(0,[z18,z2,z3,z11,z4,z5,z6]),(0,[z1,z340,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z341,z5,z6,z95])]],
   [[(0,[z8,z2,z3,z4,z5,z6,z95]),(0,[z8,z2,z3,z115,z4,z5,z6]),(0,[z342,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z343]),(0,[z1,z2,z3,z4,z47,z5,z6]),(0,[z344,z1,z2,z3,z4,z5,z6])],[(1,[z8,z2,z3,z11,z5,z6]),(0,[z1,z2,z3,z4,z5,z40,z6]),(0,[z1,z345,z2,z3,z4,z5,z6])],[(0,[z8,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z346])],[(0,[z2,z3,z11,z4,z106,z5,z6]),(0,[z51,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z188,z4,z88,z5,z6]),(0,[z1,z2,z3,z46,z5,z6,z37]),(1,[z311,z2,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z4,z106,z6])],[(0,[z1,z2,z347,z3,z4,z5,z6]),(0,[z2,z3,z188,z11,z4,z5,z6]),(0,[z1,z348,z2,z3,z4,z5,z6]),(0,[z1,z2,z28,z3,z4,z26,z6]),(0,[z1,z2,z3,z4,z349,z5,z6])],[(0,[z1,z2,z3,z4,z5,z350,z6]),(0,[z31,z1,z18,z2,z3,z4,z5]),(0,[z1,z2,z3,z351,z4,z5,z6]),(0,[z93,z1,z3,z4,z146,z5,z6]),(0,[z352,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z353,z3,z4,z5,z6]),(0,[z93,z1,z2,z156,z3,z4,z5]),(0,[z93,z1,z50,z2,z3,z4,z5]),(0,[z1,z2,z156,z3,z115,z4,z5]),(0,[z1,z2,z3,z4,z354,z5,z6])],[(1,[z8,z2,z138,z3,z5,z6]),(0,[z8,z2,z3,z188,z4,z5,z6]),(0,[z1,z2,z3,z4,z355,z5,z6]),(0,[z1,z356,z2,z3,z4,z5,z6]),(0,[z1,z119,z2,z28,z4,z5,z6])]],
   [[(0,[z8,z18,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z357]),(0,[z1,z2,z3,z115,z4,z5,z6])],[(0,[z1,z358,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z359,z5,z6]),(0,[z1,z2,z360,z3,z4,z5,z6]),(0,[z1,z119,z2,z3,z46,z4,z6]),(0,[z1,z9,z2,z4,z26,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z361,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z362,z5,z6]),(0,[z1,z2,z3,z4,z363,z5,z6]),(1,[z1,z2,z4,z341,z5,z6]),(0,[z364,z2,z28,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z365])],[(0,[z366,z1,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z195]),(0,[z31,z1,z2,z3,z4,z5,z40]),(0,[z367,z1,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z29]),(0,[z368,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z369,z4,z5,z6])],[(0,[z31,z39,z2,z3,z4,z5,z6]),(0,[z92,z1,z2,z23,z4,z5,z6]),(0,[z1,z370,z2,z3,z23,z4,z6]),(0,[z31,z2,z3,z11,z4,z5,z6]),(1,[z1,z179,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z371,z5,z6]),(0,[z1,z2,z3,z4,z5,z372,z6]),(0,[z266,z1,z2,z3,z4,z19,z6]),(0,[z1,z373,z2,z3,z4,z5,z6]),(0,[z1,z25,z2,z3,z4,z5,z6]),(0,[z2,z28,z215,z3,z4,z5,z6]),(0,[z1,z2,z3,z374,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z202]),(0,[z1,z375,z2,z3,z4,z5,z6])],[(0,[z180,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z376,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z377,z5,z6]),(1,[z2,z3,z4,z5,z6,z52])]],
   [[(0,[z92,z2,z80,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z378,z5,z6]),(0,[z92,z1,z90,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z379]),(0,[z380,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z381,z4,z5,z6]),(1,[z32,z1,z3,z33,z5,z6]),(1,[z1,z2,z4,z382,z5,z6]),(0,[z1,z2,z3,z383,z4,z5,z6])],[(0,[z384,z1,z2,z3,z4,z5,z6]),(0,[z385,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z5,z6,z84]),(1,[z1,z2,z386,z4,z5,z6]),(0,[z1,z2,z3,z4,z247,z5,z6]),(0,[z1,z2,z3,z387,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z388])],[(0,[z219,z1,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z24,z5,z6]),(0,[z389,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z390,z5,z6]),(0,[z266,z1,z172,z2,z3,z4,z6])],[(0,[z180,z1,z80,z3,z4,z5,z6]),(0,[z8,z2,z209,z3,z4,z5,z6]),(0,[z266,z8,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z264,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z391]),(0,[z1,z2,z117,z3,z4,z5,z6]),(0,[z1,z2,z386,z4,z33,z5,z6]),(0,[z266,z1,z2,z3,z4,z6,z68]),(0,[z1,z2,z3,z4,z5,z392,z6]),(0,[z1,z2,z251,z3,z4,z5,z6]),(0,[z1,z9,z18,z2,z3,z4,z5]),(0,[z1,z393,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z394,z5,z6])],[(0,[z8,z64,z2,z3,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z5,z6]),(0,[z290,z2,z3,z11,z4,z5,z6]),(0,[z32,z1,z2,z3,z4,z5,z6]),(0,[z1,z25,z2,z4,z30,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z72]),(0,[z1,z2,z3,z4,z5,z6,z29]),(0,[z1,z2,z3,z395,z4,z5,z6])],[(0,[z1,z2,z3,z4,z319,z5,z6])],[(1,[z1,z79,z2,z4,z5,z6]),(0,[z396,z1,z2,z3,z4,z5,z6]),(0,[z225,z1,z119,z2,z3,z4,z6]),(1,[z1,z2,z397,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z398,z6])],[(0,[z8,z2,z3,z4,z30,z5,z6]),(1,[z104,z2,z3,z4,z5,z6]),(1,[z1,z340,z2,z3,z5,z6]),(0,[z1,z2,z399,z3,z4,z5,z6]),(0,[z1,z2,z400,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z283,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z401]),(0,[z112,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z402]),(0,[z196,z92,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z403,z6]),(0,[z1,z2,z404,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z405]),(0,[z1,z406,z2,z3,z4,z5,z6]),(0,[z1,z2,z407,z3,z4,z5,z6])],[(0,[z1,z2,z23,z4,z26,z5,z6]),(0,[z2,z3,z11,z4,z5,z6,z120]),(0,[z50,z2,z3,z11,z4,z5,z6]),(0,[z2,z408,z3,z91,z4,z5,z6]),(0,[z1,z2,z409,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z247,z6]),(0,[z1,z50,z18,z2,z3,z4,z5]),(0,[z1,z410,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z46,z4,z106,z6]),(0,[z411,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z108,z4,z26,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z68]),(0,[z1,z2,z3,z4,z5,z147,z6]),(0,[z1,z248,z2,z3,z4,z5,z6]),(0,[z1,z2,z412,z3,z4,z5,z6])],[(0,[z1,z2,z413,z3,z4,z5,z6]),(0,[z1,z9,z25,z2,z4,z5,z6]),(0,[z414,z1,z2,z3,z4,z5,z6])],[(1,[z180,z56,z3,z4,z5,z6]),(0,[z183,z1,z2,z3,z4,z5,z6]),(0,[z415,z1,z2,z3,z4,z5,z6])],[(0,[z207,z1,z2,z80,z3,z4,z6]),(0,[z1,z2,z256,z4,z33,z5,z6]),(0,[z1,z2,z3,z4,z416,z5,z6]),(0,[z1,z2,z3,z4,z417,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z418])],[(0,[z419,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z33,z5,z6]),(1,[z1,z90,z91,z4,z5,z6]),(0,[z1,z2,z156,z3,z4,z5,z29])],[(0,[z223,z1,z2,z3,z4,z5,z6]),(0,[z2,z108,z3,z11,z4,z5,z6]),(0,[z8,z2,z3,z4,z139,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z420]),(0,[z421,z1,z2,z3,z4,z5,z6]),(0,[z1,z90,z2,z188,z4,z5,z6]),(0,[z280,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z422,z1,z2,z3,z4,z5,z6]),(0,[z1,z90,z3,z197,z4,z5,z6]),(0,[z196,z1,z2,z209,z4,z5,z6]),(0,[z1,z2,z423,z3,z4,z5,z6]),(0,[z424,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z50,z2,z3,z4,z5])],[(0,[z291,z1,z2,z3,z4,z5,z6]),(0,[z8,z90,z2,z3,z4,z5,z6]),(0,[z8,z1,z2,z3,z24,z5,z6]),(0,[z2,z314,z3,z11,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z139,z6]),(0,[z55,z1,z162,z2,z3,z4,z6]),(1,[z1,z2,z4,z425,z5,z6])],[(0,[z8,z8,z2,z3,z4,z5,z6]),(0,[z1,z426,z2,z3,z4,z5,z6]),(0,[z1,z2,z427,z3,z4,z5,z6]),(0,[z1,z86,z2,z3,z4,z5,z6])],[(0,[z2,z3,z11,z197,z4,z5,z6]),(0,[z1,z428,z2,z3,z4,z5,z6])],[(0,[z39,z1,z80,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z429,z5,z6]),(0,[z2,z3,z4,z430,z30,z5,z6]),(0,[z1,z431,z2,z3,z4,z5,z6])],[(0,[z39,z1,z56,z3,z4,z5,z6]),(1,[z1,z2,z3,z313,z4,z5]),(1,[z1,z2,z124,z3,z4,z5]),(0,[z1,z119,z9,z2,z4,z5,z6])],[(0,[z8,z172,z2,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z5,z6,z37]),(0,[z1,z3,z4,z432,z30,z5,z6]),(0,[z1,z2,z3,z87,z4,z30,z5]),(0,[z433,z1,z2,z3,z4,z5,z6])],[(0,[z1,z413,z3,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z139,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z434]),(0,[z1,z2,z3,z4,z5,z6,z435]),(0,[z51,z1,z2,z156,z3,z4,z5]),(0,[z1,z162,z2,z3,z4,z5,z6]),(0,[z266,z1,z2,z3,z4,z146,z6]),(1,[z1,z248,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z436]),(0,[z1,z2,z28,z3,z4,z6,z120])]],
   [[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z437,z4,z5,z6]),(1,[z1,z302,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z438,z5,z6])],[(0,[z39,z2,z108,z3,z4,z5,z6]),(0,[z56,z2,z3,z4,z5,z40,z6]),(0,[z1,z2,z3,z439,z4,z5,z6]),(0,[z440,z1,z2,z3,z4,z5,z6]),(0,[z1,z441,z2,z3,z4,z5,z6]),(0,[z1,z119,z2,z3,z4,z5,z6]),(1,[z1,z36,z2,z3,z106,z6])],[(0,[z442,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z23,z4,z88,z5,z6]),(0,[z93,z1,z27,z2,z3,z4,z5]),(0,[z1,z443,z2,z3,z4,z5,z6])],[(1,[z1,z2,z444,z3,z5,z6]),(0,[z2,z3,z23,z11,z4,z5,z6]),(0,[z1,z2,z108,z4,z88,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z445]),(0,[z1,z446,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z447,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z448]),(0,[z1,z3,z4,z5,z147,z6,z95]),(0,[z1,z172,z2,z3,z4,z6,z72]),(0,[z1,z2,z3,z449,z4,z5,z6])],[(0,[z1,z2,z286,z3,z91,z4,z6]),(0,[z266,z1,z3,z197,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z450,z68]),(0,[z1,z2,z3,z451,z4,z5,z6]),(0,[z452,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z134,z37])],[(0,[z453,z1,z2,z3,z4,z5,z6]),(0,[z1,z119,z90,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z454,z5,z6]),(0,[z1,z60,z2,z3,z4,z5,z6]),(0,[z1,z172,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z455,z5,z6]),(0,[z180,z2,z3,z23,z4,z5,z6]),(1,[z92,z2,z108,z4,z5,z6]),(0,[z266,z225,z1,z2,z3,z4,z6]),(0,[z1,z456,z2,z3,z4,z5,z6]),(0,[z1,z2,z457,z3,z4,z5,z6]),(0,[z1,z2,z3,z458,z4,z5,z6]),(1,[z1,z2,z3,z94,z5,z6]),(0,[z1,z2,z138,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z459])]],
   [[(0,[z460,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z461,z3,z4,z5,z6]),(0,[z196,z1,z9,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z462]),(0,[z1,z2,z28,z4,z26,z5,z6]),(0,[z1,z375,z2,z4,z5,z6,z72])],[(0,[z1,z2,z122,z3,z4,z5,z6]),(0,[z1,z2,z22,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z5,z6,z463]),(1,[z2,z117,z3,z4,z5,z6]),(0,[z1,z2,z464,z3,z4,z5,z6]),(1,[z328,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z465,z6]),(0,[z1,z2,z3,z4,z466,z5,z6]),(0,[z344,z2,z3,z4,z5,z6,z72])],[(0,[z1,z2,z3,z467,z4,z5,z6]),(0,[z1,z2,z3,z4,z468,z5,z6]),(0,[z1,z469,z2,z3,z4,z5,z6]),(0,[z470,z1,z2,z3,z4,z5,z6]),(0,[z1,z25,z2,z3,z30,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z72]),(0,[z471,z1,z2,z3,z4,z5,z6]),(0,[z64,z1,z2,z3,z24,z5,z6]),(0,[z225,z1,z2,z3,z4,z123,z6]),(0,[z1,z2,z472,z3,z4,z5,z6])],[(0,[z173,z196,z1,z2,z4,z5,z6]),(0,[z196,z1,z2,z3,z4,z5,z6]),(0,[z1,z172,z162,z2,z3,z4,z6]),(0,[z473,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z106,z47,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z474])],[(0,[z8,z27,z2,z3,z4,z5,z6]),(0,[z196,z1,z209,z3,z4,z5,z6]),(0,[z1,z18,z2,z3,z115,z4,z5]),(0,[z1,z2,z475,z3,z4,z5,z6])],[(0,[z31,z56,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z476]),(0,[z1,z2,z3,z4,z98,z5,z37])],[(0,[z477,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z408,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z478]),(1,[z1,z2,z171,z3,z4,z5]),(1,[z364,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z479,z5,z6])]],
   [[(0,[z180,z56,z2,z3,z4,z5,z6]),(0,[z8,z480,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z481,z5,z6]),(0,[z112,z1,z3,z4,z5,z6,z72])],[(0,[z39,z180,z2,z3,z4,z5,z6]),(0,[z1,z340,z2,z3,z91,z5,z6]),(0,[z1,z2,z3,z482,z4,z5,z6]),(1,[z1,z2,z3,z4,z178,z6])],[(0,[z1,z79,z2,z3,z4,z5,z6]),(0,[z483,z1,z2,z3,z4,z5,z6]),(0,[z196,z1,z119,z2,z4,z5,z6]),(0,[z1,z484,z2,z3,z4,z5,z6]),(0,[z1,z50,z2,z3,z4,z5,z194])],[(1,[z173,z2,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z362,z5,z6]),(0,[z1,z2,z3,z4,z485,z5,z6]),(0,[z32,z1,z86,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z141,z5,z6]),(0,[z1,z2,z3,z4,z486,z5,z6]),(0,[z487,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z488,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z72])],[(0,[z2,z3,z11,z4,z5,z6,z489]),(0,[z55,z225,z2,z3,z4,z5,z6]),(1,[z1,z2,z185,z4,z5,z6]),(0,[z490,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z122,z80,z3,z4,z5]),(0,[z31,z92,z2,z3,z4,z5,z6]),(0,[z1,z18,z2,z156,z3,z4,z5]),(0,[z364,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z491,z3,z4,z5,z6]),(0,[z1,z492,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z493,z4,z5,z6]),(0,[z419,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z19,z5,z6]),(0,[z225,z1,z2,z3,z4,z5,z6]),(0,[z1,z494,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z495])],[(0,[z180,z92,z2,z3,z4,z5,z6]),(0,[z2,z108,z3,z23,z4,z5,z6]),(0,[z1,z119,z27,z2,z3,z4,z6]),(0,[z1,z2,z3,z496,z4,z5,z6]),(1,[z1,z231,z2,z3,z4,z5])]],
   [[(0,[z1,z480,z2,z3,z4,z5,z6]),(0,[z497,z1,z2,z3,z4,z5,z6]),(0,[z328,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z498,z6]),(0,[z1,z2,z3,z4,z5,z499,z6]),(0,[z93,z1,z3,z4,z5,z6,z95]),(0,[z1,z2,z193,z3,z4,z30,z5]),(0,[z1,z2,z3,z500,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z84]),(0,[z501,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z502,z5,z6])],[(0,[z1,z2,z118,z4,z5,z6,z68]),(0,[z1,z2,z3,z503,z4,z5,z6]),(0,[z1,z504,z2,z3,z4,z5,z6])],[(0,[z93,z2,z3,z11,z4,z5,z6]),(0,[z2,z3,z11,z11,z4,z5,z6]),(0,[z1,z129,z2,z3,z4,z5,z6])],[(1,[z39,z80,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z505]),(0,[z92,z2,z3,z4,z5,z40,z6]),(0,[z262,z8,z2,z3,z4,z5,z6]),(0,[z1,z2,z506,z3,z4,z5,z6]),(0,[z55,z1,z2,z28,z3,z4,z6]),(1,[z282,z2,z3,z4,z5,z6]),(0,[z1,z2,z156,z3,z4,z5,z72]),(0,[z1,z507,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z508,z5,z6])],[(0,[z1,z2,z509,z3,z4,z5,z6]),(0,[z8,z36,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z425,z5,z6,z194]),(0,[z1,z2,z510,z3,z4,z5,z6])],[(0,[z511,z1,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z33,z5,z6]),(0,[z1,z2,z3,z4,z512,z5,z6]),(0,[z1,z513,z2,z3,z4,z5,z6]),(0,[z196,z1,z2,z91,z4,z5,z6]),(0,[z1,z162,z2,z3,z4,z6,z68]),(0,[z1,z2,z3,z4,z5,z6,z514]),(0,[z515,z1,z2,z3,z4,z5,z6]),(0,[z1,z516,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z357,z37])]],
   [[(1,[z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z517,z6]),(0,[z266,z1,z162,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z518]),(0,[z1,z2,z3,z4,z5,z6,z519])],[(0,[z520,z1,z2,z3,z4,z5,z6]),(0,[z8,z25,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z521]),(0,[z1,z2,z3,z4,z5,z522,z6]),(1,[z1,z2,z316,z4,z5,z6]),(0,[z32,z1,z3,z4,z33,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z523])],[(0,[z1,z524,z2,z3,z4,z5,z6]),(0,[z8,z2,z376,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z52,z95]),(0,[z1,z2,z3,z4,z525,z5,z6])],[(0,[z1,z2,z3,z4,z5,z526,z6]),(0,[z2,z3,z4,z281,z33,z5,z6])],[(1,[z1,z370,z2,z3,z4,z6]),(0,[z1,z86,z2,z3,z197,z5,z6]),(0,[z1,z2,z171,z3,z4,z5,z68]),(0,[z1,z9,z172,z2,z3,z4,z5])],[(0,[z92,z1,z2,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z132,z5,z6])],[(0,[z334,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z212,z3,z4,z6]),(0,[z56,z2,z3,z4,z139,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z527]),(0,[z2,z3,z238,z11,z4,z5,z6]),(0,[z2,z3,z115,z11,z4,z5,z6]),(0,[z528,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z529,z6]),(0,[z1,z2,z3,z4,z33,z5,z6]),(1,[z1,z54,z2,z4,z5,z6]),(0,[z1,z50,z2,z3,z4,z19,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z517,z6]),(0,[z530,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z48,z6,z194])],[(0,[z1,z2,z444,z80,z3,z5,z6]),(0,[z1,z77,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z88,z178,z6])],[(0,[z1,z119,z2,z108,z4,z5,z6]),(0,[z2,z3,z11,z4,z88,z5,z6]),(0,[z1,z2,z3,z531,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z450]),(1,[z1,z2,z118,z4,z5,z6]),(0,[z2,z156,z323,z3,z4,z5,z6]),(0,[z1,z109,z2,z3,z4,z88,z6]),(0,[z1,z2,z532,z3,z4,z5,z6])],[(0,[z1,z2,z533,z3,z4,z5,z6]),(0,[z534,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z535,z6]),(0,[z1,z2,z138,z3,z30,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z536]),(0,[z1,z2,z3,z4,z5,z537,z6]),(0,[z2,z28,z3,z11,z4,z5,z6]),(0,[z1,z538,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z539,z6]),(0,[z1,z2,z3,z197,z4,z5,z6]),(0,[z1,z36,z162,z2,z3,z4,z6])],[(0,[z8,z2,z3,z4,z5,z6,z68]),(0,[z8,z2,z3,z4,z5,z147,z6]),(1,[z2,z408,z3,z4,z5,z6]),(0,[z1,z2,z3,z540,z4,z5,z6]),(0,[z1,z541,z2,z3,z4,z5,z6]),(0,[z542,z1,z2,z3,z4,z5,z6])],[(0,[z8,z51,z2,z3,z4,z5,z6]),(0,[z266,z55,z1,z2,z3,z4,z6]),(0,[z1,z543,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z544]),(0,[z32,z1,z3,z4,z5,z147,z6]),(0,[z1,z2,z3,z4,z545,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z37])]],
   [[(1,[z291,z1,z2,z3,z4,z5]),(0,[z2,z3,z11,z4,z146,z5,z6]),(0,[z1,z2,z3,z4,z546,z5,z6]),(0,[z1,z27,z2,z3,z4,z19,z6])],[(0,[z1,z2,z3,z4,z5,z6,z547]),(0,[z85,z1,z2,z3,z4,z5,z6])],[(0,[z196,z1,z90,z3,z4,z5,z6]),(0,[z1,z2,z548,z3,z4,z5,z6])],[(0,[z225,z2,z3,z4,z139,z5,z6]),(0,[z1,z2,z3,z4,z549,z5,z6]),(0,[z1,z162,z2,z3,z4,z146,z6]),(0,[z1,z2,z3,z4,z550,z5,z6]),(1,[z2,z323,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z551,z5,z6])],[(0,[z1,z530,z2,z3,z4,z5,z6]),(0,[z32,z1,z2,z3,z47,z5,z6]),(0,[z1,z86,z3,z197,z4,z5,z6]),(0,[z1,z2,z188,z4,z30,z5,z6]),(0,[z1,z2,z3,z552,z4,z5,z6]),(0,[z1,z27,z172,z2,z3,z4,z6]),(0,[z1,z2,z553,z3,z4,z5,z6])],[(0,[z1,z2,z554,z3,z4,z5,z6]),(0,[z8,z86,z2,z3,z4,z5,z6]),(0,[z1,z555,z2,z3,z4,z5,z6]),(0,[z51,z1,z18,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z556,z5,z6]),(0,[z86,z2,z78,z3,z4,z5,z6]),(0,[z1,z2,z557,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z558]),(0,[z1,z2,z3,z4,z5,z6,z559])],[(0,[z560,z1,z2,z3,z4,z5,z6]),(1,[z8,z25,z2,z3,z5,z6]),(0,[z2,z3,z91,z11,z4,z5,z6]),(0,[z1,z561,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z67,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z562]),(0,[z1,z563,z2,z3,z4,z5,z6]),(0,[z1,z27,z2,z3,z4,z5,z72])],[(0,[z31,z1,z2,z3,z4,z5,z6]),(0,[z1,z86,z2,z3,z115,z5,z6])]],
   [[(0,[z1,z2,z3,z564,z4,z5,z6]),(0,[z497,z8,z2,z3,z4,z5,z6]),(0,[z32,z266,z1,z3,z4,z5,z6]),(0,[z565,z1,z2,z3,z4,z5,z6]),(0,[z266,z1,z2,z28,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z566])],[(0,[z180,z1,z2,z3,z4,z5,z6]),(0,[z90,z2,z3,z11,z4,z5,z6]),(0,[z1,z567,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z568]),(1,[z1,z9,z2,z4,z5,z29])],[(0,[z1,z2,z3,z4,z5,z569,z6]),(0,[z180,z1,z209,z3,z4,z5,z6]),(0,[z8,z162,z2,z3,z4,z5,z6]),(0,[z1,z209,z3,z197,z4,z5,z6]),(0,[z1,z2,z3,z161,z4,z5,z6]),(0,[z1,z119,z2,z188,z4,z5,z6]),(0,[z1,z27,z2,z3,z115,z4,z5])],[(0,[z570,z1,z2,z3,z4,z5,z6]),(0,[z39,z2,z3,z11,z4,z5,z6]),(0,[z55,z2,z3,z23,z4,z5,z6]),(0,[z51,z1,z2,z3,z4,z5,z40])],[(0,[z8,z119,z2,z3,z4,z5,z6]),(0,[z2,z3,z254,z11,z4,z5,z6]),(0,[z1,z2,z571,z3,z4,z5,z6]),(0,[z1,z2,z3,z46,z4,z5,z6]),(0,[z217,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z572,z4,z5,z6]),(0,[z51,z2,z3,z11,z4,z5,z6]),(0,[z51,z1,z2,z3,z4,z5,z84]),(1,[z1,z2,z573,z3,z4,z5]),(0,[z1,z25,z2,z138,z4,z5,z6]),(0,[z1,z2,z397,z3,z4,z30,z6]),(0,[z210,z1,z2,z3,z4,z5,z6]),(1,[z1,z375,z2,z4,z5,z6])],[(0,[z8,z225,z2,z3,z4,z5,z6]),(0,[z1,z129,z2,z3,z91,z4,z5]),(0,[z1,z2,z3,z4,z574,z5,z6]),(0,[z266,z1,z36,z2,z3,z4,z6])],[(0,[z511,z8,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z575,z6])]],
   [[(0,[z8,z196,z2,z3,z4,z5,z6]),(1,[z1,z2,z190,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z576]),(0,[z1,z2,z138,z188,z4,z5,z6]),(0,[z1,z2,z3,z577,z4,z5,z6])],[(0,[z1,z578,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z283,z5,z6]),(0,[z1,z36,z2,z3,z4,z19,z6])],[(0,[z8,z2,z138,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z26,z5,z6]),(0,[z1,z2,z579,z3,z91,z5,z6]),(0,[z1,z86,z2,z3,z47,z5,z6]),(0,[z1,z119,z2,z3,z4,z6,z72]),(0,[z1,z27,z50,z2,z3,z4,z5])],[(0,[z92,z2,z3,z4,z139,z5,z6]),(0,[z1,z2,z3,z4,z580,z5,z6])],[(1,[z1,z413,z3,z4,z5,z6]),(0,[z1,z2,z42,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z581,z5,z6]),(0,[z582,z1,z2,z3,z4,z5,z6]),(0,[z1,z179,z2,z3,z4,z6,z194])],[(0,[z361,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z5,z6,z194]),(0,[z1,z2,z3,z4,z5,z6,z489]),(0,[z55,z1,z119,z2,z3,z4,z6]),(0,[z1,z583,z2,z3,z4,z5,z6]),(0,[z196,z1,z2,z188,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z6]),(1,[z210,z2,z3,z4,z5,z6])],[(0,[z584,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z40,z6,z84]),(0,[z105,z1,z2,z3,z4,z5,z6]),(0,[z585,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z134]),(0,[z1,z3,z4,z5,z6,z586,z194])],[(0,[z587,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z23,z4,z5,z6]),(0,[z334,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z106,z5,z6]),(0,[z588,z1,z2,z3,z4,z5,z6]),(0,[z2,z138,z3,z11,z4,z5,z6]),(0,[z1,z589,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z115,z5,z194]),(1,[z2,z3,z4,z5,z6,z202]),(0,[z1,z2,z3,z4,z19,z5,z6])]],
   [[(0,[z1,z2,z444,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z590,z5,z6]),(0,[z8,z1,z86,z2,z3,z5,z6]),(0,[z25,z2,z3,z11,z4,z5,z6]),(0,[z31,z51,z2,z3,z4,z5,z6]),(0,[z1,z591,z2,z3,z4,z5,z6]),(0,[z292,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z592]),(0,[z1,z2,z3,z4,z5,z6,z593]),(1,[z2,z3,z4,z5,z6,z450]),(0,[z1,z2,z3,z4,z5,z6,z594]),(0,[z329,z2,z3,z4,z30,z5,z6]),(0,[z203,z1,z3,z4,z5,z6,z194])],[(0,[z595,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z573,z3,z4,z5,z6]),(0,[z1,z596,z2,z3,z4,z5,z6]),(0,[z1,z2,z397,z3,z4,z5,z6]),(1,[z1,z60,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z597,z5,z6])],[(0,[z1,z2,z250,z3,z4,z5,z6]),(0,[z1,z9,z90,z2,z4,z5,z6]),(0,[z598,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z599,z5,z6]),(0,[z1,z119,z162,z2,z3,z4,z6]),(0,[z93,z1,z2,z3,z4,z19,z5]),(0,[z1,z2,z3,z4,z26,z5,z6]),(0,[z1,z2,z215,z3,z4,z5,z6]),(0,[z1,z2,z600,z3,z4,z5,z6]),(1,[z344,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z388])],[(0,[z39,z1,z209,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z49,z5,z6]),(0,[z1,z601,z2,z3,z4,z5,z6]),(0,[z2,z3,z15,z11,z4,z5,z6]),(0,[z1,z2,z3,z602,z4,z5,z6]),(0,[z1,z2,z579,z3,z4,z5,z6]),(0,[z603,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z164,z4,z33,z6]),(0,[z604,z1,z2,z3,z4,z5,z6]),(0,[z1,z50,z2,z3,z4,z5,z6])],[(0,[z2,z3,z23,z4,z5,z40,z6]),(0,[z385,z8,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z605,z4,z5,z6]),(0,[z1,z2,z3,z4,z606,z5,z6]),(0,[z1,z2,z28,z3,z46,z4,z6])],[(0,[z1,z2,z3,z4,z341,z5,z6]),(0,[z1,z2,z3,z607,z4,z5,z6])],[(0,[z173,z39,z2,z3,z4,z5,z6]),(0,[z173,z2,z3,z11,z4,z5,z6]),(1,[z1,z2,z608,z3,z5,z6]),(1,[z1,z2,z28,z4,z26,z6]),(0,[z1,z54,z2,z4,z5,z6,z194]),(1,[z2,z3,z4,z319,z5,z6])],[(0,[z39,z2,z80,z3,z4,z5,z6]),(0,[z92,z1,z2,z108,z4,z5,z6]),(0,[z32,z8,z2,z3,z4,z5,z6]),(0,[z609,z1,z2,z3,z4,z5,z6]),(0,[z610,z1,z2,z3,z4,z5,z6]),(0,[z611,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z612,z5,z6]),(0,[z1,z2,z3,z4,z613,z5,z6]),(0,[z614,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z106,z5,z6])]],
   [[(0,[z1,z615,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z10,z4,z5,z6]),(0,[z1,z2,z3,z616,z4,z5,z6]),(0,[z1,z2,z3,z4,z432,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z586])],[(0,[z1,z2,z608,z3,z4,z5,z6]),(0,[z330,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z617,z5,z6]),(0,[z618,z1,z2,z3,z4,z5,z6]),(0,[z490,z1,z3,z4,z5,z6,z37])],[(0,[z1,z25,z2,z3,z188,z5,z6]),(0,[z1,z2,z3,z619,z4,z5,z6])],[(0,[z8,z2,z3,z4,z88,z5,z6]),(0,[z1,z2,z190,z3,z4,z33,z6]),(0,[z1,z2,z3,z4,z382,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z620]),(0,[z621,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z622,z5,z6]),(0,[z1,z2,z623,z3,z4,z5,z6])],[(0,[z31,z2,z3,z4,z139,z5,z6]),(0,[z1,z2,z3,z386,z4,z5,z6]),(0,[z1,z2,z4,z382,z5,z6,z68]),(0,[z1,z2,z3,z4,z430,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z84]),(0,[z2,z3,z11,z4,z306,z5,z6]),(0,[z1,z2,z3,z4,z5,z624,z6]),(0,[z1,z2,z3,z4,z625,z5,z6]),(1,[z1,z2,z3,z87,z4,z5]),(0,[z626,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z627,z4,z5,z6])],[(0,[z1,z2,z108,z3,z4,z5,z6]),(0,[z1,z628,z2,z3,z4,z5,z6]),(0,[z119,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z629,z6]),(1,[z1,z119,z2,z4,z6,z120]),(0,[z1,z2,z3,z115,z46,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z630])],[(0,[z31,z8,z2,z3,z4,z5,z6]),(0,[z631,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z632,z5,z6])]],
   [[(0,[z1,z633,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z146,z5,z6]),(0,[z86,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z634,z4,z5,z6]),(0,[z1,z2,z3,z4,z635,z5,z6]),(0,[z1,z2,z4,z88,z5,z6,z29])],[(0,[z636,z1,z2,z3,z4,z5,z6]),(0,[z64,z1,z86,z2,z3,z5,z6]),(0,[z1,z90,z2,z4,z26,z5,z6]),(0,[z32,z1,z2,z3,z197,z5,z6])],[(0,[z637,z1,z2,z3,z4,z5,z6]),(0,[z32,z1,z3,z4,z146,z5,z6]),(0,[z1,z2,z3,z4,z638,z5,z6]),(0,[z1,z2,z3,z4,z88,z5,z6])],[(0,[z1,z2,z3,z4,z639,z5,z6]),(0,[z93,z1,z2,z3,z4,z5,z95]),(0,[z1,z2,z3,z115,z106,z5,z6]),(0,[z1,z2,z3,z640,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z120]),(0,[z1,z162,z2,z3,z4,z19,z6])],[(0,[z55,z39,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z641,z5,z6]),(0,[z642,z1,z2,z3,z4,z5,z6]),(0,[z55,z2,z3,z11,z4,z5,z6]),(0,[z1,z643,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z644,z5,z6]),(0,[z1,z2,z3,z4,z281,z5,z6]),(0,[z1,z2,z3,z313,z4,z5,z6]),(0,[z1,z2,z3,z645,z4,z5,z6]),(1,[z1,z3,z4,z432,z5,z6]),(1,[z1,z3,z4,z5,z6,z586])],[(0,[z1,z2,z3,z4,z5,z646,z6]),(0,[z180,z1,z90,z3,z4,z5,z6]),(0,[z173,z1,z2,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z647]),(0,[z1,z2,z3,z4,z5,z6,z648]),(0,[z8,z2,z3,z4,z5,z526,z6]),(0,[z2,z3,z11,z4,z4,z5,z6]),(0,[z225,z1,z2,z3,z4,z139,z6]),(0,[z225,z1,z162,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z212,z3,z4,z5,z6]),(0,[z1,z2,z608,z3,z23,z5,z6]),(0,[z1,z2,z3,z649,z4,z5,z6]),(0,[z1,z2,z650,z3,z4,z5,z6]),(0,[z266,z1,z119,z2,z3,z4,z6]),(1,[z1,z2,z3,z4,z141,z5]),(0,[z1,z2,z3,z4,z651,z5,z6])],[(0,[z1,z2,z80,z3,z4,z5,z6]),(0,[z1,z2,z286,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z146,z5,z6])],[(0,[z173,z1,z90,z2,z4,z5,z6]),(0,[z2,z3,z11,z4,z114,z5,z6]),(0,[z27,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z652,z5,z6]),(0,[z32,z1,z2,z3,z46,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z653])],[(0,[z2,z3,z46,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z654,z5,z6])],[(0,[z1,z2,z3,z4,z425,z5,z6])],[(0,[z2,z3,z11,z4,z5,z40,z6]),(0,[z1,z2,z3,z4,z5,z6,z120]),(0,[z1,z9,z2,z156,z4,z5,z6]),(0,[z1,z2,z3,z47,z5,z6,z194])],[(0,[z1,z2,z3,z4,z5,z6,z655]),(0,[z1,z2,z3,z656,z4,z5,z6]),(0,[z1,z2,z156,z4,z88,z5,z6])],[(0,[z587,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z197,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z657,z4,z5,z6]),(1,[z1,z174,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z658,z6]),(0,[z266,z1,z2,z3,z46,z4,z6]),(0,[z1,z2,z3,z4,z659,z5,z6])],[(0,[z1,z2,z3,z660,z4,z5,z6]),(1,[z155,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z61,z5,z6]),(0,[z1,z2,z3,z115,z4,z47,z5])],[(0,[z8,z2,z3,z4,z5,z6,z37]),(0,[z1,z302,z2,z3,z91,z4,z6]),(1,[z1,z2,z251,z3,z4,z6]),(0,[z1,z2,z4,z26,z88,z5,z6])],[(0,[z1,z90,z2,z4,z88,z5,z6]),(0,[z1,z2,z573,z3,z91,z4,z5]),(0,[z1,z2,z3,z612,z4,z5,z6]),(0,[z1,z2,z661,z3,z4,z5,z6]),(0,[z1,z2,z3,z383,z5,z6,z72]),(0,[z1,z2,z662,z3,z4,z5,z6])],[(1,[z207,z1,z2,z3,z4,z6]),(0,[z1,z370,z2,z3,z4,z5,z6]),(0,[z32,z64,z1,z2,z3,z5,z6]),(0,[z2,z3,z11,z4,z5,z6,z95]),(0,[z32,z1,z2,z3,z115,z5,z6]),(0,[z1,z2,z78,z3,z4,z5,z6]),(1,[z266,z1,z3,z4,z6,z68]),(0,[z282,z1,z2,z3,z4,z5,z6]),(0,[z1,z162,z2,z28,z3,z4,z6]),(0,[z1,z119,z25,z2,z4,z5,z6]),(0,[z1,z2,z663,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z664,z5,z6])],[(0,[z1,z2,z3,z23,z4,z5,z6]),(0,[z8,z2,z665,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z666,z6]),(0,[z1,z2,z667,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z668,z5,z6])],[(0,[z173,z2,z3,z23,z4,z5,z6]),(0,[z1,z9,z2,z108,z4,z5,z6]),(0,[z471,z8,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z669,z6]),(0,[z1,z2,z3,z670,z4,z5,z6]),(0,[z1,z2,z671,z3,z4,z5,z6]),(0,[z1,z162,z3,z4,z146,z5,z6]),(0,[z93,z1,z2,z3,z4,z5,z6])],[(0,[z2,z209,z3,z11,z4,z5,z6]),(0,[z31,z2,z3,z4,z5,z6,z84]),(1,[z1,z2,z579,z3,z5,z6]),(0,[z1,z2,z672,z3,z4,z5,z6]),(0,[z2,z138,z339,z3,z4,z5,z6]),(1,[z490,z1,z3,z4,z5,z6]),(1,[z1,z2,z4,z508,z5,z6])]],
   [[(0,[z39,z1,z90,z3,z4,z5,z6]),(0,[z223,z1,z2,z80,z4,z5,z6]),(0,[z1,z2,z3,z4,z673,z5,z6]),(0,[z674,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z197,z4,z33,z5,z6]),(0,[z1,z86,z2,z3,z46,z5,z6])],[(0,[z1,z2,z3,z4,z5,z675,z6]),(0,[z1,z119,z2,z3,z4,z26,z6])],[(0,[z2,z3,z23,z4,z139,z5,z6]),(1,[z2,z3,z4,z430,z5,z6]),(0,[z1,z676,z2,z3,z4,z5,z6]),(0,[z1,z2,z677,z3,z4,z5,z6]),(0,[z1,z231,z2,z3,z4,z5,z37])],[(1,[z1,z524,z2,z3,z5,z6]),(0,[z1,z2,z138,z3,z188,z5,z6])],[(0,[z1,z524,z2,z3,z23,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z678]),(0,[z1,z2,z4,z26,z5,z6,z120])],[(0,[z1,z2,z3,z4,z679,z5,z6]),(0,[z1,z2,z665,z3,z4,z5,z6]),(0,[z1,z2,z339,z3,z4,z5,z6])],[(0,[z1,z56,z2,z3,z4,z5,z6]),(0,[z1,z2,z680,z3,z4,z5,z6]),(0,[z1,z2,z3,z681,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z682,z6]),(0,[z329,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z365]),(0,[z1,z172,z2,z156,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z194])],[(0,[z173,z56,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z46,z4,z5,z6]),(0,[z1,z2,z3,z4,z683,z5,z6]),(0,[z196,z1,z25,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z684]),(0,[z2,z3,z4,z5,z6,z388,z72]),(0,[z1,z685,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z11,z4,z5,z6,z29]),(0,[z686,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z687,z5,z6]),(0,[z1,z2,z3,z612,z5,z6,z95]),(0,[z1,z27,z18,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z688,z5,z6]),(0,[z1,z689,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z508,z5,z6,z72])],[(0,[z1,z2,z3,z690,z4,z5,z6]),(0,[z266,z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z691,z5,z6]),(0,[z1,z172,z36,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z692,z5,z6])],[(0,[z162,z2,z3,z11,z4,z5,z6]),(0,[z225,z1,z2,z316,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z693,z6]),(0,[z1,z2,z83,z4,z5,z6,z95]),(0,[z1,z2,z3,z694,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z73]),(1,[z1,z2,z3,z383,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z695]),(0,[z1,z2,z3,z696,z4,z5,z6])],[(0,[z1,z2,z256,z3,z4,z5,z6]),(0,[z1,z2,z3,z260,z4,z30,z6]),(0,[z1,z697,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z698])],[(0,[z1,z2,z3,z699,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z463]),(0,[z700,z1,z2,z3,z4,z5,z6]),(0,[z1,z701,z2,z3,z4,z5,z6]),(0,[z702,z1,z2,z3,z4,z5,z6]),(0,[z703,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z26,z5,z365])],[(0,[z704,z1,z2,z3,z4,z5,z6]),(0,[z56,z2,z108,z3,z4,z5,z6]),(0,[z173,z92,z2,z3,z4,z5,z6]),(0,[z1,z2,z42,z3,z23,z4,z5]),(0,[z2,z3,z11,z4,z24,z5,z6]),(0,[z1,z2,z705,z3,z4,z5,z6]),(0,[z1,z2,z3,z91,z4,z5,z6]),(0,[z1,z3,z197,z4,z5,z147,z6]),(0,[z1,z9,z2,z188,z4,z5,z6])],[(0,[z311,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z357]),(0,[z706,z1,z2,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z3,z4,z707,z5,z6]),(0,[z1,z35,z2,z108,z4,z5]),(0,[z8,z9,z2,z4,z5,z29]),(0,[z1,z2,z708,z3,z4,z6])],[(0,[z173,z77,z23,z4,z5,z6]),(0,[z709,z1,z2,z3,z4,z5]),(0,[z1,z9,z2,z634,z4,z5]),(0,[z710,z1,z3,z4,z5,z6])],[(0,[z55,z2,z3,z4,z646,z6]),(0,[z542,z2,z23,z4,z5,z6]),(0,[z582,z2,z108,z4,z5,z6]),(0,[z262,z2,z376,z4,z5,z6]),(0,[z1,z35,z2,z3,z4,z5])],[(0,[z2,z108,z711,z4,z5,z6]),(0,[z1,z2,z712,z4,z5,z6]),(0,[z32,z1,z256,z33,z5,z6])],[(0,[z8,z2,z713,z3,z4,z6]),(0,[z8,z2,z573,z3,z4,z5]),(0,[z8,z375,z2,z4,z5,z6]),(0,[z714,z2,z3,z94,z5,z6]),(0,[z112,z1,z2,z3,z4,z19])],[(0,[z85,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z586]),(0,[z203,z1,z4,z425,z5,z6])],[(0,[z715,z2,z3,z4,z5,z6]),(0,[z1,z2,z716,z4,z5,z6]),(0,[z2,z286,z3,z11,z4,z6]),(0,[z225,z2,z3,z4,z717,z6]),(0,[z1,z718,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z719,z6]),(0,[z266,z1,z3,z67,z6,z68]),(0,[z1,z2,z3,z4,z6,z720]),(0,[z490,z1,z60,z4,z5,z6])],[(0,[z64,z2,z339,z3,z5,z6]),(0,[z721,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z147,z722])],[(0,[z93,z1,z201,z3,z4,z5]),(0,[z1,z2,z723,z3,z4,z6]),(0,[z217,z2,z4,z425,z5,z6])],[(0,[z180,z92,z90,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z724]),(0,[z1,z2,z3,z725,z4,z6])],[(0,[z180,z726,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z727,z6]),(0,[z1,z2,z3,z4,z5,z728]),(0,[z1,z18,z3,z4,z5,z147])],[(0,[z8,z413,z3,z4,z5,z6]),(0,[z1,z2,z579,z573,z3,z5])],[(0,[z2,z3,z4,z5,z40,z505]),(0,[z1,z2,z3,z729,z5,z6])],[(0,[z483,z1,z90,z4,z5,z6]),(0,[z1,z2,z3,z4,z730,z6]),(0,[z2,z193,z3,z11,z4,z5]),(0,[z32,z1,z3,z313,z5,z6]),(0,[z1,z119,z9,z2,z4,z72]),(0,[z112,z344,z3,z4,z5,z6])],[(0,[z8,z77,z3,z4,z5,z6]),(0,[z8,z2,z3,z115,z5,z194]),(0,[z1,z2,z3,z731,z4,z6]),(0,[z1,z248,z193,z3,z4,z5]),(0,[z2,z28,z215,z4,z26,z6])],[(0,[z174,z2,z3,z11,z4,z5]),(0,[z2,z215,z3,z4,z5,z6]),(0,[z217,z2,z3,z4,z5,z6]),(0,[z32,z1,z2,z3,z164,z6]),(0,[z732,z1,z3,z4,z5,z6])]],
   [[(0,[z2,z444,z78,z3,z5,z6]),(0,[z1,z2,z3,z4,z733,z5]),(0,[z2,z42,z323,z3,z4,z5]),(0,[z2,z3,z734,z4,z5,z6]),(0,[z32,z3,z281,z33,z5,z6]),(0,[z32,z292,z2,z3,z5,z6]),(0,[z735,z2,z3,z4,z5,z6])],[(0,[z223,z1,z2,z4,z5,z6]),(0,[z1,z736,z3,z4,z5,z6]),(0,[z737,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z738]),(0,[z280,z340,z2,z3,z5,z6]),(0,[z1,z739,z3,z4,z5,z6])],[(0,[z39,z223,z80,z4,z5,z6]),(0,[z1,z2,z740,z4,z5,z6]),(0,[z1,z741,z3,z4,z5,z6]),(0,[z3,z11,z4,z5,z6,z586]),(0,[z1,z2,z3,z742,z5,z6]),(0,[z1,z119,z2,z4,z6,z695]),(0,[z2,z3,z743,z4,z5,z6]),(0,[z744,z2,z3,z4,z5,z6])],[(0,[z1,z9,z2,z4,z5,z519]),(0,[z490,z1,z4,z283,z5,z6])],[(0,[z8,z2,z608,z3,z5,z6]),(0,[z1,z119,z174,z2,z4,z5]),(0,[z8,z443,z2,z3,z5,z6]),(0,[z231,z2,z3,z11,z4,z5]),(0,[z745,z2,z117,z3,z4,z5]),(0,[z93,z1,z3,z4,z5,z684]),(0,[z112,z1,z3,z4,z19,z5])],[(0,[z207,z291,z1,z2,z3,z4]),(0,[z2,z3,z4,z746,z5,z6]),(0,[z32,z210,z2,z3,z5,z6]),(0,[z1,z2,z747,z4,z5,z6]),(0,[z1,z2,z4,z508,z5,z6]),(0,[z748,z2,z3,z4,z5,z6]),(0,[z749,z2,z3,z4,z5,z6])],[(0,[z2,z22,z3,z4,z139,z6]),(0,[z2,z3,z46,z11,z6,z37]),(0,[z750,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z751,z5,z6]),(0,[z752,z1,z3,z4,z5,z6])],[(0,[z291,z223,z1,z2,z4,z5]),(0,[z1,z2,z4,z753,z5,z6]),(0,[z1,z231,z2,z4,z283,z5])],[(0,[z207,z56,z2,z3,z4,z6]),(0,[z754,z2,z3,z4,z5,z6])],[(0,[z2,z755,z3,z4,z5,z6]),(0,[z756,z2,z3,z4,z5,z6])],[(0,[z207,z2,z3,z11,z4,z6]),(0,[z8,z2,z757,z3,z4,z6]),(0,[z2,z11,z4,z382,z5,z6]),(0,[z2,z3,z4,z264,z5,z84]),(0,[z1,z2,z3,z161,z5,z6]),(0,[z758,z2,z3,z4,z5,z6]),(0,[z759,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z760,z6])],[(0,[z8,z2,z3,z87,z4,z5]),(0,[z13,z2,z3,z4,z5,z6]),(0,[z1,z90,z286,z91,z4,z6])],[(0,[z1,z2,z761,z30,z5,z6])],[(0,[z1,z2,z762,z3,z4,z5]),(0,[z2,z316,z4,z139,z5,z6])],[(0,[z763,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z764,z5,z6])]],
   [[(0,[z291,z56,z2,z3,z4,z5]),(0,[z3,z4,z432,z430,z5,z6]),(0,[z1,z3,z4,z765,z5,z6])],[(0,[z39,z79,z3,z4,z5,z6]),(0,[z32,z8,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z766]),(0,[z1,z2,z3,z164,z4,z6]),(0,[z1,z2,z612,z341,z5,z6]),(0,[z1,z2,z3,z383,z5,z6]),(0,[z767,z2,z3,z132,z5,z6])],[(0,[z8,z2,z3,z619,z5,z6]),(0,[z2,z171,z3,z4,z5,z450]),(0,[z1,z2,z3,z4,z19,z629]),(0,[z1,z248,z138,z3,z5,z6])],[(0,[z300,z2,z23,z4,z5,z6]),(0,[z2,z3,z11,z4,z5,z768]),(0,[z2,z3,z11,z4,z178,z6]),(0,[z1,z2,z4,z769,z5,z6]),(0,[z280,z302,z2,z3,z4,z6]),(0,[z2,z3,z4,z98,z5,z357]),(0,[z1,z54,z2,z4,z48,z6])],[(0,[z180,z117,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z770,z5]),(0,[z2,z3,z4,z5,z6,z771])],[(0,[z291,z39,z2,z3,z4,z5]),(0,[z8,z3,z4,z432,z5,z6]),(0,[z2,z3,z115,z11,z5,z194]),(0,[z1,z2,z3,z4,z772,z6]),(0,[z1,z2,z773,z4,z5,z6]),(1,[z1,z3,z4,z5,z722]),(0,[z1,z2,z3,z115,z5,z405])],[(0,[z292,z2,z3,z4,z5,z6]),(0,[z173,z2,z42,z23,z4,z5]),(0,[z2,z3,z4,z774,z5,z6]),(0,[z1,z2,z579,z286,z3,z6]),(0,[z1,z3,z313,z197,z4,z5]),(0,[z1,z2,z3,z775,z5,z6]),(0,[z1,z231,z3,z4,z5,z134]),(0,[z1,z2,z3,z4,z19,z72])],[(0,[z55,z2,z3,z4,z123,z6]),(0,[z1,z776,z2,z4,z5,z6]),(0,[z1,z348,z2,z3,z46,z6]),(0,[z1,z2,z777,z4,z5,z6]),(0,[z1,z2,z138,z188,z5,z6]),(0,[z778,z2,z3,z4,z5,z6]),(0,[z1,z779,z2,z4,z5,z6])],[(0,[z1,z524,z2,z22,z3,z6]),(0,[z2,z3,z11,z191,z5,z6]),(0,[z280,z90,z2,z4,z5,z6]),(0,[z112,z1,z375,z4,z5,z6])],[(0,[z1,z524,z2,z26,z5,z6]),(0,[z1,z2,z138,z572,z5,z6])],[(0,[z56,z3,z166,z4,z5,z6]),(0,[z92,z2,z711,z4,z5,z6])],[],[(0,[z8,z2,z3,z5,z6,z418]),(0,[z1,z162,z2,z118,z4,z6])],[(0,[z1,z79,z2,z122,z4,z5]),(0,[z2,z3,z4,z780,z5,z6]),(0,[z1,z162,z472,z3,z4,z6]),(0,[z32,z1,z2,z3,z313,z5])],[(0,[z8,z223,z2,z4,z5,z6]),(0,[z32,z8,z209,z3,z5,z6]),(0,[z8,z2,z227,z3,z5,z6]),(0,[z2,z3,z4,z61,z5,z6]),(0,[z55,z2,z215,z3,z4,z6]),(0,[z344,z375,z2,z4,z5,z6])],[(0,[z1,z781,z3,z4,z5,z6]),(0,[z1,z18,z510,z3,z4,z5]),(0,[z1,z119,z2,z619,z4,z6])]],
   [[(0,[z524,z2,z3,z5,z40,z6]),(0,[z8,z782,z3,z4,z5,z6]),(0,[z534,z8,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z6,z783])],[(0,[z2,z78,z3,z4,z5,z6]),(0,[z8,z2,z251,z3,z4,z6]),(0,[z2,z397,z3,z11,z4,z6]),(0,[z1,z2,z3,z313,z164,z4]),(0,[z1,z2,z124,z3,z164,z4]),(0,[z2,z3,z4,z5,z6,z784]),(0,[z1,z2,z4,z98,z283,z5])],[(1,[z173,z77,z4,z5,z6]),(0,[z785,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z46,z221,z6])],[(0,[z2,z786,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z787]),(0,[z1,z2,z83,z4,z247,z6])],[(0,[z1,z2,z788,z4,z5,z6]),(0,[z8,z426,z2,z3,z5,z6])],[(0,[z39,z122,z80,z3,z4,z5]),(0,[z1,z2,z3,z789,z4,z5]),(0,[z1,z2,z22,z3,z4,z6]),(0,[z1,z86,z353,z3,z5,z6]),(0,[z51,z2,z185,z4,z5,z40]),(0,[z32,z1,z386,z33,z5,z6]),(0,[z1,z2,z256,z124,z4,z5]),(0,[z1,z3,z4,z6,z790,z68]),(0,[z1,z2,z4,z247,z341,z6])],[(0,[z1,z109,z2,z108,z4,z6]),(0,[z31,z610,z2,z3,z4,z5]),(0,[z1,z2,z791,z3,z4,z6]),(0,[z2,z792,z3,z4,z5,z6]),(0,[z1,z25,z2,z30,z5,z6]),(0,[z329,z248,z3,z4,z5,z6]),(0,[z217,z54,z2,z4,z5,z6]),(0,[z344,z3,z4,z5,z6,z73])],[(0,[z2,z3,z4,z139,z6,z489]),(0,[z1,z2,z3,z793,z5,z6]),(0,[z1,z2,z94,z341,z5,z6]),(0,[z1,z2,z3,z761,z5,z6]),(0,[z2,z3,z4,z5,z794,z365]),(0,[z1,z2,z3,z46,z6,z37])],[(0,[z370,z2,z3,z4,z40,z6]),(0,[z1,z119,z524,z2,z5,z6]),(0,[z1,z90,z201,z4,z5,z6]),(0,[z2,z579,z795,z3,z5,z6]),(0,[z1,z2,z3,z161,z141,z5]),(0,[z1,z35,z25,z2,z4,z5]),(0,[z1,z109,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z796]),(0,[z112,z1,z3,z4,z5,z6]),(0,[z1,z2,z171,z3,z161,z5])],[(0,[z1,z524,z2,z88,z5,z6])],[(0,[z219,z39,z80,z3,z5,z6]),(0,[z8,z25,z2,z151,z5,z6]),(0,[z2,z118,z11,z4,z5,z6]),(0,[z119,z2,z11,z4,z6,z120]),(0,[z1,z2,z797,z4,z5,z6]),(0,[z93,z1,z3,z4,z5,z95]),(0,[z1,z18,z3,z4,z5,z722]),(0,[z1,z25,z248,z2,z5,z6])],[(0,[z798,z2,z3,z4,z5,z6]),(0,[z799,z2,z3,z4,z5,z6]),(0,[z2,z3,z67,z800,z5,z6]),(0,[z1,z2,z3,z4,z5,z801]),(0,[z1,z2,z3,z383,z19,z6])],[(0,[z8,z2,z3,z4,z5,z365]),(0,[z1,z2,z802,z4,z5,z6]),(0,[z1,z803,z2,z4,z5,z6])],[(0,[z39,z509,z3,z4,z5,z6]),(0,[z2,z3,z804,z4,z5,z6])],[(0,[z1,z2,z3,z4,z805,z6]),(0,[z2,z3,z4,z806,z5,z6]),(0,[z1,z9,z2,z627,z4,z5])]],
   [[(0,[z1,z2,z807,z4,z5,z6]),(0,[z2,z124,z3,z4,z281,z5]),(0,[z1,z2,z808,z4,z5,z6])],[(0,[z180,z1,z79,z4,z5,z6]),(0,[z1,z2,z3,z4,z809,z6])],[(0,[z79,z2,z117,z4,z5,z6]),(0,[z173,z77,z3,z4,z5,z6]),(0,[z1,z2,z3,z810,z5,z6]),(0,[z1,z2,z3,z4,z811,z6]),(0,[z456,z2,z3,z11,z5,z6]),(0,[z1,z2,z83,z4,z5,z6])],[(0,[z8,z2,z3,z5,z6,z474]),(0,[z1,z3,z4,z5,z147,z462]),(0,[z1,z2,z3,z115,z48,z194])],[(0,[z2,z3,z4,z5,z6,z357])],[(1,[z39,z79,z4,z5,z6]),(0,[z1,z2,z118,z161,z5,z6]),(0,[z1,z2,z188,z5,z6,z418]),(0,[z1,z2,z3,z4,z812,z6])],[(0,[z1,z2,z4,z341,z5,z6]),(1,[z32,z1,z256,z5,z6]),(0,[z1,z2,z3,z4,z19,z405]),(0,[z813,z2,z3,z4,z5,z6]),(0,[z1,z814,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z815])],[(0,[z31,z2,z3,z4,z5,z544]),(0,[z1,z2,z816,z4,z5,z6])],[(0,[z39,z444,z80,z3,z5,z6]),(0,[z1,z90,z509,z4,z5,z6]),(0,[z2,z11,z4,z817,z5,z6]),(0,[z104,z90,z91,z4,z5,z6]),(0,[z196,z1,z109,z2,z4,z6]),(0,[z1,z2,z4,z508,z5,z365]),(0,[z1,z179,z2,z3,z4,z6])],[(0,[z375,z2,z11,z4,z5,z6]),(0,[z818,z2,z3,z4,z5,z6]),(1,[z266,z1,z3,z4,z141]),(0,[z1,z60,z2,z46,z4,z6]),(0,[z1,z60,z2,z4,z98,z5])],[(0,[z223,z1,z2,z212,z4,z6]),(0,[z8,z2,z42,z3,z4,z5]),(0,[z1,z2,z819,z4,z5,z6]),(0,[z1,z2,z3,z4,z820,z6]),(0,[z1,z2,z138,z761,z5,z6])],[(0,[z3,z11,z4,z5,z6,z134]),(0,[z2,z117,z4,z26,z5,z6]),(0,[z821,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z822,z5,z6]),(1,[z490,z1,z3,z46,z6]),(0,[z1,z172,z2,z3,z4,z559])],[(0,[z823,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z235,z4,z5]),(0,[z1,z2,z3,z4,z5,z824]),(0,[z1,z2,z3,z825,z6,z37])],[(0,[z1,z2,z608,z42,z3,z5]),(0,[z64,z2,z3,z780,z5,z6]),(0,[z2,z3,z4,z826,z5,z6]),(0,[z827,z2,z3,z4,z5,z6]),(0,[z1,z54,z4,z5,z6,z586])],[(0,[z8,z3,z4,z5,z6,z73]),(0,[z203,z1,z3,z4,z5,z6]),(0,[z828,z2,z3,z4,z5,z6]),(0,[z829,z2,z3,z383,z5,z6])]],
   [[(0,[z1,z370,z413,z3,z4,z6])],[(0,[z32,z8,z90,z3,z5,z6]),(0,[z8,z393,z2,z3,z5,z6]),(0,[z830,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z831,z5,z6]),(0,[z1,z2,z832,z3,z4,z5]),(0,[z1,z4,z508,z5,z6,z73])],[(0,[z1,z2,z833,z4,z5,z6]),(0,[z77,z108,z3,z4,z5,z6]),(0,[z2,z314,z23,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z834]),(0,[z1,z835,z91,z4,z5,z6]),(0,[z1,z2,z397,z3,z4,z6]),(0,[z836,z1,z3,z4,z5,z6]),(0,[z2,z3,z4,z837,z5,z6])],[(0,[z1,z2,z3,z4,z838,z6]),(0,[z1,z839,z2,z3,z4,z6]),(0,[z2,z3,z4,z141,z5,z450])],[(0,[z207,z223,z1,z2,z4,z6]),(0,[z840,z2,z3,z4,z5,z6]),(0,[z1,z841,z2,z4,z5,z6]),(0,[z1,z2,z4,z842,z5,z6]),(0,[z112,z1,z3,z4,z19,z6])],[(0,[z1,z843,z3,z4,z5,z6]),(0,[z340,z2,z3,z11,z5,z6]),(0,[z844,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z247,z6]),(0,[z1,z25,z2,z260,z30,z6]),(0,[z845,z1,z2,z3,z4,z6]),(0,[z311,z2,z3,z46,z6,z37])],[(0,[z8,z2,z314,z3,z5,z6]),(0,[z1,z90,z573,z91,z4,z5]),(0,[z1,z2,z188,z260,z4,z6]),(0,[z217,z2,z3,z115,z5,z194])],[(0,[z1,z370,z524,z2,z3,z6]),(0,[z846,z2,z3,z4,z5,z6]),(0,[z847,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z46,z6,z474])],[(0,[z8,z2,z339,z3,z5,z6]),(0,[z848,z2,z3,z4,z5,z6])],[(0,[z330,z3,z238,z4,z5,z6]),(0,[z93,z1,z705,z3,z4,z5])],[(0,[z31,z275,z2,z3,z4,z5]),(0,[z1,z90,z91,z4,z5,z6])],[(0,[z219,z2,z3,z11,z5,z6]),(0,[z2,z3,z4,z849,z5,z6]),(0,[z1,z2,z3,z4,z850,z5]),(0,[z851,z2,z3,z4,z5,z6])],[(0,[z1,z2,z852,z4,z5,z6]),(0,[z8,z2,z122,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z853]),(0,[z2,z3,z11,z94,z5,z6]),(0,[z203,z1,z54,z4,z5,z6])],[(0,[z1,z2,z250,z4,z5,z6]),(0,[z8,z129,z2,z3,z4,z5]),(0,[z8,z2,z3,z132,z5,z6]),(0,[z2,z117,z4,z88,z5,z6]),(0,[z266,z1,z2,z3,z4,z141]),(0,[z1,z2,z4,z425,z5,z6]),(0,[z1,z3,z4,z5,z6,z854]),(0,[z2,z3,z4,z48,z6,z202])],[(0,[z31,z71,z2,z3,z4,z5]),(0,[z1,z2,z397,z3,z87,z4]),(0,[z344,z2,z28,z3,z4,z6]),(0,[z1,z375,z2,z383,z5,z6])],[(0,[z1,z2,z3,z4,z6,z855]),(0,[z1,z248,z3,z260,z4,z6]),(0,[z1,z119,z2,z4,z479,z6]),(0,[z1,z2,z3,z856,z5,z6])]],
   [[(0,[z1,z2,z857,z4,z5,z6]),(0,[z32,z292,z3,z33,z5,z6]),(0,[z1,z2,z28,z439,z4,z6]),(0,[z1,z814,z2,z3,z4,z19])],[(0,[z207,z39,z2,z3,z4,z6]),(0,[z8,z9,z25,z2,z5,z6]),(0,[z1,z2,z3,z4,z858,z6]),(0,[z2,z138,z339,z188,z5,z6]),(0,[z344,z2,z156,z3,z4,z5])],[(0,[z92,z2,z21,z4,z5,z6]),(0,[z1,z2,z859,z3,z4,z5]),(0,[z1,z25,z248,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z860])],[(0,[z1,z370,z2,z608,z3,z6]),(0,[z1,z2,z3,z4,z5,z861])],[(0,[z8,z2,z3,z4,z98,z5]),(0,[z1,z162,z2,z250,z4,z6]),(0,[z51,z2,z3,z4,z5,z40]),(0,[z2,z251,z3,z4,z6,z52]),(0,[z112,z1,z9,z3,z4,z5])],[(0,[z862,z1,z2,z3,z4,z6]),(0,[z1,z302,z340,z2,z3,z6]),(0,[z2,z863,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z864]),(0,[z865,z2,z3,z4,z5,z6])],[(0,[z1,z866,z2,z3,z4,z6]),(0,[z2,z3,z383,z11,z5,z6]),(0,[z292,z2,z190,z3,z4,z6]),(0,[z292,z2,z3,z313,z4,z5]),(0,[z292,z2,z124,z3,z4,z5]),(0,[z203,z1,z179,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z867]),(0,[z1,z2,z286,z3,z4,z6]),(0,[z266,z1,z3,z161,z5,z6]),(0,[z1,z25,z2,z87,z4,z5])],[(0,[z1,z2,z3,z4,z868,z6]),(0,[z129,z2,z408,z3,z4,z5]),(1,[z32,z1,z3,z164,z6])],[(0,[z1,z869,z2,z3,z5,z6]),(0,[z2,z3,z11,z241,z5,z6]),(0,[z1,z2,z870,z4,z5,z6]),(0,[z2,z3,z871,z4,z5,z6])],[(0,[z1,z2,z872,z3,z4,z5]),(0,[z93,z1,z2,z83,z4,z5]),(0,[z2,z873,z3,z4,z5,z6])],[(0,[z92,z2,z108,z4,z5,z6])],[(0,[z530,z524,z2,z3,z5,z6]),(0,[z8,z2,z4,z382,z5,z6]),(0,[z2,z3,z4,z5,z40,z463]),(0,[z2,z579,z408,z3,z5,z6]),(0,[z32,z1,z256,z4,z5,z6]),(0,[z1,z874,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z825,z6])],[(0,[z1,z875,z2,z3,z5,z6]),(0,[z8,z2,z386,z4,z5,z6]),(0,[z8,z276,z2,z3,z5,z6]),(0,[z876,z2,z3,z4,z5,z6]),(0,[z745,z1,z2,z3,z4,z5]),(0,[z1,z2,z190,z386,z4,z6]),(0,[z1,z2,z124,z386,z4,z5]),(0,[z618,z1,z119,z2,z4,z6])],[(0,[z1,z2,z3,z877,z5,z6]),(0,[z1,z109,z25,z2,z4,z6]),(0,[z2,z3,z4,z878,z5,z6])],[(0,[z2,z122,z3,z11,z4,z5]),(0,[z93,z3,z11,z4,z5,z95]),(0,[z2,z103,z11,z4,z5,z6]),(0,[z2,z3,z4,z5,z40,z12]),(0,[z1,z18,z491,z3,z4,z5])]],
   [[(0,[z8,z2,z879,z4,z5,z6]),(0,[z2,z3,z260,z11,z4,z6]),(0,[z1,z2,z313,z386,z4,z5]),(0,[z1,z162,z623,z3,z4,z6]),(0,[z1,z2,z251,z3,z94,z6]),(0,[z2,z3,z4,z5,z6,z880])],[(0,[z207,z2,z3,z23,z4,z6]),(0,[z1,z2,z881,z3,z4,z5]),(0,[z32,z8,z3,z33,z5,z6])],[(0,[z8,z2,z193,z3,z4,z5]),(0,[z882,z2,z3,z4,z5,z6]),(0,[z883,z2,z3,z4,z5,z6])],[(0,[z92,z79,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z884]),(0,[z1,z2,z885,z3,z4,z5]),(0,[z1,z886,z2,z4,z5,z6]),(0,[z1,z162,z2,z3,z161,z6]),(0,[z155,z18,z2,z3,z4,z5])],[(0,[z1,z3,z4,z5,z6,z887]),(0,[z119,z2,z117,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z295]),(0,[z203,z1,z3,z115,z4,z5]),(0,[z1,z3,z4,z48,z6,z586])],[(0,[z225,z2,z316,z4,z139,z6]),(0,[z1,z119,z2,z4,z6,z888]),(0,[z2,z3,z889,z4,z5,z6])],[],[(0,[z8,z563,z2,z3,z5,z6])],[(0,[z291,z2,z3,z23,z4,z5]),(0,[z31,z9,z2,z23,z4,z5]),(0,[z1,z2,z185,z4,z5,z6]),(0,[z587,z2,z151,z4,z5,z6]),(0,[z1,z2,z890,z3,z4,z5])],[(0,[z1,z413,z22,z3,z4,z6]),(0,[z1,z2,z891,z3,z4,z6]),(0,[z55,z2,z3,z4,z499,z6]),(0,[z1,z2,z892,z4,z5,z6]),(0,[z1,z2,z3,z46,z98,z37])],[(0,[z93,z1,z596,z3,z4,z5]),(0,[z1,z893,z2,z3,z4,z5]),(0,[z894,z2,z3,z4,z5,z6])],[(0,[z1,z2,z190,z124,z3,z4]),(0,[z1,z119,z2,z4,z178,z6])],[(0,[z51,z2,z323,z3,z4,z5]),(0,[z1,z2,z3,z115,z5,z448]),(0,[z490,z3,z4,z5,z6,z357]),(0,[z1,z2,z3,z115,z48,z6])],[(0,[z92,z1,z77,z4,z5,z6]),(0,[z895,z2,z3,z4,z5,z6]),(0,[z896,z2,z3,z4,z5,z6])],[(0,[z8,z2,z256,z4,z5,z6])],[(0,[z1,z2,z22,z316,z4,z6]),(0,[z8,z2,z3,z5,z6,z594])]],
   [[(0,[z8,z2,z3,z260,z4,z6]),(0,[z1,z172,z2,z3,z383,z6])],[(0,[z282,z2,z3,z4,z5,z6]),(0,[z32,z266,z8,z3,z5,z6]),(0,[z2,z3,z11,z5,z6,z435]),(0,[z1,z2,z3,z4,z897,z6]),(0,[z1,z3,z4,z5,z6,z898])],[(0,[z311,z2,z3,z4,z5,z6]),(0,[z2,z899,z3,z4,z5,z6]),(0,[z1,z835,z3,z4,z5,z6]),(0,[z1,z3,z612,z5,z147,z6])],[(0,[z2,z444,z3,z11,z5,z6]),(0,[z2,z28,z11,z4,z26,z6]),(0,[z203,z3,z11,z4,z5,z6]),(0,[z900,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z449,z4,z5])],[(0,[z1,z2,z3,z4,z901,z6]),(0,[z1,z2,z3,z902,z5,z6]),(0,[z1,z90,z236,z4,z5,z6]),(0,[z1,z903,z2,z3,z4,z6]),(0,[z904,z2,z3,z4,z5,z6])],[(0,[z8,z2,z103,z4,z5,z6]),(0,[z2,z3,z164,z11,z4,z6]),(0,[z2,z3,z67,z5,z6,z450]),(0,[z2,z4,z341,z5,z6,z52])],[(0,[z8,z2,z138,z3,z5,z6]),(0,[z8,z2,z786,z3,z5,z6]),(0,[z1,z119,z2,z316,z4,z6]),(1,[z32,z1,z3,z313,z5]),(0,[z905,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z906,z5,z6]),(0,[z1,z25,z248,z30,z5,z6])],[(0,[z32,z1,z3,z652,z5,z6]),(0,[z1,z2,z3,z907,z5,z6]),(0,[z266,z1,z3,z161,z6,z68]),(0,[z1,z2,z4,z88,z5,z365]),(0,[z344,z2,z3,z132,z5,z6]),(0,[z1,z3,z383,z5,z6,z73])],[(0,[z55,z2,z3,z4,z517,z6]),(0,[z86,z3,z11,z197,z5,z6]),(0,[z1,z90,z579,z91,z5,z6])],[(0,[z1,z2,z3,z4,z908,z5]),(0,[z8,z196,z25,z2,z5,z6]),(0,[z1,z909,z3,z4,z5,z6]),(0,[z744,z2,z3,z4,z5,z365])],[(0,[z1,z77,z4,z26,z5,z6]),(0,[z1,z910,z3,z4,z5,z6]),(0,[z1,z911,z2,z4,z5,z6])],[(0,[z183,z3,z4,z306,z5,z6]),(0,[z2,z3,z11,z67,z5,z6]),(0,[z2,z3,z912,z4,z5,z6]),(0,[z1,z340,z2,z573,z3,z5]),(0,[z1,z2,z3,z913,z5,z6]),(0,[z266,z282,z2,z3,z4,z6]),(0,[z1,z54,z2,z4,z5,z6])],[(0,[z77,z3,z11,z4,z5,z6]),(0,[z8,z2,z3,z625,z5,z6]),(0,[z55,z2,z3,z4,z539,z6]),(0,[z1,z2,z914,z3,z5,z6]),(0,[z31,z2,z323,z3,z4,z5]),(0,[z915,z2,z3,z4,z5,z6]),(0,[z214,z1,z119,z2,z4,z6]),(0,[z1,z3,z4,z5,z6,z916]),(0,[z203,z1,z3,z115,z5,z6]),(0,[z1,z2,z407,z3,z4,z72])],[(0,[z2,z190,z3,z11,z4,z6]),(0,[z196,z280,z2,z4,z5,z6])],[(0,[z8,z2,z3,z632,z5,z6]),(0,[z1,z2,z118,z4,z5,z6]),(0,[z266,z1,z3,z161,z4,z6]),(0,[z2,z917,z3,z4,z5,z6])],[(0,[z90,z117,z91,z4,z5,z6]),(0,[z918,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z919,z4,z5,z6]),(0,[z112,z1,z27,z3,z4,z5])],[(0,[z2,z3,z132,z920,z5,z6])],[(0,[z2,z3,z4,z5,z717,z6]),(0,[z1,z2,z190,z3,z313,z4])],[(0,[z1,z174,z413,z3,z4,z5]),(0,[z8,z2,z3,z351,z5,z6])],[(0,[z921,z1,z2,z3,z5,z6]),(0,[z1,z2,z922,z3,z4,z6])],[(0,[z1,z2,z3,z923,z5,z6]),(0,[z8,z2,z3,z4,z178,z6]),(0,[z2,z573,z408,z3,z4,z5]),(0,[z1,z2,z3,z115,z659,z5])],[(0,[z104,z2,z3,z4,z5,z6]),(0,[z2,z726,z3,z4,z5,z6]),(0,[z79,z2,z23,z4,z5,z6]),(0,[z55,z2,z316,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z924]),(0,[z93,z155,z2,z3,z4,z5]),(0,[z203,z1,z3,z115,z5,z194])],[(0,[z1,z9,z125,z2,z4,z5]),(0,[z925,z2,z3,z4,z5,z6])],[(0,[z2,z3,z926,z4,z5,z6]),(0,[z1,z2,z3,z927,z5,z6]),(0,[z2,z928,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z6,z929]),(0,[z31,z2,z185,z4,z5,z6]),(0,[z93,z328,z2,z3,z4,z5])],[(0,[z55,z174,z2,z3,z4,z5]),(0,[z1,z174,z524,z2,z3,z5]),(0,[z290,z2,z3,z4,z264,z5]),(0,[z2,z3,z4,z930,z5,z6])],[(0,[z1,z77,z4,z88,z5,z6]),(0,[z1,z2,z3,z4,z931,z6]),(0,[z32,z1,z3,z551,z5,z6]),(0,[z1,z193,z3,z4,z432,z5]),(0,[z932,z2,z3,z4,z5,z6])],[(0,[z219,z56,z2,z3,z5,z6]),(0,[z1,z933,z2,z4,z5,z6]),(0,[z31,z2,z3,z4,z5,z934]),(0,[z1,z2,z3,z935,z4,z5]),(0,[z1,z2,z3,z4,z5,z936]),(0,[z1,z248,z188,z4,z5,z6]),(0,[z60,z2,z4,z5,z6,z357])],[(0,[z2,z3,z937,z4,z5,z6]),(0,[z1,z2,z3,z4,z938,z6]),(0,[z1,z187,z2,z3,z115,z5]),(0,[z1,z939,z2,z3,z4,z5]),(0,[z1,z119,z34,z2,z4,z6]),(0,[z1,z9,z2,z4,z5,z29])],[(0,[z180,z524,z2,z3,z5,z6]),(0,[z1,z524,z413,z3,z5,z6]),(0,[z282,z2,z3,z4,z141,z5])],[(0,[z1,z119,z77,z4,z5,z6]),(0,[z8,z940,z3,z4,z5,z6]),(0,[z8,z2,z3,z780,z5,z6]),(0,[z1,z2,z3,z941,z5,z6]),(0,[z266,z3,z4,z6,z450,z68])]],
   [[(0,[z2,z795,z3,z4,z5,z6]),(0,[z1,z2,z3,z942,z5,z6]),(0,[z1,z2,z3,z4,z943,z5]),(0,[z2,z3,z4,z5,z944,z6]),(0,[z945,z2,z3,z4,z5,z6])],[(0,[z219,z39,z2,z3,z5,z6]),(0,[z1,z2,z713,z3,z4,z6]),(0,[z1,z25,z2,z652,z5,z6]),(0,[z2,z3,z132,z5,z6,z388])],[(0,[z1,z2,z3,z4,z5,z946]),(0,[z1,z2,z3,z4,z717,z6])],[(0,[z947,z2,z3,z4,z5,z6])],[(0,[z2,z948,z3,z4,z5,z6]),(0,[z1,z2,z190,z3,z4,z6]),(0,[z1,z2,z3,z313,z4,z5]),(0,[z1,z2,z124,z3,z4,z5])],[(0,[z55,z524,z2,z3,z5,z6]),(0,[z2,z3,z4,z949,z5,z6]),(0,[z31,z154,z2,z3,z4,z5]),(0,[z1,z2,z188,z625,z5,z6]),(0,[z105,z86,z2,z3,z5,z6]),(0,[z93,z1,z251,z3,z4,z95]),(0,[z1,z2,z3,z383,z4,z19])],[(0,[z1,z174,z2,z608,z3,z5]),(0,[z1,z340,z2,z286,z3,z6]),(0,[z112,z1,z28,z3,z4,z6]),(0,[z490,z1,z3,z46,z6,z37]),(0,[z1,z375,z2,z4,z19,z72])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z950,z6]),(0,[z2,z608,z339,z3,z5,z6]),(0,[z1,z951,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z952,z6])],[(0,[z1,z413,z3,z4,z5,z6]),(0,[z1,z119,z2,z4,z508,z6]),(0,[z1,z36,z2,z3,z106,z6])],[(0,[z223,z1,z2,z122,z4,z5]),(0,[z8,z296,z2,z3,z5,z6]),(0,[z1,z2,z3,z953,z5,z6]),(0,[z112,z1,z156,z3,z4,z5]),(0,[z1,z2,z3,z115,z4,z48])],[(0,[z2,z3,z11,z4,z48,z6]),(0,[z1,z90,z482,z4,z5,z6]),(0,[z1,z2,z954,z3,z4,z6])],[(0,[z39,z81,z3,z4,z5,z6]),(0,[z2,z3,z955,z4,z5,z6]),(0,[z282,z2,z118,z4,z5,z6]),(0,[z956,z2,z3,z4,z5,z6]),(0,[z957,z2,z3,z4,z5,z6])],[(0,[z2,z3,z958,z4,z5,z6]),(0,[z2,z3,z4,z5,z959,z6])],[(0,[z1,z3,z4,z5,z6,z790])],[(0,[z2,z22,z3,z11,z4,z6]),(0,[z302,z2,z3,z11,z4,z6]),(0,[z1,z119,z2,z4,z6,z495])],[(0,[z2,z533,z23,z4,z5,z6]),(0,[z2,z3,z87,z11,z4,z5]),(0,[z2,z316,z11,z4,z5,z6]),(1,[z1,z2,z4,z6,z888])]],
   [[(0,[z2,z117,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z960,z6]),(0,[z112,z3,z11,z4,z5,z6]),(0,[z961,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z962,z6]),(0,[z2,z3,z4,z963,z5,z6]),(0,[z1,z36,z2,z3,z4,z98]),(0,[z1,z2,z3,z4,z964,z5])],[(0,[z55,z119,z2,z23,z4,z6]),(0,[z965,z8,z2,z3,z4,z5]),(0,[z1,z2,z573,z286,z3,z4]),(0,[z1,z2,z4,z966,z5,z6]),(0,[z1,z18,z2,z3,z4,z247]),(0,[z1,z2,z967,z4,z5,z6]),(0,[z1,z968,z2,z4,z5,z6])],[(0,[z2,z3,z4,z319,z5,z6]),(0,[z1,z2,z28,z4,z26,z6]),(0,[z1,z119,z2,z3,z4,z365]),(0,[z969,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z970,z5,z6]),(0,[z8,z2,z971,z4,z5,z6]),(0,[z90,z408,z91,z4,z5,z6]),(0,[z2,z972,z3,z4,z5,z6]),(0,[z1,z2,z3,z115,z288,z5])],[(0,[z8,z2,z3,z437,z5,z6]),(0,[z973,z1,z2,z3,z5,z6])],[(0,[z8,z79,z2,z4,z5,z6]),(0,[z92,z2,z265,z4,z5,z6]),(0,[z2,z3,z4,z974,z5,z6])],[(0,[z8,z340,z2,z3,z5,z6]),(0,[z1,z2,z975,z4,z5,z6])],[(0,[z1,z976,z2,z3,z5,z6]),(0,[z2,z11,z4,z283,z5,z6]),(0,[z328,z2,z3,z94,z5,z6]),(0,[z1,z977,z3,z4,z5,z6]),(0,[z105,z2,z138,z188,z5,z6]),(0,[z1,z2,z978,z3,z5,z6]),(0,[z979,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z980]),(0,[z8,z2,z3,z5,z6,z17]),(0,[z2,z3,z161,z11,z5,z6]),(0,[z915,z2,z579,z3,z5,z6])],[(0,[z1,z2,z4,z5,z6,z981]),(0,[z32,z1,z665,z3,z5,z6]),(1,[z2,z3,z780,z5,z6]),(0,[z2,z3,z15,z4,z6,z489]),(0,[z1,z2,z28,z395,z4,z6]),(0,[z982,z2,z3,z4,z5,z6]),(0,[z983,z2,z3,z4,z5,z6]),(0,[z1,z231,z2,z3,z46,z37]),(0,[z1,z984,z3,z4,z5,z6])],[(0,[z32,z1,z3,z985,z5,z6]),(0,[z1,z50,z2,z3,z45,z5])],[(0,[z1,z2,z986,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z987]),(0,[z988,z2,z3,z4,z5,z6]),(0,[z1,z989,z2,z4,z5,z6])],[(0,[z1,z79,z2,z444,z5,z6]),(0,[z1,z2,z4,z990,z5,z6]),(0,[z64,z2,z78,z3,z5,z6]),(0,[z364,z162,z2,z3,z4,z6]),(0,[z328,z2,z3,z612,z5,z6]),(0,[z179,z2,z3,z4,z6,z202]),(0,[z1,z2,z3,z132,z19,z72])],[(0,[z991,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z992]),(0,[z422,z173,z2,z4,z5,z6]),(0,[z1,z370,z77,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z934]),(0,[z1,z3,z4,z247,z147,z6])],[(0,[z1,z77,z22,z3,z4,z6]),(0,[z2,z3,z4,z139,z717,z6]),(0,[z1,z2,z3,z5,z6,z993]),(0,[z1,z2,z3,z994,z4,z6]),(0,[z1,z397,z3,z4,z432,z6])]],
   [[(1,[z726,z3,z4,z5,z6]),(0,[z1,z3,z161,z146,z5,z6]),(0,[z2,z3,z4,z5,z995,z6]),(0,[z490,z1,z2,z3,z46,z6])],[(0,[z1,z996,z2,z3,z4,z6]),(0,[z2,z3,z4,z997,z5,z6])],[(0,[z8,z998,z2,z4,z5,z6]),(0,[z1,z999,z2,z3,z4,z5]),(0,[z1,z3,z4,z432,z5,z6]),(0,[z1,z119,z2,z670,z4,z6]),(0,[z1,z18,z2,z3,z612,z5])],[(0,[z2,z3,z4,z1000,z5,z6]),(0,[z1,z86,z2,z256,z5,z6]),(0,[z1,z2,z4,z48,z425,z6])],[(0,[z39,z80,z3,z4,z5,z6]),(0,[z85,z2,z138,z3,z5,z6]),(0,[z1,z2,z3,z4,z141,z5])],[],[(0,[z8,z248,z3,z4,z5,z6]),(0,[z2,z3,z1001,z161,z5,z6]),(0,[z329,z25,z2,z30,z5,z6]),(0,[z1,z2,z132,z508,z5,z6])],[(0,[z180,z57,z3,z4,z5,z6]),(0,[z173,z370,z2,z23,z4,z6]),(0,[z8,z302,z2,z3,z4,z6]),(0,[z1,z1002,z2,z4,z5,z6]),(0,[z1,z18,z335,z3,z4,z5])],[(0,[z1,z2,z4,z1003,z5,z6])],[(0,[z1,z2,z1004,z3,z4,z6]),(0,[z324,z2,z23,z4,z5,z6]),(1,[z2,z711,z4,z5,z6]),(0,[z1,z1005,z3,z4,z5,z6]),(0,[z1006,z2,z3,z4,z5,z6])],[(0,[z8,z2,z444,z3,z5,z6]),(0,[z1,z1007,z2,z3,z4,z6]),(0,[z1,z1008,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1009]),(0,[z1010,z2,z3,z4,z5,z6]),(0,[z1,z25,z248,z3,z5,z6])],[(0,[z1,z2,z1011,z4,z5,z6]),(0,[z1,z25,z2,z260,z4,z6])],[],[(0,[z155,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z127,z5,z6]),(0,[z8,z60,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z19,z684]),(0,[z1,z2,z1012,z3,z4,z5])],[(0,[z1,z2,z212,z3,z4,z6]),(0,[z8,z2,z3,z94,z5,z6]),(0,[z2,z3,z616,z11,z5,z6]),(0,[z1,z2,z3,z1013,z5,z6])],[(0,[z1,z2,z1014,z3,z5,z6]),(0,[z2,z3,z1015,z4,z5,z6]),(0,[z2,z3,z11,z4,z5,z766]),(0,[z51,z2,z3,z4,z5,z934]),(0,[z1016,z2,z3,z4,z5,z6]),(0,[z112,z1,z3,z132,z5,z6])]],
   [[(0,[z207,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z1017,z5,z6]),(0,[z1,z1018,z2,z3,z4,z6]),(0,[z322,z2,z3,z4,z114,z6]),(0,[z93,z1,z2,z103,z4,z5]),(0,[z51,z2,z133,z3,z4,z5]),(0,[z266,z1,z3,z4,z6,z68]),(0,[z1019,z2,z3,z67,z5,z6]),(0,[z1,z2,z3,z1020,z5,z6])],[(0,[z1,z2,z1021,z3,z4,z6]),(0,[z1022,z2,z11,z4,z5,z6])],[(0,[z1,z3,z197,z5,z6,z17]),(0,[z1,z54,z2,z115,z5,z194]),(0,[z3,z4,z5,z6,z388,z73])],[(0,[z8,z2,z3,z612,z5,z6]),(0,[z1,z2,z579,z3,z5,z6]),(1,[z112,z1,z3,z4,z19])],[(0,[z2,z408,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z19,z72]),(0,[z32,z1,z256,z3,z5,z6]),(0,[z1023,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1024]),(0,[z77,z3,z4,z5,z40,z6]),(0,[z829,z2,z3,z4,z5,z6]),(0,[z32,z1,z3,z668,z5,z6]),(0,[z266,z1,z3,z4,z141,z68]),(0,[z243,z1,z9,z2,z4,z5])],[(0,[z1,z2,z1025,z3,z4,z6]),(0,[z8,z2,z171,z3,z4,z5]),(0,[z1,z3,z4,z5,z6,z1026]),(0,[z2,z386,z11,z4,z5,z6]),(0,[z1,z2,z3,z1027,z5,z6]),(0,[z248,z3,z4,z430,z5,z6]),(0,[z1,z9,z2,z4,z5,z365]),(0,[z1,z2,z3,z1028,z4,z6])],[(0,[z291,z1,z2,z3,z4,z5]),(0,[z219,z223,z1,z2,z5,z6])],[(0,[z1,z2,z256,z164,z4,z6]),(0,[z1,z2,z171,z3,z67,z5])],[(0,[z1,z2,z3,z5,z6,z1029]),(0,[z1,z2,z3,z4,z5,z1030]),(0,[z1,z86,z3,z158,z5,z6])],[(0,[z1,z174,z2,z22,z3,z4]),(0,[z1031,z2,z3,z4,z5,z6]),(0,[z1032,z2,z3,z4,z5,z6])],[(0,[z1033,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1034])],[(0,[z39,z79,z80,z4,z5,z6]),(0,[z292,z2,z256,z4,z5,z6])],[(0,[z8,z231,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1035,z6]),(0,[z1036,z90,z2,z3,z5,z6]),(0,[z1,z129,z90,z2,z4,z5]),(0,[z1,z2,z3,z4,z466,z72])],[(0,[z56,z3,z4,z5,z6,z128]),(0,[z1,z2,z1037,z4,z5,z6]),(0,[z1038,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z185,z11,z4,z5,z6]),(0,[z266,z1,z2,z118,z4,z6]),(0,[z1,z2,z118,z171,z4,z5])],[(0,[z1,z2,z3,z4,z1039,z5])],[(0,[z1,z9,z2,z4,z5,z547]),(0,[z1,z689,z2,z3,z115,z5]),(0,[z1,z2,z4,z19,z508,z72])],[(0,[z173,z2,z711,z4,z5,z6]),(0,[z196,z1,z35,z2,z4,z5]),(0,[z2,z3,z94,z1040,z5,z6]),(0,[z1041,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1042,z5,z6]),(0,[z1,z2,z573,z3,z4,z5]),(0,[z1,z375,z2,z4,z5,z6]),(0,[z1,z2,z4,z508,z178,z6])],[(0,[z86,z2,z1043,z3,z5,z6]),(0,[z2,z11,z4,z508,z5,z6]),(0,[z1,z86,z2,z3,z164,z6]),(0,[z112,z1,z119,z3,z4,z6]),(0,[z2,z3,z4,z751,z178,z6])],[(0,[z8,z2,z3,z24,z5,z6]),(0,[z1044,z1,z2,z3,z4,z6]),(0,[z1045,z2,z3,z4,z5,z6]),(0,[z375,z2,z4,z5,z6,z388])],[(0,[z32,z1,z142,z3,z5,z6]),(0,[z2,z386,z4,z281,z5,z6]),(0,[z1,z3,z164,z197,z4,z6])],[(0,[z1,z2,z42,z3,z4,z5]),(0,[z8,z2,z316,z4,z5,z6]),(0,[z1,z2,z171,z4,z382,z5]),(0,[z1,z2,z1046,z4,z5,z6]),(0,[z1,z2,z3,z106,z6,z135])],[(0,[z2,z3,z612,z11,z5,z6]),(0,[z1,z2,z1047,z4,z5,z6]),(0,[z1048,z2,z3,z4,z5,z6])],[(0,[z1,z1049,z2,z3,z4,z5])],[(0,[z1,z2,z1050,z4,z5,z6]),(0,[z1051,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1052]),(0,[z1053,z2,z3,z4,z5,z6]),(0,[z1,z25,z2,z193,z30,z5])],[(0,[z8,z370,z2,z3,z4,z6]),(0,[z2,z286,z408,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z73])],[(0,[z223,z2,z11,z4,z5,z6]),(0,[z8,z2,z1043,z3,z5,z6]),(0,[z2,z3,z11,z4,z805,z6]),(0,[z1,z2,z1054,z4,z5,z6]),(0,[z1,z2,z3,z115,z964,z5])],[(0,[z1,z77,z3,z4,z5,z6]),(0,[z1,z2,z118,z4,z141,z5]),(0,[z1,z2,z3,z115,z5,z194])],[]],
   [[(0,[z92,z2,z117,z4,z5,z6]),(0,[z1055,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z825,z5,z6])],[(0,[z1,z370,z174,z2,z3,z4]),(0,[z8,z1056,z2,z3,z4,z5]),(0,[z1,z1049,z2,z316,z4,z5]),(0,[z1,z2,z3,z4,z5,z1057]),(0,[z1,z36,z2,z3,z599,z6]),(0,[z1058,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z860,z29]),(0,[z1,z2,z46,z283,z6,z37])],[(0,[z2,z1059,z117,z3,z4,z5]),(0,[z2,z3,z4,z1040,z5,z6])],[(0,[z173,z1,z77,z4,z5,z6]),(0,[z1,z54,z2,z115,z4,z5])],[(0,[z219,z2,z3,z23,z5,z6]),(0,[z1,z340,z90,z2,z5,z6]),(0,[z2,z3,z1060,z4,z5,z6]),(0,[z1,z50,z2,z3,z4,z48])],[(0,[z1,z2,z608,z3,z5,z6]),(0,[z1,z1061,z3,z4,z5,z6])],[(0,[z1,z413,z608,z3,z5,z6]),(0,[z8,z2,z1062,z4,z5,z6]),(0,[z1,z2,z3,z4,z1063,z6]),(0,[z1,z2,z161,z382,z5,z6]),(0,[z1,z119,z2,z3,z383,z6])],[(0,[z1,z3,z46,z6,z134,z37])],[(0,[z1,z2,z3,z4,z1064,z6]),(0,[z1,z18,z2,z83,z4,z5])],[(0,[z1,z2,z1065,z3,z5,z6]),(0,[z1,z2,z3,z4,z6,z1066]),(0,[z32,z1,z3,z164,z33,z6]),(0,[z1,z2,z3,z1067,z4,z5]),(0,[z1,z36,z2,z3,z136,z6])],[(0,[z266,z282,z3,z4,z6,z68]),(0,[z266,z1,z118,z4,z6,z68])],[(0,[z1,z2,z3,z4,z5,z1068]),(0,[z8,z2,z3,z381,z5,z6]),(0,[z1,z2,z757,z3,z4,z6]),(0,[z2,z124,z3,z11,z4,z5])],[(0,[z1,z129,z90,z91,z4,z5]),(0,[z1,z2,z3,z87,z4,z5])],[(0,[z8,z2,z3,z540,z5,z6]),(0,[z8,z2,z3,z67,z5,z6]),(0,[z1,z951,z2,z185,z4,z6]),(0,[z266,z364,z2,z3,z4,z6]),(0,[z714,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1069]),(0,[z1,z2,z3,z1070,z5,z6]),(0,[z1071,z2,z3,z4,z5,z6]),(0,[z1,z3,z260,z4,z432,z6]),(0,[z203,z1,z2,z3,z115,z5])],[(0,[z180,z304,z3,z4,z5,z6]),(0,[z2,z3,z16,z11,z5,z6]),(0,[z2,z1072,z3,z4,z5,z6]),(0,[z1,z2,z4,z26,z97,z6]),(0,[z1,z2,z1073,z3,z5,z6]),(0,[z2,z3,z4,z1074,z5,z6]),(0,[z2,z3,z4,z1075,z5,z6]),(0,[z1,z2,z3,z4,z19,z116])]],
   [[(0,[z173,z2,z242,z4,z5,z6]),(0,[z1,z1076,z2,z3,z5,z6]),(0,[z39,z79,z2,z4,z5,z6]),(0,[z1077,z1,z2,z3,z5,z6]),(0,[z1,z179,z2,z4,z425,z6])],[(0,[z1,z2,z3,z4,z6,z1078]),(0,[z1,z174,z77,z3,z4,z5]),(0,[z92,z213,z2,z4,z5,z6]),(0,[z2,z3,z1079,z4,z5,z6]),(0,[z2,z3,z11,z4,z838,z6]),(0,[z1,z2,z3,z4,z98,z5])],[(0,[z2,z1043,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1080])],[(0,[z55,z2,z22,z3,z4,z6]),(0,[z1,z2,z608,z22,z3,z6]),(0,[z8,z2,z3,z310,z5,z6]),(0,[z2,z3,z11,z4,z247,z6]),(0,[z1,z2,z1081,z3,z4,z6]),(0,[z32,z1,z3,z157,z5,z6]),(0,[z1,z86,z2,z3,z313,z5]),(0,[z2,z3,z4,z5,z6,z1082]),(0,[z1083,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1084,z4,z5]),(0,[z1085,z2,z3,z4,z5,z6])],[(0,[z2,z171,z3,z11,z4,z5])],[(0,[z8,z2,z3,z315,z5,z6]),(0,[z8,z25,z2,z138,z5,z6]),(0,[z1,z35,z2,z188,z4,z5]),(0,[z1,z2,z1086,z4,z5,z6])],[(0,[z225,z2,z215,z3,z4,z6]),(0,[z1,z3,z4,z985,z5,z6]),(0,[z1087,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1088]),(0,[z203,z1,z50,z3,z4,z5])],[(0,[z1089,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z283,z5,z6]),(0,[z1,z2,z3,z4,z1090,z6]),(0,[z32,z1,z3,z164,z5,z6])],[(0,[z31,z2,z42,z3,z4,z5]),(0,[z361,z480,z3,z4,z5,z6]),(0,[z1,z1091,z2,z3,z5,z6]),(0,[z1,z2,z1092,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z1093]),(0,[z112,z3,z4,z5,z6,z388])],[(0,[z173,z174,z2,z23,z4,z5]),(0,[z2,z3,z780,z24,z5,z6]),(0,[z1,z2,z3,z4,z5,z1094]),(0,[z2,z3,z11,z4,z5,z853]),(0,[z225,z2,z250,z4,z139,z6]),(0,[z1,z129,z2,z286,z3,z4]),(0,[z2,z3,z4,z5,z6,z1095]),(0,[z329,z25,z2,z3,z5,z6]),(0,[z1,z2,z1096,z4,z5,z6])],[(0,[z39,z117,z3,z4,z5,z6]),(0,[z524,z2,z80,z3,z5,z6]),(0,[z2,z23,z4,z639,z5,z6]),(0,[z1,z1097,z3,z4,z5,z6]),(0,[z1,z2,z4,z26,z6,z888]),(1,[z1,z2,z3,z825,z6]),(0,[z1098,z1,z3,z4,z5,z6])],[(0,[z1,z524,z77,z3,z5,z6])],[(0,[z1,z2,z879,z4,z5,z6]),(0,[z1,z2,z3,z4,z1099,z6]),(0,[z8,z2,z78,z3,z5,z6])],[(0,[z39,z212,z80,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1100]),(0,[z2,z1101,z3,z4,z5,z6])],[(0,[z31,z77,z3,z4,z5,z6]),(0,[z292,z2,z386,z4,z5,z6]),(0,[z1,z1102,z2,z4,z5,z6])]],
   [[(0,[z8,z621,z2,z3,z5,z6]),(0,[z1,z782,z3,z4,z5,z6]),(0,[z266,z1,z3,z4,z141,z5]),(0,[z1,z2,z1103,z3,z4,z6])],[(0,[z1,z90,z142,z4,z5,z6]),(0,[z196,z1,z302,z2,z4,z6]),(0,[z1,z2,z251,z3,z4,z6]),(0,[z1,z2,z4,z26,z178,z6]),(0,[z2,z3,z1104,z4,z5,z6])],[(0,[z56,z3,z4,z306,z5,z6]),(0,[z1,z2,z4,z1105,z5,z6]),(0,[z248,z3,z11,z4,z5,z6]),(0,[z1,z340,z90,z91,z5,z6]),(0,[z715,z2,z3,z612,z5,z6]),(0,[z1,z9,z2,z4,z216,z5])],[(0,[z1,z2,z3,z1106,z5,z6]),(0,[z3,z11,z4,z432,z5,z6]),(0,[z1,z2,z3,z1107,z4,z5]),(0,[z328,z18,z2,z3,z4,z5]),(0,[z2,z4,z508,z5,z6,z388])],[],[(0,[z1,z2,z3,z1108,z5,z6]),(0,[z173,z524,z2,z23,z5,z6]),(0,[z2,z11,z4,z341,z5,z6]),(0,[z55,z168,z2,z3,z4,z6]),(0,[z32,z13,z2,z3,z5,z6]),(0,[z1,z2,z1109,z4,z5,z6]),(0,[z1,z1110,z3,z4,z5,z6])],[(1,[z1036,z2,z3,z5,z6]),(1,[z1,z340,z90,z5,z6]),(0,[z1,z2,z3,z4,z5,z1111]),(0,[z490,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z1112,z5,z6]),(0,[z1,z179,z3,z4,z6,z586])],[(0,[z2,z1113,z11,z4,z5,z6]),(0,[z1,z1114,z2,z3,z4,z6])],[(0,[z8,z2,z3,z359,z5,z6]),(0,[z31,z2,z3,z4,z5,z434]),(0,[z1,z2,z3,z1115,z5,z6]),(0,[z266,z1,z2,z250,z4,z6]),(0,[z2,z118,z4,z5,z6,z450])],[(0,[z2,z3,z4,z430,z5,z6]),(0,[z8,z330,z2,z3,z5,z6]),(0,[z8,z2,z3,z363,z5,z6]),(0,[z280,z90,z91,z4,z5,z6]),(0,[z876,z340,z2,z3,z5,z6]),(0,[z1,z3,z4,z5,z147,z523]),(0,[z1,z2,z4,z761,z5,z6])],[(0,[z1,z1116,z2,z3,z4,z6]),(0,[z1,z2,z4,z1117,z5,z6]),(0,[z1118,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z4,z5,z860])],[(0,[z1,z3,z4,z5,z6,z1119]),(0,[z8,z3,z4,z5,z6,z134]),(0,[z1,z25,z2,z151,z5,z6]),(0,[z1,z2,z256,z4,z5,z6]),(0,[z1,z340,z90,z4,z5,z6]),(0,[z1120,z2,z3,z4,z5,z6]),(0,[z1,z1121,z2,z4,z5,z6])],[(0,[z8,z2,z667,z3,z5,z6]),(0,[z8,z2,z3,z4,z48,z6]),(0,[z1,z2,z1122,z4,z5,z6]),(0,[z1123,z2,z3,z4,z5,z6]),(0,[z203,z3,z4,z5,z6,z202])],[(0,[z1,z2,z4,z5,z6,z1124]),(0,[z93,z8,z3,z4,z5,z95]),(0,[z8,z119,z2,z4,z6,z120]),(0,[z2,z1125,z3,z4,z5,z6]),(0,[z1,z1126,z2,z4,z5,z6]),(0,[z1,z2,z193,z3,z260,z4]),(0,[z1,z2,z3,z4,z5,z365])],[(0,[z1,z2,z1127,z3,z4,z5]),(0,[z1,z25,z432,z30,z5,z6])],[(0,[z385,z2,z3,z4,z5,z526]),(0,[z2,z1128,z3,z4,z5,z6]),(0,[z311,z2,z3,z4,z98,z5])]],
   [[(0,[z1,z1129,z2,z3,z5,z6])],[(0,[z173,z77,z2,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1130]),(0,[z2,z3,z1131,z4,z5,z6]),(0,[z1,z2,z1132,z3,z4,z6]),(0,[z490,z311,z3,z4,z5,z6])],[(0,[z8,z35,z2,z3,z4,z5]),(0,[z51,z2,z103,z4,z5,z40])],[(0,[z2,z3,z4,z281,z5,z6]),(0,[z8,z2,z712,z4,z5,z6]),(0,[z2,z256,z11,z4,z5,z6]),(0,[z1,z2,z1133,z3,z4,z6])],[(0,[z280,z209,z3,z4,z5,z6]),(0,[z1,z302,z129,z2,z3,z4]),(0,[z1134,z2,z3,z4,z5,z6]),(0,[z266,z1,z3,z4,z157,z6])],[(0,[z8,z3,z4,z5,z6,z586]),(0,[z1135,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1136,z6]),(0,[z329,z2,z397,z3,z4,z6])],[(0,[z8,z2,z3,z649,z5,z6]),(0,[z1,z2,z1137,z3,z4,z5]),(0,[z280,z2,z286,z3,z4,z6]),(0,[z2,z3,z612,z5,z6,z52])],[(0,[z2,z650,z23,z4,z5,z6]),(0,[z1,z1138,z2,z3,z4,z5]),(0,[z266,z1,z2,z3,z161,z6])],[(0,[z39,z1,z79,z4,z5,z6]),(0,[z1,z2,z3,z4,z1139,z6]),(0,[z2,z83,z4,z5,z6,z52]),(0,[z1,z1140,z3,z4,z5,z6]),(0,[z1,z2,z28,z4,z26,z365])],[(0,[z1,z2,z3,z5,z6,z1141]),(0,[z9,z2,z11,z4,z5,z29]),(0,[z2,z185,z4,z5,z40,z6])],[(0,[z1,z2,z3,z4,z5,z1142]),(0,[z8,z428,z2,z3,z5,z6])],[(0,[z8,z628,z2,z3,z5,z6]),(0,[z1,z1143,z3,z4,z5,z6]),(0,[z1,z1144,z2,z3,z5,z6]),(0,[z1145,z2,z3,z161,z5,z6]),(0,[z1146,z2,z3,z4,z5,z6])],[(0,[z1,z2,z4,z1147,z5,z6]),(0,[z1,z413,z42,z3,z4,z5]),(0,[z2,z11,z4,z425,z5,z6]),(0,[z1,z1148,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1149,z5]),(0,[z229,z2,z3,z11,z5,z6]),(0,[z54,z2,z11,z4,z5,z6]),(0,[z2,z1150,z117,z3,z4,z6]),(0,[z1,z2,z188,z761,z5,z6]),(0,[z1151,z1,z2,z3,z4,z5])],[(0,[z1,z2,z1152,z4,z5,z6]),(0,[z1,z9,z524,z2,z5,z6]),(0,[z1,z2,z3,z4,z5,z1153])],[(0,[z1,z2,z1154,z4,z5,z6]),(0,[z8,z174,z2,z3,z4,z5]),(0,[z92,z2,z376,z4,z5,z6]),(0,[z64,z2,z3,z11,z5,z6]),(0,[z1,z2,z3,z4,z1155,z6]),(0,[z2,z3,z1156,z4,z5,z6])]],
   [[(0,[z1,z2,z1150,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z1157])],[(0,[z203,z8,z3,z4,z5,z6]),(0,[z1,z2,z164,z386,z4,z6]),(0,[z1,z2,z1158,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1159])],[(0,[z2,z3,z4,z1160,z5,z6]),(0,[z2,z83,z11,z4,z5,z6]),(0,[z1,z2,z1161,z4,z5,z6])],[(0,[z31,z2,z3,z4,z5,z84]),(0,[z119,z2,z215,z4,z5,z6])],[(0,[z39,z726,z3,z4,z5,z6]),(0,[z2,z256,z4,z281,z5,z6]),(0,[z266,z1,z3,z4,z629,z6])],[(0,[z174,z2,z3,z4,z139,z5]),(0,[z2,z3,z255,z11,z5,z6]),(0,[z8,z1162,z2,z4,z5,z6]),(0,[z8,z86,z2,z3,z5,z6]),(0,[z2,z11,z4,z769,z5,z6]),(0,[z1,z2,z4,z1163,z5,z6]),(0,[z1164,z1,z2,z3,z4,z6]),(0,[z2,z397,z3,z4,z430,z6])],[(0,[z511,z665,z3,z4,z5,z6]),(0,[z497,z2,z3,z4,z5,z195]),(0,[z8,z2,z4,z508,z5,z6])],[(0,[z329,z2,z3,z4,z5,z6]),(0,[z105,z2,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z908,z5]),(0,[z1,z2,z3,z4,z502,z72])],[(0,[z223,z1,z2,z444,z5,z6]),(0,[z1,z2,z3,z1165,z5,z6])],[(0,[z291,z219,z1,z2,z3,z5]),(0,[z1,z2,z3,z4,z1166,z5]),(0,[z32,z1,z190,z3,z33,z6]),(0,[z32,z1,z3,z313,z33,z5]),(0,[z32,z1,z124,z3,z33,z5])],[(0,[z8,z524,z2,z3,z5,z6]),(0,[z2,z339,z3,z4,z5,z6]),(0,[z1167,z2,z3,z4,z5,z6]),(0,[z1168,z1,z3,z4,z5,z6])],[(0,[z8,z25,z90,z2,z5,z6]),(0,[z8,z2,z3,z161,z5,z6]),(0,[z8,z578,z2,z3,z5,z6]),(0,[z340,z2,z408,z3,z5,z6]),(0,[z1169,z2,z3,z4,z5,z6])],[(0,[z1,z2,z122,z3,z4,z5]),(0,[z1,z77,z608,z3,z5,z6]),(0,[z1,z2,z3,z1170,z4,z6]),(0,[z1,z940,z3,z4,z5,z6]),(0,[z1,z2,z3,z780,z5,z6]),(0,[z2,z3,z94,z5,z6,z52]),(0,[z1,z109,z2,z188,z4,z6])],[(0,[z1,z2,z3,z4,z5,z1171]),(0,[z3,z11,z4,z5,z6,z73]),(0,[z1,z129,z2,z3,z4,z5]),(0,[z1,z3,z87,z4,z432,z5]),(0,[z1,z2,z3,z132,z5,z6])],[(0,[z1,z2,z3,z1172,z5,z6]),(0,[z8,z2,z762,z3,z4,z5]),(0,[z90,z91,z11,z4,z5,z6]),(0,[z2,z3,z4,z1173,z5,z6]),(0,[z1,z1174,z2,z3,z4,z6]),(0,[z1,z2,z3,z1175,z5,z6]),(0,[z1,z60,z231,z2,z4,z5])],[(0,[z726,z80,z3,z4,z5,z6]),(0,[z1176,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1177,z5,z6])]],
   [[(0,[z8,z2,z3,z110,z5,z6])],[(0,[z1,z1178,z3,z4,z5,z6]),(0,[z8,z2,z3,z383,z5,z6]),(0,[z93,z1,z3,z612,z4,z5]),(0,[z1,z18,z662,z3,z4,z5])],[(0,[z1,z2,z3,z1179,z5,z6]),(0,[z93,z1,z3,z94,z5,z95])],[(0,[z2,z3,z4,z5,z6,z1180]),(0,[z1,z2,z1181,z4,z5,z6]),(0,[z1182,z2,z3,z4,z5,z6])],[(0,[z1,z25,z2,z482,z5,z6]),(0,[z1,z2,z3,z1183,z5,z6]),(0,[z2,z323,z4,z88,z5,z6]),(0,[z1,z2,z3,z47,z48,z6])],[(0,[z1,z2,z3,z4,z6,z1184]),(0,[z1185,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1186,z5,z6]),(0,[z1,z2,z3,z4,z5,z1187])],[(0,[z8,z633,z2,z3,z5,z6]),(0,[z1,z90,z835,z4,z5,z6])],[(0,[z183,z8,z2,z3,z5,z6]),(0,[z8,z2,z138,z188,z5,z6]),(0,[z266,z3,z11,z4,z6,z68]),(0,[z1,z2,z4,z1188,z5,z6]),(0,[z93,z1,z3,z612,z5,z95])],[(0,[z2,z212,z3,z11,z4,z6]),(0,[z1,z302,z90,z2,z4,z6]),(0,[z1,z2,z3,z4,z5,z1189]),(0,[z1,z25,z2,z397,z30,z6]),(1,[z1,z2,z3,z46,z98])],[(0,[z1,z2,z1190,z4,z5,z6]),(0,[z2,z23,z4,z5,z350,z6]),(0,[z109,z2,z3,z11,z4,z6]),(0,[z1,z9,z2,z185,z4,z5]),(0,[z280,z90,z3,z4,z5,z6]),(0,[z93,z1,z373,z3,z4,z5]),(0,[z1,z2,z83,z94,z5,z6]),(0,[z25,z2,z430,z30,z5,z6]),(0,[z490,z1,z3,z46,z5,z6]),(0,[z1,z3,z115,z5,z586,z194]),(0,[z2,z3,z383,z5,z6,z388])],[(0,[z219,z1,z2,z212,z3,z6]),(0,[z1,z2,z3,z4,z5,z1191]),(0,[z490,z3,z11,z4,z5,z6])],[(0,[z330,z80,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z52]),(0,[z328,z2,z83,z4,z5,z6])],[(0,[z2,z3,z4,z717,z123,z6]),(0,[z1,z2,z4,z382,z5,z6]),(0,[z32,z1,z3,z33,z5,z6]),(0,[z2,z3,z313,z4,z281,z5]),(0,[z1192,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z114,z123,z6]),(0,[z1,z2,z386,z4,z5,z6]),(0,[z2,z1193,z3,z4,z5,z6]),(0,[z1,z2,z28,z4,z6,z888]),(0,[z1,z2,z1194,z4,z5,z6])],[(0,[z1,z1195,z2,z3,z4,z5]),(0,[z2,z3,z4,z1196,z5,z6]),(0,[z1,z2,z83,z612,z5,z6]),(0,[z2,z3,z4,z1197,z5,z6])],[(0,[z8,z219,z2,z3,z5,z6]),(0,[z1198,z1,z2,z3,z5,z6]),(0,[z266,z1,z3,z4,z141,z6]),(0,[z328,z2,z4,z341,z5,z6])]],
   [[(0,[z1,z2,z971,z4,z5,z6])],[(0,[z207,z1,z79,z2,z4,z6]),(0,[z1,z2,z4,z1199,z5,z6]),(0,[z2,z4,z382,z5,z6,z450]),(0,[z1,z248,z397,z3,z4,z6])],[(0,[z2,z3,z1001,z4,z5,z6]),(0,[z1,z2,z193,z3,z4,z5])],[(0,[z219,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z1200,z5,z6]),(0,[z1,z340,z2,z3,z5,z6]),(0,[z1,z1201,z3,z4,z5,z6]),(0,[z2,z4,z425,z5,z6,z202])],[(0,[z370,z2,z3,z11,z4,z6]),(0,[z1,z1202,z2,z4,z5,z6]),(0,[z225,z2,z3,z4,z139,z6]),(0,[z2,z193,z3,z4,z430,z5])],[(0,[z2,z3,z11,z4,z5,z6]),(0,[z1,z2,z3,z4,z1203,z5])],[(0,[z524,z2,z3,z139,z5,z6]),(0,[z8,z25,z2,z30,z5,z6]),(0,[z8,z2,z3,z512,z5,z6])],[(0,[z1,z2,z3,z1204,z5,z6]),(0,[z1,z1205,z3,z4,z5,z6]),(0,[z2,z3,z4,z1206,z5,z6]),(1,[z266,z1,z3,z161,z6]),(0,[z1207,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1208,z4,z6])],[(0,[z291,z1,z79,z2,z4,z5]),(0,[z1,z2,z1209,z4,z5,z6]),(0,[z1,z2,z1210,z4,z5,z6]),(0,[z8,z109,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1211,z6]),(0,[z93,z328,z3,z4,z5,z95])],[(0,[z36,z2,z3,z11,z106,z6]),(0,[z280,z1,z90,z4,z5,z6]),(0,[z1,z302,z2,z573,z3,z4]),(0,[z93,z1,z3,z612,z5,z6])],[(0,[z210,z86,z2,z3,z5,z6])],[(0,[z1,z2,z1212,z3,z4,z5]),(0,[z2,z3,z711,z4,z5,z6]),(0,[z55,z58,z2,z3,z4,z6]),(0,[z1,z2,z256,z313,z4,z5]),(0,[z203,z217,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z727,z6]),(0,[z1213,z2,z3,z4,z5,z6]),(0,[z1214,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1215,z5,z6])],[(0,[z77,z80,z3,z4,z5,z6]),(0,[z56,z726,z3,z4,z5,z6]),(0,[z225,z2,z182,z3,z4,z6]),(0,[z1,z3,z4,z1216,z5,z6])],[(0,[z112,z8,z3,z4,z5,z6]),(0,[z530,z2,z4,z362,z5,z6]),(0,[z1,z2,z28,z316,z4,z6]),(0,[z328,z2,z3,z4,z247,z6])],[(0,[z1,z9,z2,z4,z508,z5])]],
   [[(0,[z2,z3,z11,z150,z5,z6]),(0,[z1,z90,z43,z4,z5,z6]),(0,[z280,z2,z573,z3,z4,z5]),(0,[z1,z340,z209,z3,z5,z6]),(0,[z1,z2,z3,z260,z4,z6]),(0,[z1217,z2,z3,z4,z5,z6]),(0,[z344,z2,z4,z508,z5,z6])],[(0,[z1,z1218,z3,z4,z5,z6]),(0,[z32,z1,z464,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z860]),(0,[z1,z2,z3,z115,z46,z19])],[(0,[z1,z2,z1219,z3,z4,z6]),(0,[z8,z2,z83,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1220]),(0,[z2,z3,z4,z247,z6,z52])],[(0,[z1,z248,z3,z4,z5,z6]),(0,[z1,z2,z835,z4,z5,z6]),(0,[z1,z2,z3,z4,z825,z6])],[(0,[z1,z2,z3,z4,z1221,z5])],[(0,[z1,z2,z103,z4,z5,z6]),(0,[z1,z99,z2,z3,z46,z6]),(0,[z1,z2,z1222,z4,z5,z6])],[(0,[z280,z2,z3,z4,z5,z6]),(0,[z1,z1223,z3,z4,z5,z6]),(0,[z1,z302,z90,z91,z4,z6]),(0,[z1,z2,z3,z4,z1224,z6]),(0,[z1,z2,z3,z4,z1225,z6]),(0,[z1,z2,z83,z251,z4,z6])],[(0,[z1,z2,z4,z1226,z5,z6])],[(0,[z1,z1227,z2,z3,z4,z5]),(0,[z32,z1,z3,z438,z5,z6]),(0,[z1,z2,z3,z1228,z4,z5])],[(0,[z1,z2,z3,z4,z1229,z6]),(0,[z8,z2,z3,z493,z5,z6]),(0,[z8,z2,z716,z4,z5,z6]),(0,[z1,z2,z3,z985,z5,z6]),(0,[z282,z2,z4,z382,z5,z6]),(0,[z1230,z2,z3,z4,z5,z6])],[(0,[z2,z3,z11,z378,z5,z6]),(0,[z1,z174,z2,z4,z26,z5]),(0,[z1231,z2,z3,z4,z5,z6]),(0,[z93,z1,z3,z4,z5,z722]),(0,[z1232,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z383,z5])],[(0,[z8,z2,z819,z4,z5,z6]),(0,[z8,z119,z25,z2,z5,z6]),(0,[z32,z105,z2,z3,z5,z6]),(0,[z1,z2,z4,z6,z888,z120]),(0,[z344,z2,z3,z383,z5,z6])],[(0,[z56,z79,z2,z4,z5,z6]),(0,[z1,z2,z1233,z3,z4,z5]),(0,[z1,z2,z3,z260,z87,z4]),(0,[z1234,z2,z3,z4,z5,z6])],[(0,[z328,z2,z3,z4,z5,z6]),(0,[z1,z2,z156,z185,z4,z5]),(0,[z3,z4,z5,z6,z357,z134]),(0,[z217,z3,z4,z5,z6,z586])],[(0,[z173,z524,z2,z3,z5,z6]),(0,[z1235,z1,z3,z4,z5,z6]),(0,[z2,z1236,z3,z4,z5,z6]),(0,[z1,z2,z383,z508,z5,z6])],[(0,[z2,z3,z4,z1237,z5,z6]),(0,[z1,z2,z3,z4,z6,z888]),(0,[z1238,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z964,z5,z6])]],
   [[(0,[z1,z2,z3,z1239,z4,z6]),(0,[z55,z2,z3,z4,z717,z6]),(0,[z1,z2,z1137,z316,z4,z5]),(0,[z490,z1,z3,z4,z98,z5]),(0,[z344,z2,z3,z4,z19,z72])],[(0,[z1036,z2,z3,z4,z5,z6]),(0,[z1240,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1241,z4,z6])],[(0,[z180,z77,z3,z4,z5,z6]),(0,[z1,z77,z42,z3,z4,z5]),(0,[z2,z3,z11,z4,z141,z5]),(0,[z32,z1,z3,z164,z4,z6])],[(0,[z364,z2,z3,z4,z5,z6]),(0,[z173,z2,z22,z23,z4,z6]),(0,[z1,z524,z2,z42,z3,z5]),(0,[z1,z2,z3,z1242,z4,z6]),(0,[z1,z2,z171,z3,z4,z5]),(0,[z2,z1243,z3,z4,z5,z6])],[(0,[z51,z2,z3,z4,z5,z526]),(0,[z1,z2,z4,z1244,z5,z6]),(0,[z1,z2,z115,z425,z5,z194])],[(0,[z207,z219,z1,z2,z3,z6]),(0,[z1,z2,z3,z4,z5,z768]),(0,[z1245,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z146,z6,z678]),(0,[z1,z2,z3,z4,z1246,z6]),(0,[z1,z2,z3,z4,z178,z6])],[(0,[z79,z2,z11,z4,z5,z6]),(0,[z1,z2,z4,z1247,z5,z6]),(0,[z3,z4,z5,z6,z202,z586])],[(0,[z1,z2,z1248,z4,z5,z6]),(0,[z1,z2,z1249,z3,z4,z5]),(0,[z266,z1,z3,z4,z6,z630]),(1,[z1,z2,z761,z5,z6]),(0,[z2,z3,z4,z1250,z5,z6]),(0,[z1,z2,z3,z46,z98,z5])],[(0,[z207,z92,z2,z3,z4,z6]),(0,[z1,z2,z1113,z4,z5,z6]),(0,[z524,z2,z108,z3,z5,z6]),(0,[z31,z2,z3,z4,z5,z647]),(0,[z1,z2,z3,z5,z6,z1251]),(0,[z1,z2,z1252,z3,z4,z6])],[(0,[z1,z2,z3,z4,z1253,z6]),(0,[z1,z2,z256,z190,z4,z6]),(0,[z93,z1,z3,z4,z247,z5]),(0,[z1,z2,z3,z964,z5,z194])],[(0,[z1,z2,z4,z817,z5,z6]),(0,[z1254,z2,z3,z4,z5,z6]),(0,[z32,z266,z1,z3,z46,z6]),(0,[z1,z2,z1255,z4,z5,z6]),(0,[z1,z3,z4,z141,z146,z5]),(0,[z2,z3,z4,z1256,z5,z6]),(0,[z1,z375,z2,z132,z5,z6])],[(0,[z1,z2,z1257,z3,z4,z5]),(0,[z1258,z2,z3,z4,z5,z6]),(0,[z1,z2,z1259,z3,z4,z5])],[(0,[z2,z3,z1260,z4,z5,z6]),(0,[z266,z1,z236,z3,z4,z6]),(0,[z2,z1261,z3,z4,z5,z6])],[(0,[z8,z2,z4,z425,z5,z6]),(0,[z8,z2,z250,z4,z5,z6]),(0,[z1,z2,z1262,z3,z5,z6]),(0,[z1263,z2,z3,z4,z5,z6]),(0,[z603,z1,z25,z2,z5,z6]),(0,[z266,z1,z3,z4,z170,z6]),(0,[z1,z2,z1264,z4,z5,z6])],[(0,[z2,z3,z4,z1265,z5,z6]),(0,[z1,z2,z1266,z3,z4,z5]),(0,[z1,z3,z4,z1267,z5,z6])],[(0,[z173,z39,z90,z4,z5,z6]),(0,[z291,z92,z2,z3,z4,z5]),(0,[z183,z219,z2,z3,z5,z6]),(0,[z8,z2,z680,z3,z5,z6]),(0,[z32,z8,z3,z5,z147,z6]),(0,[z1,z50,z2,z3,z354,z5])]],
   [[(0,[z1,z370,z2,z4,z88,z6]),(0,[z2,z108,z4,z362,z5,z6]),(0,[z8,z2,z3,z11,z5,z6]),(0,[z1268,z2,z3,z4,z5,z6]),(0,[z1269,z2,z3,z4,z5,z6]),(0,[z1,z2,z28,z4,z508,z6]),(0,[z1,z60,z2,z46,z6,z37])],[(0,[z1,z2,z42,z185,z4,z5]),(0,[z1,z3,z4,z5,z6,z722])],[(0,[z1,z2,z1270,z4,z5,z6]),(0,[z129,z2,z3,z11,z4,z5])],[(0,[z56,z3,z4,z5,z6,z420]),(0,[z1,z340,z90,z3,z5,z6]),(0,[z1271,z2,z3,z4,z5,z6]),(0,[z1,z1272,z3,z4,z5,z6])],[(0,[z1,z1273,z2,z3,z4,z6]),(0,[z8,z2,z3,z164,z4,z6]),(0,[z266,z1,z171,z3,z4,z68]),(0,[z93,z3,z4,z5,z52,z95]),(0,[z1,z2,z3,z115,z5,z474])],[(0,[z1,z2,z1274,z4,z5,z6])],[(0,[z1,z726,z3,z4,z5,z6]),(0,[z2,z579,z3,z11,z5,z6]),(0,[z2,z3,z4,z5,z1275,z6]),(0,[z1,z2,z251,z3,z612,z6]),(0,[z344,z119,z2,z3,z4,z6])],[(0,[z8,z2,z286,z3,z4,z6]),(0,[z1036,z2,z117,z3,z5,z6]),(0,[z1,z1276,z2,z3,z4,z5]),(0,[z1,z2,z3,z1277,z5,z6]),(0,[z983,z2,z3,z4,z178,z6]),(0,[z231,z2,z3,z4,z5,z357])],[(0,[z1,z2,z3,z4,z1278,z6]),(0,[z8,z516,z2,z3,z5,z6]),(0,[z2,z3,z11,z4,z5,z365]),(0,[z179,z2,z3,z11,z4,z6]),(0,[z2,z3,z4,z5,z1279,z6]),(0,[z311,z60,z2,z4,z5,z6])],[(0,[z1,z370,z2,z3,z4,z6]),(0,[z1,z1280,z2,z3,z5,z6]),(0,[z8,z2,z3,z4,z19,z72]),(0,[z1,z2,z4,z1281,z5,z6])],[(0,[z180,z480,z3,z4,z5,z6]),(0,[z862,z8,z2,z3,z4,z6]),(0,[z1,z2,z28,z3,z4,z365]),(0,[z1,z2,z1282,z4,z5,z6]),(0,[z2,z3,z734,z383,z5,z6])],[(0,[z291,z1,z2,z212,z3,z4]),(0,[z2,z138,z786,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z934]),(0,[z1,z3,z4,z5,z722,z95]),(0,[z1,z4,z283,z5,z6,z134]),(0,[z767,z2,z3,z4,z5,z6])],[(0,[z965,z1,z2,z3,z4,z5]),(0,[z2,z3,z11,z4,z1035,z6]),(0,[z329,z2,z3,z87,z4,z5]),(0,[z2,z3,z4,z1283,z5,z6])],[(0,[z1,z1284,z2,z4,z5,z6]),(0,[z32,z1,z3,z659,z5,z6]),(1,[z1,z2,z3,z383,z19])],[],[(0,[z1,z90,z242,z4,z5,z6]),(0,[z1,z2,z711,z4,z5,z6]),(0,[z998,z1,z2,z4,z5,z6])]],
   [[(0,[z1,z1285,z2,z3,z4,z6]),(0,[z266,z1,z446,z3,z4,z6]),(0,[z282,z2,z171,z3,z4,z5]),(0,[z1286,z2,z3,z4,z5,z6])],[(1,[z280,z90,z4,z5,z6]),(0,[z1,z2,z3,z1287,z4,z5]),(0,[z1,z9,z2,z4,z5,z165]),(0,[z36,z2,z3,z106,z61,z6])],[(0,[z280,z2,z579,z3,z5,z6]),(0,[z1,z2,z251,z4,z341,z6]),(0,[z490,z1,z3,z106,z5,z6]),(0,[z1288,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1289,z4,z5,z6]),(0,[z55,z232,z2,z3,z4,z6]),(0,[z8,z2,z885,z3,z4,z5]),(0,[z1,z129,z2,z579,z3,z5]),(0,[z1,z2,z3,z4,z6,z1290]),(0,[z1,z2,z4,z5,z6,z888]),(0,[z2,z3,z4,z1291,z5,z6]),(0,[z2,z3,z46,z6,z357,z37])],[(0,[z302,z2,z408,z3,z4,z6]),(0,[z1292,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z115,z48])],[(0,[z39,z665,z3,z4,z5,z6]),(0,[z1,z79,z2,z4,z5,z6]),(0,[z1,z9,z77,z4,z5,z6]),(0,[z8,z2,z3,z644,z5,z6]),(0,[z329,z3,z4,z432,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1293]),(0,[z1,z2,z3,z4,z1294,z6]),(0,[z2,z3,z4,z1295,z5,z6]),(0,[z1,z2,z3,z46,z825,z6])],[(0,[z2,z323,z3,z4,z5,z6]),(0,[z2,z11,z4,z1003,z5,z6]),(0,[z32,z1,z3,z545,z5,z6]),(0,[z1,z2,z3,z106,z6,z445]),(0,[z203,z1,z3,z47,z5,z6])],[(0,[z8,z2,z22,z3,z4,z6]),(0,[z1,z1296,z3,z4,z5,z6])],[(0,[z1,z119,z2,z605,z4,z6]),(0,[z1,z2,z3,z1297,z5,z6]),(0,[z2,z3,z161,z5,z6,z450]),(0,[z311,z231,z2,z3,z4,z5])],[(0,[z8,z25,z2,z3,z5,z6]),(0,[z8,z2,z3,z46,z6,z37]),(0,[z8,z2,z3,z654,z5,z6]),(0,[z1019,z2,z3,z4,z5,z6]),(0,[z1298,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1299])],[(0,[z180,z56,z3,z4,z5,z6]),(0,[z32,z8,z665,z3,z5,z6]),(0,[z32,z8,z480,z3,z5,z6]),(0,[z1,z2,z3,z46,z116,z6])],[(0,[z2,z314,z254,z4,z5,z6])],[(0,[z1,z2,z4,z1300,z5,z6])],[],[(0,[z414,z2,z108,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1301]),(0,[z1302,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z94,z247,z6])]],
   [[(0,[z1303,z2,z3,z4,z5,z6]),(0,[z524,z2,z3,z11,z5,z6]),(0,[z32,z93,z1,z3,z115,z5]),(0,[z1,z2,z3,z383,z19,z72])],[(0,[z1,z1304,z2,z3,z4,z5]),(0,[z1,z2,z444,z212,z3,z6]),(0,[z2,z3,z4,z139,z6,z230]),(0,[z1,z18,z2,z103,z4,z5]),(0,[z1,z2,z3,z4,z1305,z5])],[(0,[z1,z2,z1306,z4,z5,z6]),(0,[z32,z93,z8,z3,z5,z6]),(0,[z1284,z2,z11,z4,z5,z6]),(0,[z93,z1,z3,z4,z5,z448]),(0,[z1,z25,z2,z761,z5,z6])],[(0,[z1,z2,z3,z1307,z4,z5]),(0,[z32,z1,z25,z90,z5,z6]),(0,[z1,z35,z90,z2,z4,z5])],[(0,[z39,z41,z3,z4,z5,z6]),(0,[z1,z2,z3,z1308,z5,z6]),(0,[z413,z3,z11,z4,z5,z6]),(0,[z2,z3,z11,z355,z5,z6]),(0,[z1,z2,z3,z612,z247,z6]),(0,[z702,z1,z2,z3,z4,z72]),(0,[z203,z1,z3,z4,z48,z6])],[],[(0,[z1309,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z800,z5,z6]),(0,[z1,z119,z2,z4,z6,z476]),(0,[z1310,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z673,z5,z6]),(0,[z1,z3,z4,z1311,z5,z6]),(0,[z2,z3,z11,z4,z6,z1066]),(0,[z1,z302,z2,z3,z4,z6]),(0,[z1,z2,z3,z46,z170,z6]),(0,[z1312,z1,z3,z4,z5,z6]),(0,[z1313,z1,z3,z4,z5,z6]),(0,[z217,z2,z3,z4,z48,z6]),(0,[z1,z2,z1314,z4,z5,z6])],[(0,[z219,z1,z2,z122,z3,z5]),(0,[z1,z1315,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1316,z6]),(0,[z2,z3,z1317,z4,z5,z6]),(0,[z112,z1,z4,z508,z5,z6])],[(0,[z173,z2,z117,z4,z5,z6]),(0,[z1,z35,z2,z23,z4,z5]),(0,[z419,z2,z3,z4,z49,z6]),(0,[z8,z2,z4,z341,z5,z6]),(0,[z1,z162,z2,z3,z4,z141]),(0,[z1,z60,z4,z5,z6,z134])],[(0,[z1,z2,z444,z3,z5,z6]),(0,[z2,z42,z3,z11,z4,z5]),(0,[z31,z370,z2,z3,z4,z6]),(0,[z32,z1,z2,z256,z5,z6]),(0,[z1318,z2,z3,z4,z5,z6]),(0,[z1319,z2,z3,z4,z5,z6]),(0,[z1,z814,z2,z3,z4,z72])],[(0,[z1,z2,z3,z4,z5,z1320]),(0,[z32,z8,z3,z146,z5,z6]),(0,[z2,z3,z4,z5,z6,z202]),(0,[z1,z1321,z2,z3,z4,z6]),(0,[z1,z1322,z2,z3,z4,z5]),(0,[z1,z2,z4,z1323,z5,z6]),(0,[z1,z2,z3,z4,z5,z1324]),(0,[z2,z215,z4,z26,z5,z6])],[(0,[z8,z179,z2,z3,z4,z6]),(0,[z1,z1325,z2,z3,z4,z5])],[(0,[z92,z2,z571,z4,z5,z6]),(0,[z60,z2,z11,z4,z5,z6]),(0,[z1,z1022,z2,z4,z5,z6]),(0,[z1,z1326,z2,z4,z5,z6]),(0,[z2,z3,z4,z1327,z5,z6]),(0,[z1,z60,z2,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z178]),(0,[z1,z4,z425,z5,z6,z586])],[(0,[z1,z2,z1328,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z1329]),(0,[z8,z2,z118,z4,z5,z6]),(0,[z2,z250,z11,z4,z5,z6]),(0,[z1,z2,z3,z94,z5,z6])],[(0,[z1,z2,z3,z1330,z5,z6]),(0,[z2,z573,z3,z11,z4,z5]),(0,[z2,z3,z11,z4,z98,z5]),(0,[z1,z256,z197,z4,z5,z6]),(0,[z1,z35,z2,z28,z4,z26])]],
   [[(0,[z1,z2,z3,z1331,z5,z6]),(0,[z1332,z2,z3,z4,z5,z6])],[(0,[z8,z25,z2,z376,z5,z6]),(0,[z25,z2,z11,z30,z5,z6]),(0,[z1,z3,z4,z5,z6,z1333])],[(0,[z1,z1334,z2,z4,z5,z6]),(0,[z1,z1335,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1336]),(0,[z1,z2,z1059,z3,z4,z5]),(0,[z1,z2,z3,z612,z5,z6]),(0,[z1,z2,z1337,z4,z5,z6]),(0,[z2,z3,z1338,z4,z5,z6]),(0,[z490,z1,z3,z46,z4,z6]),(0,[z112,z1,z3,z383,z5,z6])],[(0,[z207,z1,z2,z444,z3,z6]),(0,[z1,z2,z3,z4,z1339,z6])],[(0,[z2,z42,z3,z4,z5,z40]),(0,[z8,z2,z397,z3,z4,z6]),(0,[z2,z3,z4,z5,z40,z934]),(0,[z1,z2,z1340,z3,z4,z5]),(0,[z1341,z2,z3,z4,z5,z6])],[(0,[z1,z1342,z2,z3,z4,z5]),(0,[z1,z2,z3,z1343,z5,z6])],[(0,[z1145,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1344]),(0,[z282,z2,z3,z67,z5,z6]),(0,[z2,z3,z260,z4,z430,z6])],[(0,[z8,z2,z3,z4,z247,z6]),(0,[z9,z2,z117,z4,z5,z6]),(0,[z1,z1345,z2,z3,z4,z5]),(0,[z266,z1,z4,z382,z6,z68]),(0,[z1,z2,z1346,z4,z5,z6]),(0,[z112,z1,z3,z4,z19,z72])],[(0,[z291,z8,z2,z3,z4,z5]),(0,[z1,z2,z1347,z4,z5,z6]),(0,[z1,z2,z1348,z4,z5,z6])],[(0,[z1,z2,z3,z1349,z5,z6]),(0,[z173,z2,z23,z4,z5,z6]),(0,[z2,z3,z1350,z4,z5,z6]),(0,[z1,z54,z179,z2,z4,z6])],[(0,[z291,z1,z2,z444,z3,z5]),(0,[z1,z119,z2,z22,z4,z6]),(0,[z8,z163,z2,z3,z5,z6]),(0,[z1351,z2,z3,z4,z5,z6]),(0,[z1,z2,z193,z397,z3,z4])],[(0,[z55,z77,z3,z4,z5,z6]),(0,[z1,z2,z1133,z185,z4,z6]),(0,[z1,z2,z4,z1352,z5,z6])],[(0,[z8,z90,z91,z4,z5,z6]),(0,[z32,z8,z86,z3,z5,z6]),(0,[z2,z1353,z117,z3,z5,z6]),(0,[z1,z2,z1354,z3,z4,z5])],[(0,[z8,z2,z3,z627,z5,z6]),(0,[z2,z138,z188,z11,z5,z6]),(0,[z266,z1,z81,z3,z4,z6]),(0,[z2,z3,z4,z1355,z5,z6]),(0,[z1356,z2,z3,z4,z5,z6]),(0,[z1,z2,z188,z5,z6,z237]),(0,[z1,z231,z2,z3,z4,z5])],[(0,[z291,z39,z80,z3,z4,z5])]],
   [[(1,[z1,z25,z248,z5,z6]),(0,[z1,z2,z3,z106,z98,z5])],[(0,[z31,z2,z3,z4,z5,z195]),(0,[z364,z2,z28,z4,z26,z6]),(0,[z2,z3,z4,z5,z794,z6]),(0,[z9,z2,z323,z4,z5,z6]),(0,[z1,z2,z3,z1357,z4,z5]),(0,[z1,z27,z2,z3,z4,z245])],[(0,[z1,z2,z1358,z3,z4,z5]),(0,[z1,z2,z4,z1359,z5,z6])],[(0,[z1,z2,z3,z4,z1360,z6]),(0,[z32,z3,z11,z33,z5,z6]),(0,[z311,z2,z4,z283,z5,z6])],[(0,[z2,z711,z23,z4,z5,z6]),(0,[z8,z2,z3,z602,z5,z6]),(0,[z8,z2,z190,z3,z4,z6]),(0,[z8,z2,z3,z313,z4,z5]),(0,[z8,z2,z124,z3,z4,z5]),(0,[z2,z3,z313,z11,z4,z5]),(0,[z1,z2,z118,z67,z5,z6]),(0,[z1,z2,z3,z1361,z5,z6]),(0,[z1,z2,z3,z4,z5,z722]),(0,[z1,z814,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z1362,z6]),(0,[z2,z1363,z3,z4,z5,z6]),(0,[z2,z3,z4,z1364,z5,z6])],[(0,[z1,z2,z1365,z3,z4,z5]),(0,[z54,z2,z4,z5,z6,z202])],[(0,[z8,z2,z3,z4,z5,z6]),(0,[z1,z2,z1366,z3,z4,z5]),(0,[z1367,z1,z2,z4,z5,z6])],[(0,[z1,z2,z316,z4,z5,z6]),(0,[z8,z36,z2,z3,z106,z6])],[],[(0,[z2,z22,z215,z3,z4,z6]),(0,[z55,z198,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1368]),(0,[z2,z3,z164,z4,z281,z6]),(0,[z282,z162,z2,z3,z4,z6])],[(0,[z1,z2,z1369,z4,z5,z6]),(0,[z1370,z2,z3,z4,z5,z6])],[(0,[z1,z174,z2,z3,z4,z5]),(0,[z2,z1371,z3,z4,z5,z6])],[(0,[z471,z2,z3,z4,z517,z6]),(0,[z2,z3,z4,z5,z6,z1372]),(0,[z1,z2,z1373,z4,z5,z6]),(0,[z13,z86,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z6,z790])],[(0,[z1,z2,z3,z4,z6,z1374]),(0,[z225,z2,z3,z4,z49,z6]),(0,[z1,z2,z3,z4,z5,z1375]),(0,[z1,z2,z28,z3,z383,z6])],[(0,[z1,z79,z2,z212,z4,z6]),(0,[z2,z608,z3,z11,z5,z6]),(0,[z1,z2,z1376,z3,z4,z6]),(0,[z1,z2,z3,z4,z1377,z5]),(0,[z1,z2,z3,z47,z5,z101])]],
   [[(0,[z1,z2,z3,z4,z1378,z5]),(0,[z1,z2,z1353,z3,z5,z6]),(0,[z1379,z2,z3,z4,z5,z6]),(0,[z1380,z1,z2,z3,z5,z6]),(0,[z2,z3,z4,z1381,z5,z6]),(0,[z1,z3,z4,z1382,z5,z6])],[(0,[z1,z1056,z2,z3,z4,z5]),(0,[z196,z1,z340,z2,z5,z6]),(0,[z1,z2,z3,z4,z1383,z6]),(0,[z1,z2,z4,z141,z382,z5]),(0,[z1384,z2,z3,z4,z5,z6]),(0,[z1,z2,z156,z3,z4,z178]),(0,[z1,z2,z156,z3,z383,z5]),(0,[z1,z375,z4,z5,z6,z73])],[(0,[z8,z2,z28,z4,z26,z6]),(0,[z1,z1162,z2,z4,z5,z6]),(0,[z2,z190,z3,z4,z281,z6]),(0,[z490,z1,z231,z3,z4,z5]),(0,[z1,z3,z4,z19,z73,z72])],[(0,[z1,z2,z1385,z3,z4,z6]),(0,[z1,z2,z22,z4,z26,z6]),(0,[z8,z530,z2,z3,z5,z6]),(0,[z2,z251,z3,z11,z4,z6]),(0,[z2,z3,z11,z4,z1136,z6]),(0,[z196,z1,z129,z2,z4,z5]),(0,[z1,z2,z3,z1386,z5,z6]),(0,[z2,z1387,z3,z4,z5,z6]),(0,[z1388,z2,z3,z4,z5,z6]),(0,[z1,z179,z2,z3,z115,z194])],[(0,[z219,z1,z79,z2,z5,z6]),(0,[z1,z2,z3,z4,z1389,z6]),(0,[z2,z4,z283,z5,z6,z357])],[(0,[z1,z2,z3,z4,z5,z1390])],[(0,[z1,z2,z1062,z4,z5,z6]),(0,[z1,z2,z3,z1391,z5,z6]),(0,[z266,z1,z3,z4,z6,z790]),(0,[z93,z1,z83,z4,z5,z95]),(0,[z311,z3,z4,z5,z6,z134])],[(0,[z1,z524,z2,z3,z5,z6]),(0,[z1,z2,z4,z26,z206,z6]),(0,[z292,z86,z2,z3,z5,z6]),(1,[z93,z1,z3,z4,z247]),(0,[z328,z2,z251,z3,z4,z6])],[(0,[z8,z50,z2,z3,z47,z5]),(0,[z1,z2,z1392,z4,z5,z6]),(0,[z85,z25,z2,z3,z5,z6]),(0,[z1,z36,z2,z3,z211,z6]),(0,[z1393,z2,z3,z4,z5,z6])],[(0,[z1,z109,z90,z2,z4,z6])],[(0,[z93,z1,z4,z341,z5,z95]),(0,[z1,z2,z3,z1394,z5,z6]),(0,[z1,z2,z3,z46,z4,z98]),(0,[z1,z3,z4,z98,z5,z134]),(0,[z1,z228,z2,z3,z4,z19])],[(0,[z8,z2,z185,z4,z5,z6]),(0,[z2,z3,z11,z4,z1149,z5]),(0,[z2,z3,z1015,z612,z5,z6])],[(1,[z2,z3,z4,z717,z6])],[(0,[z1,z2,z3,z67,z5,z6])],[(0,[z8,z2,z3,z467,z5,z6]),(0,[z8,z2,z3,z699,z5,z6]),(0,[z2,z3,z4,z19,z388,z72])],[(0,[z291,z2,z3,z11,z4,z5]),(0,[z1,z109,z2,z23,z4,z6]),(0,[z1,z2,z3,z1395,z5,z6]),(0,[z2,z3,z4,z5,z934,z84]),(0,[z1036,z1,z2,z3,z5,z6]),(0,[z1,z36,z60,z2,z4,z6]),(0,[z1,z2,z3,z106,z825,z6]),(0,[z1,z3,z132,z5,z6,z73])]],
   [[(0,[z1396,z1,z2,z3,z4,z5]),(0,[z8,z2,z3,z204,z5,z6]),(0,[z1,z2,z3,z4,z1397,z6]),(0,[z93,z1,z2,z3,z4,z247]),(1,[z203,z1,z3,z115,z5])],[(0,[z39,z705,z3,z4,z5,z6]),(0,[z1,z2,z1398,z4,z5,z6]),(0,[z736,z3,z11,z4,z5,z6]),(0,[z2,z3,z4,z920,z5,z6])],[(0,[z207,z1,z2,z122,z3,z4]),(0,[z2,z3,z4,z139,z6,z402]),(0,[z1,z370,z2,z42,z3,z4]),(0,[z1399,z2,z3,z4,z5,z6]),(0,[z1,z2,z67,z382,z5,z6]),(0,[z1,z259,z2,z3,z4,z19]),(0,[z2,z3,z1400,z4,z5,z6]),(0,[z329,z2,z193,z3,z4,z5])],[(0,[z2,z3,z10,z4,z5,z463]),(0,[z292,z2,z3,z164,z4,z6])],[(0,[z8,z2,z3,z4,z141,z5])],[(0,[z1,z2,z3,z1401,z5,z6]),(0,[z1402,z2,z3,z4,z5,z6])],[(0,[z2,z108,z690,z4,z5,z6]),(0,[z1,z2,z3,z4,z1403,z6]),(0,[z2,z3,z4,z5,z6,z1404])],[(0,[z77,z117,z3,z4,z5,z6]),(0,[z2,z3,z11,z4,z1166,z5]),(0,[z1,z2,z3,z4,z5,z1405]),(0,[z1,z2,z4,z1406,z5,z6])],[(0,[z173,z2,z151,z4,z5,z6]),(0,[z8,z2,z3,z5,z6,z237]),(0,[z2,z3,z11,z5,z6,z655]),(0,[z1407,z2,z3,z4,z5,z6]),(0,[z1,z2,z138,z645,z5,z6]),(1,[z93,z1,z3,z612,z5]),(0,[z1,z2,z4,z283,z5,z6])],[(0,[z1408,z1,z2,z3,z4,z6]),(0,[z93,z1,z3,z4,z247,z95]),(0,[z1409,z2,z3,z4,z5,z6]),(0,[z1,z2,z1410,z4,z5,z6]),(0,[z1,z1411,z3,z4,z5,z6])],[(0,[z1,z1412,z3,z4,z5,z6]),(0,[z2,z3,z11,z780,z5,z6]),(0,[z2,z3,z4,z1413,z5,z6]),(0,[z2,z3,z115,z5,z202,z194])],[(0,[z2,z3,z11,z132,z5,z6]),(0,[z1,z25,z2,z221,z5,z6]),(0,[z1414,z2,z3,z4,z5,z6]),(0,[z112,z1,z172,z3,z4,z6])],[(0,[z8,z25,z2,z26,z5,z6]),(0,[z210,z2,z3,z4,z5,z6])],[(0,[z1,z2,z1415,z4,z5,z6]),(0,[z2,z1416,z3,z4,z5,z6]),(0,[z210,z36,z2,z3,z106,z6])],[(0,[z8,z2,z212,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z1417]),(0,[z8,z54,z2,z4,z5,z6]),(0,[z2,z1418,z3,z4,z5,z6]),(0,[z93,z1,z3,z4,z551,z5])],[(0,[z2,z3,z4,z5,z6,z450])]],
   [[(0,[z1,z2,z122,z212,z3,z4]),(0,[z173,z2,z608,z23,z5,z6]),(0,[z8,z1018,z2,z3,z4,z6]),(0,[z93,z266,z1,z3,z4,z19]),(0,[z329,z2,z3,z260,z4,z6])],[(0,[z344,z2,z3,z4,z5,z6]),(0,[z1,z2,z1419,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z388]),(0,[z93,z1,z2,z3,z612,z5]),(0,[z1,z1420,z2,z3,z4,z6]),(0,[z1,z25,z2,z87,z30,z5]),(0,[z1421,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z1422,z5,z6])],[(0,[z1,z2,z188,z87,z4,z5])],[(0,[z8,z2,z579,z3,z5,z6]),(0,[z1,z2,z4,z1423,z5,z6]),(0,[z1,z2,z3,z4,z1424,z6])],[(0,[z2,z3,z1425,z4,z5,z6]),(0,[z821,z2,z117,z3,z4,z6]),(0,[z1,z2,z3,z46,z668,z6]),(0,[z93,z1,z3,z4,z5,z630]),(0,[z490,z1,z36,z3,z4,z6]),(0,[z217,z179,z2,z3,z4,z6])],[(0,[z207,z8,z2,z3,z4,z6]),(0,[z266,z8,z3,z4,z6,z68]),(0,[z1,z1426,z3,z4,z5,z6]),(0,[z32,z1,z3,z313,z4,z5]),(0,[z282,z2,z3,z161,z5,z6]),(0,[z1,z2,z1427,z3,z4,z5]),(0,[z1,z27,z2,z3,z383,z5])],[(0,[z1,z370,z9,z2,z4,z6]),(0,[z1,z2,z42,z22,z3,z4]),(0,[z1428,z2,z3,z4,z5,z6]),(0,[z329,z2,z138,z3,z5,z6]),(0,[z2,z3,z87,z4,z430,z5]),(0,[z1,z1429,z2,z4,z5,z6])],[(0,[z1,z119,z2,z4,z6,z648]),(0,[z1089,z340,z2,z3,z5,z6])],[(0,[z31,z524,z2,z3,z5,z6]),(0,[z490,z8,z3,z4,z5,z6]),(0,[z3,z11,z4,z1311,z5,z6]),(1,[z2,z3,z4,z5,z934]),(0,[z1,z3,z985,z33,z5,z6]),(0,[z1,z1430,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1431,z5,z6]),(0,[z342,z1,z9,z2,z4,z5]),(0,[z1,z2,z1432,z3,z4,z6]),(0,[z1,z2,z3,z46,z98,z6]),(0,[z1,z50,z54,z2,z4,z5])],[(0,[z1433,z1,z2,z4,z5,z6]),(0,[z1434,z2,z3,z4,z5,z6]),(0,[z2,z1435,z3,z4,z5,z6]),(0,[z1,z2,z3,z67,z141,z5]),(0,[z344,z9,z2,z3,z4,z5]),(0,[z1,z2,z3,z115,z48,z5]),(0,[z2,z3,z4,z1436,z5,z6])],[(0,[z207,z39,z80,z3,z4,z6]),(0,[z219,z92,z2,z3,z5,z6]),(0,[z77,z3,z4,z139,z5,z6]),(0,[z452,z2,z23,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1437]),(0,[z35,z2,z3,z11,z4,z5]),(0,[z1,z129,z340,z2,z3,z5]),(0,[z1,z3,z4,z5,z6,z134]),(0,[z93,z1,z3,z4,z247,z6]),(0,[z1,z248,z3,z87,z4,z5])],[(0,[z1,z9,z2,z42,z4,z5]),(0,[z1,z2,z3,z4,z5,z1438]),(0,[z280,z129,z2,z3,z4,z5]),(0,[z1439,z2,z3,z4,z5,z6]),(0,[z1440,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z48,z6])],[(0,[z8,z25,z2,z88,z5,z6]),(0,[z1,z302,z2,z579,z3,z6]),(0,[z266,z1,z701,z3,z4,z6]),(0,[z1,z119,z2,z4,z6,z120]),(0,[z1,z2,z1441,z3,z4,z6]),(0,[z1,z2,z3,z383,z19,z5])],[(0,[z173,z413,z23,z4,z5,z6]),(0,[z1,z119,z2,z192,z4,z6])],[(0,[z1,z2,z444,z122,z3,z5]),(0,[z1,z2,z3,z4,z6,z1442]),(0,[z1,z25,z2,z288,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 488) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 488).take 500) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 988).take 398) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1386)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [488, 500, 398] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 96).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 96).take 109).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 205).take 108).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 313).take 99).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 412).take 100).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [96, 109, 108, 99, 100] = true :=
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

end PEqualNP.Outside.L_meta_91430

theorem PEqualNP.Outside.L_meta_91430 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3900737664 * 2 ^ 32 + 2826960896) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3900737664 * 2 ^ 32 + 2826960896) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_91430.solve