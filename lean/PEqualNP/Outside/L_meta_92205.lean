import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92205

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
  Nat.testBit (4008372928 * 2 ^ 32 + 3970476032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x010ac2be030b6b60#64 ++ 0x40085615f0185b5b#64 ++ 0xa31fc7fe071fffff#64 ++ 0xfd18fe3ff038ffff#64 : BitVec 256),
   (0x0c661986d878b8a8#64 ++ 0x086330cc36c3c5c5#64 ++ 0xdce6398ff9f8f8f6#64 ++ 0xfee731cc7fcfc7c7#64 : BitVec 256),
   (0xe0b82e0b7c1d1d04#64 ++ 0x1705c1705be0e8e8#64 ++ 0xe0f83e0ffe1f1f1b#64 ++ 0x5f07c1f07ff0f8f8#64 : BitVec 256),
   (0xf7003d502fa016c2#64 ++ 0x27b801ea817d00b6#64 ++ 0xff003ff03fe01fe3#64 ++ 0xeff801ff81ff00ff#64 : BitVec 256),
   (0x7bf5400037d6c001#64 ++ 0x03dfaa0001beb600#64 ++ 0xffffc0003fffe01c#64 ++ 0x77fffe0001ffff00#64 : BitVec 256),
   (0x7edfb7ed80000000#64 ++ 0xbbf6fdbf6c000000#64 ++ 0x7fffffffc0000000#64 ++ 0x7bfffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [14, 12]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000a82be00092b60 0x40005415f000495b 0x000007fe00001fe3 0x8800003ff00000ff

def z1 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0xa31fc7fe071fffff 0xfd18fe3ff038ffff

def z2 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z3 : W := mkw 0x7bffc2be37dfeb61 0x43dffe15f1beff5b 0xffffc7fe3fffffff 0xfffffe3ff1ffffff

def z4 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0x7fffffffc0000000 0x7bfffffffe000000

def z5 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z6 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z7 : W := mkw 0x7399e67903034340 0xf39ccf33c8181a1a 0x2319c67006070709 0x0118ce3380303838

def z8 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0xffffc0003fffe01c 0x77fffe0001ffff00

def z9 : W := mkw 0x002008025878b8a8 0x0001004012c3c5c5 0x8000000039f8f8f6 0x8400000001cfc7c7

def z10 : W := mkw 0x1e4791e480000000 0xa8f23c8f24000000 0x1f07c1f000000000 0x20f83e0f80000000

def z11 : W := mkw 0x6098260900000000 0x1304c13048000000 0x60f83e0fc0000000 0x5b07c1f07e000000

def z12 : W := mkw 0xe0002c002c001400 0x07000160016000a0 0xe0003e003e001f03 0x4f0001f001f000f8

def z13 : W := mkw 0xf7b83f5b7fbd1fc6 0x37bdc1fadbfde8fe 0xfff83fffffff1ffb 0xffffc1fffffff8ff

def z14 : W := mkw 0x00280a0a58191900 0x0001405052c0c8c8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z15 : W := mkw 0x0d6edbbedb7bfbe8 0x486b76ddf6dbdfdf 0xffffffffffffffff 0xffffffffffffffff

def z16 : W := mkw 0x08ffc2ae105fe921 0x4047fe157082ff49 0x00ffc00e001fe01c 0x1007fe007000ff00

def z17 : W := mkw 0x04021986c82838a8 0x082010cc364141c5 0x0000398fc00018e2 0x880001cc7e0000c7

def z18 : W := mkw 0x7391400027864001 0x039c8a00013c3200 0x2319c00006070008 0x0118ce0000303800

def z19 : W := mkw 0xf2b9ae6b7c1d1d04 0xb795cd735be0e8e8 0xe3f9fe7ffe1f1f1b 0x5f1fcff3fff0f8f8

def z20 : W := mkw 0x012acabe5b1b7b60 0x40095655f2d8dbdb 0xe3ffffffff1fffff 0xff1ffffffff8ffff

def z21 : W := mkw 0x0100400003024000 0x0008020000181200 0xa31fc000071fe01c 0x7518fe000038ff00

def z22 : W := mkw 0x0864000010508000 0x0043200000828400 0xdce6000039f8e014 0x76e7300001cfc700

def z23 : W := mkw 0x000ac2ae000b6920 0x4000561570005b49 0x001fc00e001fe01c 0x1000fe007000ff00

def z24 : W := mkw 0x0400190008201080 0x002000c800410084 0xdc00398039e018e2 0xeee001cc01cf00c7

def z25 : W := mkw 0xf3b82e0b7f9d1d04 0x179dc1705bfce8e8 0xfff83e0fffff1f1b 0x7fffc1f07ffff8f8

def z26 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0x5f0039f039e000e0 0xa2f801cf81cf0007

def z27 : W := mkw 0xf7917d502fa656c3 0x27bc8bea817d32b6 0xff19fff03fe71feb 0xeff8cfff81ff38ff

def z28 : W := mkw 0x0400354180000000 0xb82001aa0c000000 0x00003801c0000000 0x000001c00e000000

def z29 : W := mkw 0x00b0000150140004 0x100580000a80a000 0x00e00001c0000000 0x000700000e000000

def z30 : W := mkw 0x0100400027864001 0x00080200013c3200 0x0000000006070008 0x0000000000303800

def z31 : W := mkw 0x170019500ba012c2 0x20b800ca805d0096 0xdf0039f039e018e2 0xeef801cf81cf00c7

def z32 : W := mkw 0x0120400037d6c001 0x0009020001beb600 0x800000003fffe01c 0x0400000001ffff00

def z33 : W := mkw 0x040ab7ed80000000 0xb82055bf6c000000 0x00003fffc0000000 0x080001fffe000000

def z34 : W := mkw 0x08df82ad80000000 0x9846fc156c000000 0x00ffc00fc0000000 0x1007fe007e000000

def z35 : W := mkw 0x7600354000000000 0x23b001aa00000000 0x7f003ff000000000 0x6bf801ff80000000

def z36 : W := mkw 0xfff57d503ff6d6c3 0x27ffabea81ffb6b6 0xfffffff03fffffff 0xffffffff81ffffff

def z37 : W := mkw 0xfefd3f4bfc1d1d04 0xbff7e9fa5fe0e8e8 0xfcf83e0ffe1f1f1b 0x5fe7c1f07ff0f8f8

def z38 : W := mkw 0x7300400027824000 0x03980200013c1200 0xff1fc0003fffe01c 0x77f8fe0001ffff00

def z39 : W := mkw 0xe0b02c017c141404 0x170581600be0a0a0 0xe0e03e01fe001f03 0x4f0701f00ff000f8

def z40 : W := mkw 0x08f540001056c001 0x0047aa000082b600 0x00ffc000001fe01c 0x1007fe000000ff00

def z41 : W := mkw 0x04001900c8201088 0x082000c806410084 0x00003801c0000000 0x000001c00e000000

def z42 : W := mkw 0x7fdfb7fd83000240 0xbbfefdbfec180012 0xffffffffc7001fe3 0xfffffffffe3800ff

def z43 : W := mkw 0x0020080258181800 0x0001004012c0c0c0 0xc0e0380ff8181812 0x5e0701c07fc0c0c0

def z44 : W := mkw 0x802008027c1d1d04 0x0401004013e0e8e8 0x800000003e1f1f1b 0x0400000001f0f8f8

def z45 : W := mkw 0xfedfb7eda4050504 0xbff6fdbf6d202828 0x7fffffffc6070709 0x7bfffffffe303838

def z46 : W := mkw 0x08660086d058a828 0x084330043682c541 0xdce6000ff9f8e014 0x76e730007fcfc700

def z47 : W := mkw 0x170ad3fe03ab6be2 0x60b8569ff01d5b5f 0xbf1fc7fe07ffffff 0xfdf8fe3ff03fffff

def z48 : W := mkw 0x0000000000000000 0x0000000000000000 0x231fc00000000000 0x7118fe0000000000

def z49 : W := mkw 0x840abffe08293fe2 0x642055fff04149ff 0x00003ffe00001fe3 0x880001fff00000ff

def z50 : W := mkw 0x0c66118490508000 0x0863308c24828400 0xdce6398ff9f8e014 0x7ee731cc7fcfc700

def z51 : W := mkw 0x61bac2be371f6b60 0x430dd615f1b8fb5b 0xe3ffc7fe3f1fffff 0xff1ffe3ff1f8ffff

def z52 : W := mkw 0x7af5000034d48001 0x03d7a80001a6a400 0xdce6000039f8e014 0x76e7300001cfc700

def z53 : W := mkw 0x970019502fa016c2 0x24b800ca817d00b6 0x9f0001f03fe01fe3 0xa4f8000f81ff00ff

def z54 : W := mkw 0x609aa6ad00000000 0x1304d53568000000 0x63ffffffc0000000 0x7b1ffffffe000000

def z55 : W := mkw 0xe1baeebf7f1f7f64 0x570dd775fbf8fbfb 0xe3ffffffff1fffff 0xff1ffffffff8ffff

def z56 : W := mkw 0xfbf5645037d6c643 0x27dfab2281beb632 0xffffc6703fffe71d 0x77fffe3381ffff38

def z57 : W := mkw 0x050af7ff830b6b60 0xf82857bffc185b5b 0xa31fffffc71fffff 0xfd18fffffe38ffff

def z58 : W := mkw 0x8c6e3f8fd879bdac 0x1c6371fc7ec3cded 0xdce63f8ff9f8fff7 0xfee731fc7fcfc7ff

def z59 : W := mkw 0x0002008600082820 0x0000100430004141 0x8006018e0118f8f6 0xfc00300c7008c7c7

def z60 : W := mkw 0x096440001352c000 0x004b2200009a9600 0xffffc0003fffe01c 0x77fffe0001ffff00

def z61 : W := mkw 0xe0b02c017c141404 0x170581600be0a0a0 0xe0f83801fe1f0018 0x5707c1c00ff0f800

def z62 : W := mkw 0x7ad5000000000000 0x03d6a80000000000 0x7fffc00000000000 0x73fffe0000000000

def z63 : W := mkw 0x0d46d1b48362e2e8 0x486a368da41b1717 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z64 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0x40e03e0ff8001f03 0x0a0701f07fc000f8

def z65 : W := mkw 0x7300001027800240 0x03980000813c0012 0xff0007f03fe01fe3 0xeff8003f81ff00ff

def z66 : W := mkw 0x61b0400037164000 0x030d820001b8b200 0xe3ffc0003f1fe01c 0x771ffe0001f8ff00

def z67 : W := mkw 0x050adbbecb2b7be8 0x482856ddf6595bdf 0xa31fffffc71fffff 0xfd18fffffe38ffff

def z68 : W := mkw 0xf30ae6fe278b6f62 0x67985737f13c5b7b 0xa31fc7fe071fffff 0xfd18fe3ff038ffff

def z69 : W := mkw 0xfbf548103ff6d6c3 0x07dfaa4081ffb6b6 0xffffc0003fffffff 0xf7fffe0001ffffff

def z70 : W := mkw 0x84083f5b48291fc6 0x342041fada4148fe 0x00003fffc0001fe3 0x880001fffe0000ff

def z71 : W := mkw 0x0008020a00090900 0x0000401050004848 0xa018060e061f1f1b 0x5d00c0307030f8f8

def z72 : W := mkw 0x04021184802020a8 0x0820108c24010105 0x00000180000000e0 0x8000000c00000007

def z73 : W := mkw 0x000a82be00092b60 0x40005415f000495b 0x231fc7fe00001fe3 0xf918fe3ff00000ff

def z74 : W := mkw 0x7effbfefd878b8a8 0xbbf7fdff7ec3c5c5 0xfffffffff9f8f8f6 0xffffffffffcfc7c7

def z75 : W := mkw 0x000000000060a0a8 0x0000000000030505 0x0000000001e0e0e4 0x80000000000f0707

def z76 : W := mkw 0x7bdfc2be030b6b60 0x43defe15f0185b5b 0xffffc7fe071fffff 0xfffffe3ff038ffff

def z77 : W := mkw 0x1b45400003c2c001 0x00da2a00001e1600 0x1f07c00001e0e004 0x20f83e00000f0700

def z78 : W := mkw 0x80082e0b48091d04 0x140041705a4048e8 0x00003e0fc0001f03 0x080001f07e0000f8

def z79 : W := mkw 0x0100001003000240 0x0008000080180012 0xa30007f007001fe3 0xed18003f803800ff

def z80 : W := mkw 0x7ff75986fffef8a9 0x0bffbacc37fff7c5 0xfffff98ffffff8fe 0xffffffcc7fffffc7

def z81 : W := mkw 0x0c4611848060a0a8 0x0862308c24030505 0x1c06018001e0e0e4 0xa0e0300c000f0707

def z82 : W := mkw 0xe098260924050504 0x1704c13049202828 0x2018060006070709 0x0100c03000303838

def z83 : W := mkw 0x08d5000000000000 0x0046a80000000000 0x00ffc00000000000 0x1007fe0000000000

def z84 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0x00e6398fc018f8f6 0x980731cc7e00c7c7

def z85 : W := mkw 0xf399a67927800642 0xb79ccd33c93c0032 0x2319c67006000701 0x0118ce3380300038

def z86 : W := mkw 0x810008102fa016c2 0x04080040817d00b6 0x800000003fe01fe3 0x8400000001ff00ff

def z87 : W := mkw 0x00b8020b501d0904 0x1005c0105a80e848 0x00f8000fc01f0018 0x1007c0007e00f800

def z88 : W := mkw 0x1700115003a002c2 0x20b8008a801d0016 0x1f0001f001e000e0 0xa0f8000f800f0007

def z89 : W := mkw 0xfff57d403ff6d483 0x27ffabea01ffb6a4 0xfffff8003fffe01c 0x77ffffc001ffff00

def z90 : W := mkw 0xfedfbfedaca01482 0xbff6fdff6d6500a4 0x7ffffffff8e00000 0x7bffffffffc70000

def z91 : W := mkw 0x7299a66900000000 0xb394cd3348000000 0x2319c67000000000 0x0118ce3380000000

def z92 : W := mkw 0xff663dd6fff8beea 0x2ffb31eeb7ffc5f7 0xffe63ffffff8fff7 0xffff31ffffffc7ff

def z93 : W := mkw 0x0008020b40090904 0x100040105a004848 0x0000000fc0000000 0x000000007e000000

def z94 : W := mkw 0x8d661996fff8beea 0x0c6b30ccb7ffc5f7 0xdce6398ffff8fff7 0xfee731cc7fffc7ff

def z95 : W := mkw 0x1a45000000c08001 0x00d2280000060400 0x1c00000000e00000 0x00e0000000070000

def z96 : W := mkw 0x7bd5400003024000 0x03deaa0000181200 0xffffc000071fe01c 0x77fffe000038ff00

def z97 : W := mkw 0x0102c0b403026260 0x40081605a0181313 0x0307c1f00100e0e4 0xa0183e0f80080707

def z98 : W := mkw 0xe0b02c017c141404 0x170581600be0a0a0 0x40e03801f8000000 0x020701c00fc00000

def z99 : W := mkw 0x802008027c1d1d04 0x0401004013e0e8e8 0xc0e0380ffe1f1f1b 0x5e0701c07ff0f8f8

def z100 : W := mkw 0x7ed735c580000000 0xbbf6b9ae2c000000 0x5ce6398fc0000000 0x7ae731cc7e000000

def z101 : W := mkw 0x0108c23803034340 0x40084611c0181a1a 0x2319c67006070709 0x0118ce3380303838

def z102 : W := mkw 0x0c641900d8709088 0x086320c806c38484 0x5ce03801f8e00000 0x02e701c00fc70000

def z103 : W := mkw 0x0c6e9baed878b8a8 0x086374dd76c3c5c5 0xfffffffff9f8f8f6 0xffffffffffcfc7c7

def z104 : W := mkw 0x0000000000000000 0x0000000000000000 0x230007f000000000 0x6918003f80000000

def z105 : W := mkw 0x01004012030b6b60 0x4008020090185b5b 0x80000000071fffff 0x840000000038ffff

def z106 : W := mkw 0x7ed5354180000000 0xbbf6a9aa0c000000 0x5ce03801c0000000 0x02e701c00e000000

def z107 : W := mkw 0xf70afffe2fab7fe2 0x67b857fff17d5bff 0xff1ffffe3fffffff 0xfff8fffff1ffffff

def z108 : W := mkw 0x7edff7ef800b6920 0xfbf6ffbf7c005b49 0x7fffffffc01fe01c 0x7bfffffffe00ff00

def z109 : W := mkw 0x012acabe5b7bfbe8 0x40095655f2dbdfdf 0xa31fc7fe3fffffff 0xfd18fe3ff1ffffff

def z110 : W := mkw 0x7ff75184b7d6c001 0x0bffba8c25beb600 0xfffff98fffffe01c 0x7fffffcc7fffff00

def z111 : W := mkw 0xffdfffffafab7fe2 0xfffefffffd7d5bff 0xffffffffffffffff 0xffffffffffffffff

def z112 : W := mkw 0x80002c0008001400 0x04000160004000a0 0x00003e0000001f03 0x080001f0000000f8

def z113 : W := mkw 0x7efff7ed9056c001 0xbbf7ffbf6c82b600 0x7fffffffc01fe01c 0x7bfffffffe00ff00

def z114 : W := mkw 0xfef53d403cf49483 0x27f7a9ea01e7a4a4 0x5ce0380038e00000 0x02e701c001c70000

def z115 : W := mkw 0xfeffbfeffc1d1d04 0xbff7fdff7fe0e8e8 0xfffffffffe1f1f1b 0x7ffffffffff0f8f8

def z116 : W := mkw 0x0100001003000240 0x0008000080180012 0x8000000007001fe3 0x84000000003800ff

def z117 : W := mkw 0x0844000000000000 0x0042200000000000 0x5ce6000000000000 0x72e7300000000000

def z118 : W := mkw 0x08660086d058a828 0x084330043682c541 0x00e6000fc018e014 0x100730007e00c700

def z119 : W := mkw 0x84003d50082016c2 0x242001ea804100b6 0x00003ff000001fe3 0x880001ff800000ff

def z120 : W := mkw 0x7af5000034140000 0x03d7a80001a0a000 0xffffc0003e1f0018 0x77fffe0001f0f800

def z121 : W := mkw 0x000a82ac00000000 0x0000541560000000 0x231fc7fe00000000 0x7918fe3ff0000000

def z122 : W := mkw 0x0c46118480000000 0x0862308c24000000 0x5ce6398fc0000000 0x7ae731cc7e000000

def z123 : W := mkw 0xecfe3f8ffc7dbdac 0x1f67f1fc7fe3eded 0xfcfe3f8fffffffff 0xffe7f1fc7fffffff

def z124 : W := mkw 0xf300245027800642 0x27980122813c0032 0x2300067006000701 0x0118003380300038

def z125 : W := mkw 0x1a45000000000000 0x00d2280000000000 0x1f07c00000000000 0x20f83e0000000000

def z126 : W := mkw 0x1600114000000000 0x20b0008a00000000 0x1f0001f000000000 0x20f8000f80000000

def z127 : W := mkw 0xe4003d502c2016c2 0x272001ea816100b6 0xe0003ff03e001fe3 0xcf0001ff81f000ff

def z128 : W := mkw 0x60b82e0b58181800 0x1305c1705ac0c0c0 0xe0f83e0ff8181812 0x5f07c1f07fc0c0c0

def z129 : W := mkw 0x7bd5400027c6c001 0x03deaa00013e3600 0x3f1fc00007e7e00c 0x21f8fe00003f3f00

def z130 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0x9c06018039f8f8f6 0xa4e0300c01cfc7c7

def z131 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z132 : W := mkw 0x7ef73dc7d878b8a8 0xbbf7b9ee3ec3c5c5 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z133 : W := mkw 0x010ac2bc03036360 0x40085615e0181b1b 0x231fc7f00707e7ed 0xa118fe3f80383f3f

def z134 : W := mkw 0x812048103ff6d6c3 0x0409024081ffb6b6 0x800000003fffffff 0x8400000001ffffff

def z135 : W := mkw 0x60b8020b741d0904 0x1305c0105ba0e848 0xe0f8000ffe1f0018 0x5707c0007ff0f800

def z136 : W := mkw 0xf6003d402ca01482 0x27b001ea016500a4 0xfc003e003ee01f03 0x4fe001f001f700f8

def z137 : W := mkw 0xfff77dd6fffefeeb 0x2fffbbeeb7fff7f7 0xffffffffffffffff 0xffffffffffffffff

def z138 : W := mkw 0xf700355027a006c2 0x27b801aa813d0036 0x3f0007f007e007e1 0xa1f8003f803f003f

def z139 : W := mkw 0xe098260924050504 0x1704c13049202828 0x60f83e0fc6070709 0x5b07c1f07e303838

def z140 : W := mkw 0x0000080008201080 0x0000004000410084 0x8000000039e018e2 0x8400000001cf00c7

def z141 : W := mkw 0x8c663dd6d878beea 0x2c6331eeb6c3c5f7 0xdce63ffff9f8fff7 0xfee731ffffcfc7ff

def z142 : W := mkw 0x6090000000000000 0x0304800000000000 0x60f8000000000000 0x5307c00000000000

def z143 : W := mkw 0x0100000027800000 0x00080000013c0000 0x800000003fe00000 0x0400000001ff0000

def z144 : W := mkw 0x60b0000034140000 0x0305800001a0a000 0xe0f800003e1f0018 0x5707c00001f0f800

def z145 : W := mkw 0xfbfd6e0b7fdfdd05 0x17dfeb705bfefee8 0xfffffe0fffffff1f 0x7ffffff07ffffff8

def z146 : W := mkw 0x1f6619d6dbf8baea 0x28fb30ceb6dfc5d7 0xdfe639fff9f8f8f6 0xfeff31cfffcfc7c7

def z147 : W := mkw 0xf7007d522fab7fe2 0x67b803ea917d5bff 0xff003ff03fffffff 0xeff801ff81ffffff

def z148 : W := mkw 0xe0ba2e8f7c1d3d24 0x1705d1747be0e9e9 0xe0fe3f8fff1fffff 0xff07f1fc7ff8ffff

def z149 : W := mkw 0x85003d500b2016c2 0x242801ea805900b6 0xa3003ff007001fe3 0xed1801ff803800ff

def z150 : W := mkw 0x7ef71986d878b8a8 0x0bf7b8cc36c3c5c5 0xfffff98ff9f8f8f6 0xffffffcc7fcfc7c7

def z151 : W := mkw 0x7edfb7ef80082820 0xbbf6fdbf7c004141 0xffffffffc118f8f6 0xfffffffffe08c7c7

def z152 : W := mkw 0xe0baaeaf7c1d1d04 0x1705d5757be0e8e8 0xe3fffffffe1f1f1b 0x7f1ffffffff0f8f8

def z153 : W := mkw 0x1e4791e48060a0a8 0xa8f23c8f24030505 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z154 : W := mkw 0xf6003d402ca01482 0x27b001ea016500a4 0x5c00380038e00000 0x02e001c001c70000

def z155 : W := mkw 0x0020000034140000 0x0001000001a0a000 0x800000003e1f0018 0x0400000001f0f800

def z156 : W := mkw 0xffffbfffffbd1fc6 0xbffffdfffffde8fe 0xffffffffffff1ffb 0xfffffffffffff8ff

def z157 : W := mkw 0x7698374900000000 0x33b4c1ba48000000 0x7ff83fffc0000000 0x7bffc1fffe000000

def z158 : W := mkw 0x1e45114080000000 0xa8f2288a04000000 0x1c00000000000000 0x00e0000000000000

def z159 : W := mkw 0xffd53d51afa016c2 0xbffea9ea8d7d00b6 0xffe03ff1ffe01fe3 0xefff01ff8fff00ff

def z160 : W := mkw 0xfeffbfeffc7dbdac 0xbff7fdff7fe3eded 0xffffffffffffffff 0xffffffffffffffff

def z161 : W := mkw 0x7320400037d6c001 0x0399020001beb600 0xff0000003fffe01c 0x67f8000001ffff00

def z162 : W := mkw 0x0100401003024240 0x0008020080181212 0xa31fc7f0071fffff 0xfd18fe3f8038ffff

def z163 : W := mkw 0x7300000027800000 0x03980000013c0000 0xff0000003fe00000 0x67f8000001ff0000

def z164 : W := mkw 0x012048125b7bfbe8 0x4009024092dbdfdf 0x800000003fffffff 0x8400000001ffffff

def z165 : W := mkw 0xe090240124040404 0x1704812009202020 0x0000000000000000 0x0000000000000000

def z166 : W := mkw 0x0000000000000000 0x0000000000000000 0xdc00000039e00000 0x66e0000001cf0000

def z167 : W := mkw 0x00b80a0b581d1904 0x1005c0505ac0e8c8 0xc0f8380ff81f181a 0x5e07c1c07fc0f8c0

def z168 : W := mkw 0x7700354027800000 0x23b801aa013c0000 0xff003ff03fe00000 0x6ff801ff81ff0000

def z169 : W := mkw 0xffdfbffdafa016c2 0xbffefdffed7d00b6 0xffffffffffe01fe3 0xffffffffffff00ff

def z170 : W := mkw 0x7291244100000000 0xb394892208000000 0x0000000000000000 0x0000000000000000

def z171 : W := mkw 0x7af5000034d48001 0x03d7a80001a6a400 0x5ce0000038e00000 0x02e7000001c70000

def z172 : W := mkw 0x0c461986c82838a8 0x086230cc364141c5 0x5ce6398fc00018e2 0xfae731cc7e0000c7

def z173 : W := mkw 0x0c6edbaed87bf9a8 0x486376dd76c3dfcd 0xdcfff98ff9fff8fe 0xfee7ffcc7fcfffc7

def z174 : W := mkw 0x730ac2be278b6b60 0x43985615f13c5b5b 0xff1fc7fe3fffffff 0xfff8fe3ff1ffffff

def z175 : W := mkw 0x1f4791f483a002c2 0xa8fa3c8fa41d0016 0x1f07c1f001e000e0 0xa0f83e0f800f0007

def z176 : W := mkw 0x000ac2ae000b6920 0x4000561570005b49 0xa01fc60e061fff1f 0x5d00fe307030fff8

def z177 : W := mkw 0x08ff82afd058a828 0x9847fc157e82c541 0x00ffc00fc018e014 0x1007fe007e00c700

def z178 : W := mkw 0xfaf52c017cd49405 0x17d7a9600be6a4a0 0x5ce03801f8e00000 0x02e701c00fc70000

def z179 : W := mkw 0x80b80a0b7c1d1d04 0x1405c0505be0e8e8 0x80f8000ffe1f1f1b 0x1407c0007ff0f8f8

def z180 : W := mkw 0x08640000d0508008 0x0843200006828400 0x00e00001c0000000 0x000700000e000000

def z181 : W := mkw 0x60b008027c1c1800 0x0305804013e0e0c0 0xe0f8380ffe1f181a 0x5f07c1c07ff0f8c0

def z182 : W := mkw 0x0100001003000240 0x0008000080180012 0x2300067006000701 0x0118003380300038

def z183 : W := mkw 0x0091400000064001 0x00048a0000003200 0x0019c00000070008 0x0000ce0000003800

def z184 : W := mkw 0x802008027c7dbdac 0x0401004013e3eded 0x800000003fffffff 0x8400000001ffffff

def z185 : W := mkw 0x0108c23a030b4b40 0x40084611d0185a5a 0xa319c67e061f1f1b 0x5d18ce33f030f8f8

def z186 : W := mkw 0x7b64000037d08000 0x03db200001be8400 0xffe600003ff8e014 0x77ff300001ffc700

def z187 : W := mkw 0xff6efffefffbffea 0x6ffb77fff7ffdfff 0xffffffffffffffff 0xffffffffffffffff

def z188 : W := mkw 0x0c44110080000000 0x0862208804000000 0x5ce03801c0000000 0x02e701c00e000000

def z189 : W := mkw 0xe19ae6bf270f6f64 0x570cd735f9387b7b 0xa31fc7fe071fffff 0xfd18fe3ff038ffff

def z190 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0x3f1fc7f000000000 0x21f8fe3f80000000

def z191 : W := mkw 0x00200002501d0904 0x000100001280e848 0x00000000001f0018 0x000000000000f800

def z192 : W := mkw 0x0000000200080800 0x0000000010004040 0x8000000e00181812 0x5c0000007000c0c0

def z193 : W := mkw 0xf6003d502ca016c2 0x27b001ea816500b6 0x5c003ff038e01fe3 0x8ae001ff81c700ff

def z194 : W := mkw 0xff47bdf4afa016c2 0xaffa3defa57d00b6 0xff07fff03fe01fe3 0xeff83fff81ff00ff

def z195 : W := mkw 0x096ec2bed35beb68 0x484b7615f69adf5b 0xa3ffc7ffc71fffff 0xfd1ffe3ffe38ffff

def z196 : W := mkw 0x7e663dc6d878b8a8 0x2bf331ee36c3c5c5 0xffe63ffff9f8f8f6 0xffff31ffffcfc7c7

def z197 : W := mkw 0x6098260b00090900 0x1304c13058004848 0xe0f83e0fc61f1f1b 0x5f07c1f07e30f8f8

def z198 : W := mkw 0xf6003d402c001400 0x27b001ea016000a0 0xff003ff03e001f03 0x6ff801ff81f000f8

def z199 : W := mkw 0x08660886d878b8a8 0x0843304436c3c5c5 0x80e6000ff9f8f8f6 0x940730007fcfc7c7

def z200 : W := mkw 0x729ba6ed00000000 0xb394dd3768000000 0x231fc7fe00000000 0x7918fe3ff0000000

def z201 : W := mkw 0x1702d1f403a262e2 0x60b8168fa01d1317 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z202 : W := mkw 0x739bc2be278f6b61 0x439cde15f13c7b5b 0xa31fc7fe071fffff 0xfd18fe3ff038ffff

def z203 : W := mkw 0x7200244000000000 0x2390012200000000 0x2300067000000000 0x0118003380000000

def z204 : W := mkw 0x040ab7ed80000000 0xb82055bf6c000000 0x231fffffc0000000 0x7918fffffe000000

def z205 : W := mkw 0x040a9bbec8293be8 0x482054ddf64149df 0x00003fffc0001fe3 0x880001fffe0000ff

def z206 : W := mkw 0x0000000200090900 0x0000000010004848 0x80000000061f1f1b 0x040000000030f8f8

def z207 : W := mkw 0x7bf74086f7dee829 0x0bdfba0437bef741 0xffffc00fffffe01c 0x77fffe007fffff00

def z208 : W := mkw 0xe0b02c037c1c1c04 0x170581601be0e0e0 0xc0e0380ff8181812 0x5e0701c07fc0c0c0

def z209 : W := mkw 0xf7007d502fa256c2 0x27b803ea817d12b6 0xff1ffff03fffffff 0xfff8ffff81ffffff

def z210 : W := mkw 0x0c461986c868b8a8 0x086230cc364345c5 0x1c06398fc1e0f8e6 0xa8e031cc7e0f07c7

def z211 : W := mkw 0x7391400027864001 0x039c8a00013c3200 0xa31fc000071fe01c 0x7518fe000038ff00

def z212 : W := mkw 0x800008002ca01482 0x04000040016500a4 0x0000000038e00000 0x0000000001c70000

def z213 : W := mkw 0x0400354000000000 0x202001aa00000000 0x00003ff000000000 0x080001ff80000000

def z214 : W := mkw 0xfeffbfedfc141404 0xbff7fdff6fe0a0a0 0x7ffffffff8000000 0x7bffffffffc00000

def z215 : W := mkw 0x7bf5401037d6c241 0x03dfaa0081beb612 0xffffc7f03fffffff 0xfffffe3f81ffffff

def z216 : W := mkw 0x8c661986fc7dbdac 0x0c6330cc37e3eded 0xdce6398fffffffff 0xfee731cc7fffffff

def z217 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0x801fc00e071fffff 0x9400fe007038ffff

def z218 : W := mkw 0xf708ff782fa357c2 0x67b847fbc17d1abe 0xff19fff03fe71feb 0xeff8cfff81ff38ff

def z219 : W := mkw 0xecfc3f0bfc7d9d8c 0x1f67e1f85fe3ecec 0xfcf83e0ffeff1f1b 0x5fe7c1f07ff7f8f8

def z220 : W := mkw 0x812048127f1f7f64 0x4409024093f8fbfb 0x800000003f1fffff 0x8400000001f8ffff

def z221 : W := mkw 0x1301400003824001 0x00980a00001c1200 0x0301c00000000000 0x00180e0000000000

def z222 : W := mkw 0xf7983f592fa517c6 0x37bcc1fac97d28be 0xff183ff03fe71feb 0xeff8c1ff81ff38ff

def z223 : W := mkw 0x7fdff7ed83c2c001 0xbbfeffbf6c1e1600 0x7fffffffc1e0e004 0x7bfffffffe0f0700

def z224 : W := mkw 0x7ed7118480000000 0x0bf6b88c24000000 0x7ffff98fc0000000 0x7bffffcc7e000000

def z225 : W := mkw 0xff643d50fff096ca 0x2ffb21ea87ff84b6 0xffe03ff1ffe01fe3 0xefff01ff8fff00ff

def z226 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0x7f003e703ee00701 0x03f801f381f70038

def z227 : W := mkw 0x04001150002002c2 0x2020008a80010016 0x000001f0000000e0 0x8000000f80000007

def z228 : W := mkw 0x800008002c001400 0x04000040016000a0 0x800000003e001f03 0x0400000001f000f8

def z229 : W := mkw 0x7fdff7ff830b6b60 0xfbfeffbffc185b5b 0xffffffffc71fffff 0xfffffffffe38ffff

def z230 : W := mkw 0x7bf7c0b437d6e261 0x43dfbe05a1beb713 0xffffc1f03fffe0fc 0xf7fffe0f81ffff07

def z231 : W := mkw 0x7ef51900fcf49089 0x0bf7a8c807e7a484 0x5ce03801f8e00000 0x02e701c00fc70000

def z232 : W := mkw 0xff463dd4afa016c2 0x2ffa31eea57d00b6 0xffe63fffffe01fe3 0xffff31ffffff00ff

def z233 : W := mkw 0x80282e0b7c1d1d04 0x140141705be0e8e8 0x80003e0ffe1f1f1b 0x0c0001f07ff0f8f8

def z234 : W := mkw 0xf391645027864643 0x279c8b22813c3232 0x2319c67006070709 0x0118ce3380303838

def z235 : W := mkw 0x0002008600082820 0x0000100430004141 0x0000018e000018e2 0x8800000c700000c7

def z236 : W := mkw 0x7edfb7ef80090900 0xbbf6fdbf7c004848 0xffffffffc61f1f1b 0x7ffffffffe30f8f8

def z237 : W := mkw 0xe4b83f5b7c3d1fc6 0x3725c1fadbe1e8fe 0xe0f83ffffe1f1ffb 0xdf07c1fffff0f8ff

def z238 : W := mkw 0x7ff55900fff6d089 0x0bffaac807ffb684 0xfffff801ffffe01c 0x77ffffc00fffff00

def z239 : W := mkw 0x0120400037d6c001 0x0009020001beb600 0xa31fc0003fffe01c 0x7518fe0001ffff00

def z240 : W := mkw 0x7bf548027fded801 0x03dfaa4013fef6c0 0xfffff80ffffff81e 0x7fffffc07fffffc0

def z241 : W := mkw 0xf3b96e0b7f9f5d05 0x179dcb705bfcfae8 0xe3f9fe0ffe1f1f1b 0x5f1fcff07ff0f8f8

def z242 : W := mkw 0x1201806000000000 0xa0900c0300000000 0x0301c07000000000 0x00180e0380000000

def z243 : W := mkw 0x0102009603082a60 0x00081004b0184153 0xa30607fe0718fff7 0xfd18303ff038c7ff

def z244 : W := mkw 0x7600354000000000 0x23b001aa00000000 0x5c00380000000000 0x02e001c000000000

def z245 : W := mkw 0xe1b86e0b7fdfdd05 0x170dc3705bfefee8 0xe0f83e0fffffff1f 0x5f07c1f07ffffff8

def z246 : W := mkw 0x7af5400034d6c001 0x03d7aa0001a6b600 0x5cffc00038ffe01c 0x12e7fe0001c7ff00

def z247 : W := mkw 0xf6b83f4b7cbd1d86 0x37b5c1fa5be5e8ec 0xfcf83e0ffeff1f1b 0x5fe7c1f07ff7f8f8

def z248 : W := mkw 0x0002c0a400026020 0x4000160520001301 0x0007c0000000e004 0x00003e0000000700

def z249 : W := mkw 0x6000000024000000 0x0300000001200000 0xe00000003e000000 0x4700000001f00000

def z250 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0x5ce6380ff8f8e014 0x12e731c07fc7c700

def z251 : W := mkw 0x812008127ff8beea 0x0409004093ffc5f7 0x800000003ff8fff7 0x8400000001ffc7ff

def z252 : W := mkw 0x61b0400037d6c001 0x030d820001beb600 0xe0f800003fffe01c 0x5707c00001ffff00

def z253 : W := mkw 0x0008020a00090900 0x0000401050004848 0x0000060e00001f03 0x08000030700000f8

def z254 : W := mkw 0xf700355027800642 0x27b801aa813c0032 0x7f003ff006000701 0x6bf801ff80300038

def z255 : W := mkw 0x0100c03003024240 0x4008060180181212 0x0301c07000000000 0x00180e0380000000

def z256 : W := mkw 0x0c64190018709080 0x006320c800c38484 0xdce6398039f8f8f6 0xfee731cc01cfc7c7

def z257 : W := mkw 0x0000000000000000 0x0000000000000000 0xa000060006001f03 0x4d000030003000f8

def z258 : W := mkw 0x6cf61986fc7cb8a8 0x0b67b0cc37e3e5c5 0xfcfe398ffffff8fe 0xffe7f1cc7fffffc7

def z259 : W := mkw 0x7700115027a002c2 0x23b8008a813d0016 0xff0001f03fe000e0 0xe7f8000f81ff0007

def z260 : W := mkw 0x000a82ac00000000 0x0000541560000000 0x000007fe00000000 0x0800003ff0000000

def z261 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0x231fc67e061fe71d 0x1118fe33f030ff38

def z262 : W := mkw 0xf7023dd6efa83eea 0x2fb811eeb77d41f7 0xff003fffffe01fe3 0xeff801ffffff00ff

def z263 : W := mkw 0xfbfd660937d7c505 0x17dfeb3049bebe28 0xffffc6003fffe71d 0x77fffe3001ffff38

def z264 : W := mkw 0x0402118480000000 0x0820108c24000000 0x0000398fc0000000 0x080001cc7e000000

def z265 : W := mkw 0x7299a66900000000 0xb394cd3348000000 0x63f9fe7fc0000000 0x5b1fcff3fe000000

def z266 : W := mkw 0x0400110000200080 0x0020008800010004 0x1c00018001e000e0 0xa0e0000c000f0007

def z267 : W := mkw 0x0002008600082820 0x0000100430004141 0x0006000e0018e014 0x100030007000c700

def z268 : W := mkw 0x810acabe2fab7fe2 0x44085655f17d5bff 0xa31fc7fe3fffffff 0xfd18fe3ff1ffffff

def z269 : W := mkw 0x0022088658183820 0x0001104432c0c1c1 0xc0e6398ff918f8f6 0xfe0731cc7fc8c7c7

def z270 : W := mkw 0x7699b76900000000 0xb3b4cdbb48000000 0x7f19fff000000000 0x6bf8cfff80000000

def z271 : W := mkw 0x0400190008201080 0x002000c800410084 0x5c00380038e00000 0x02e001c001c70000

def z272 : W := mkw 0x01024086030a6820 0x0008120430185341 0xa31fc18e071ff8fe 0xfd18fe0c7038ffc7

def z273 : W := mkw 0xfafd2e0b7cdd9d05 0x17d7e9705be6ece8 0xfcf83e0ffeff1f1b 0x5fe7c1f07ff7f8f8

def z274 : W := mkw 0x7af5000034d48001 0x03d7a80001a6a400 0xfcf800003eff0018 0x57e7c00001f7f800

def z275 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0x40f8380ff81f0018 0x1207c1c07fc0f800

def z276 : W := mkw 0x812048027fdfdd05 0x0409024013fefee8 0x800000003fffff1f 0x0400000001fffff8

def z277 : W := mkw 0x7effb7edb4d48001 0xbbf7fdbf6da6a400 0x7ffffffff8e00000 0x7bffffffffc70000

def z278 : W := mkw 0x0d661996db78bae8 0x086b30ccb6dbc5d7 0xffe63ffffff8fff7 0xffff31ffffffc7ff

def z279 : W := mkw 0xe098260b240d0d04 0x1704c13059206868 0xa018060e061f1f1b 0x5d00c0307030f8f8

def z280 : W := mkw 0x7edfb7ed8060a0a8 0xbbf6fdbf6c030505 0x7fffffffc1e0e0e4 0xfbfffffffe0f0707

def z281 : W := mkw 0x1f47d1e483c2c001 0xa8fa3e8f241e1600 0x1f07c1f001e0e004 0x20f83e0f800f0700

def z282 : W := mkw 0xf7207d503ff6d6c3 0x27b903ea81ffb6b6 0xff003ff03fffffff 0xeff801ff81ffffff

def z283 : W := mkw 0x08d5000180000000 0x9846a8000c000000 0x00e00001c0000000 0x000700000e000000

def z284 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0x5fe7c00039e0e004 0x22ff3e0001cf0700

def z285 : W := mkw 0x7ed5354180000000 0xbbf6a9aa0c000000 0x7fe03ff1c0000000 0x6bff01ff8e000000

def z286 : W := mkw 0x8008260900010504 0x1400413048000828 0x0000060000000701 0x0000003000000038

def z287 : W := mkw 0xf3002c502fa016c2 0x27980162817d00b6 0xa30006703fe01fe3 0x8518003381ff00ff

def z288 : W := mkw 0x050adbbe0b2b7be0 0x402856ddf0595bdf 0xff1ffffe3fffffff 0xfff8fffff1ffffff

def z289 : W := mkw 0xfbf56c003fd6d401 0x07dfab6001feb6a0 0xfffffe003fffff1f 0x7ffffff001fffff8

def z290 : W := mkw 0x0cdf93ad80000000 0x9866fc9d6c000000 0x5cfff98fc0000000 0x7ae7ffcc7e000000

def z291 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0x5cfff80fc0000000 0x12e7ffc07e000000

def z292 : W := mkw 0x1f47518483e2e0a9 0x08fa3a8c241f1705 0x1f07c18001e0e0e4 0xa0f83e0c000f0707

def z293 : W := mkw 0x0108420a030b4900 0x0008421050185a48 0xa31fc60e071fff1f 0x7d18fe307038fff8

def z294 : W := mkw 0x7eddb76980000000 0xbbf6edbb4c000000 0x7ff9fe71c0000000 0x03ffcff38e000000

def z295 : W := mkw 0x7fffdbbefffffbe9 0x4bfffeddf7ffffdf 0xffffffffffffffff 0xffffffffffffffff

def z296 : W := mkw 0x084600848040a028 0x0842300424020501 0x000600000000e004 0x0000300000000700

def z297 : W := mkw 0x0c4611848060a0a8 0x0862308c24030505 0x5ce6398fc1e0e0e4 0xfae731cc7e0f0707

def z298 : W := mkw 0x810048122fab7fe2 0x44080240917d5bff 0x800000003fffffff 0x8400000001ffffff

def z299 : W := mkw 0xf6b83f4b7c1d1d04 0x37b5c1fa5be0e8e8 0xfff83ffffe1f1f1b 0x7fffc1fffff0f8f8

def z300 : W := mkw 0x09dfc2bf830b6b60 0xd84efe15fc185b5b 0xa3ffc7ffc71fffff 0xfd1ffe3ffe38ffff

def z301 : W := mkw 0x0c4e93ac80000000 0x0862749d64000000 0x7fffffffc0000000 0x7bfffffffe000000

def z302 : W := mkw 0x010ac2ac03024000 0x0008561560181200 0xa31fc7fe071fe01c 0x7d18fe3ff038ff00

def z303 : W := mkw 0xe0b02c037c1d1d04 0x170581601be0e8e8 0xc0e03801fe1f1f1b 0x060701c00ff0f8f8

def z304 : W := mkw 0x6090240100000000 0x1304812008000000 0x40e03801c0000000 0x020701c00e000000

def z305 : W := mkw 0x6098260900000000 0x1304c13048000000 0x2018060000000000 0x0100c03000000000

def z306 : W := mkw 0x7700355003000240 0x23b801aa80180012 0xff003ff007001fe3 0xeff801ff803800ff

def z307 : W := mkw 0x0098020900000000 0x1004c01048000000 0x00f8000fc0000000 0x1007c0007e000000

def z308 : W := mkw 0x7ef53541b4d48001 0xbbf7a9aa0da6a400 0x5ce03801f8e00000 0x02e701c00fc70000

def z309 : W := mkw 0x60b8260934140000 0x1305c13049a0a000 0xe0f83e0ffe1f0018 0x5f07c1f07ff0f800

def z310 : W := mkw 0x0c641902d878b8a8 0x086320c816c3c5c5 0xdce03801f9f8f8f6 0x86e701c00fcfc7c7

def z311 : W := mkw 0x0c661984d8709088 0x086330cc26c38484 0x5ce6398ff8e00000 0x7ae731cc7fc70000

def z312 : W := mkw 0xffff7f8ffffffdad 0x1ffffbfc7fffffed 0xffffff8fffffffff 0xfffffffc7fffffff

def z313 : W := mkw 0x7bfdc23837d7c341 0x43dfee11c1bebe1a 0xffffc6703fffe71d 0x77fffe3381ffff38

def z314 : W := mkw 0xf300245027800642 0x27980122813c0032 0xa30007f007001fe3 0xed18003f803800ff

def z315 : W := mkw 0x7ff57541b7d6c001 0xbbffabaa0dbeb600 0xfffff801ffffe01c 0x77ffffc00fffff00

def z316 : W := mkw 0x0102c0b6030a6a60 0x40081605b0185353 0x8307c1fe0118f8f6 0xfc183e0ff008c7c7

def z317 : W := mkw 0x1f4611d483e0a2ea 0x28fa308ea41f0517 0x1f0601f001e0e0e4 0xa0f8300f800f0707

def z318 : W := mkw 0x04021986c82838a8 0x082010cc364141c5 0x8006398fc118f8f6 0xfc0031cc7e08c7c7

def z319 : W := mkw 0xe4babfeffc1d1d04 0xbf25d5ff7fe0e8e8 0xe0f83ffffe1f1f1b 0x5f07c1fffff0f8f8

def z320 : W := mkw 0x7ed5354000000000 0x23f6a9aa00000000 0x7ffffff000000000 0x7bffffff80000000

def z321 : W := mkw 0xfedfbfedac001400 0xbff6fdff6d6000a0 0xfffffffffe001f03 0x7ffffffffff000f8

def z322 : W := mkw 0x7bf5401237dfeb61 0x43dfaa0091beff5b 0xffffc0003fffffff 0xf7fffe0001ffffff

def z323 : W := mkw 0x040291e480000000 0xa820148f24000000 0x000001f000000000 0x0000000f80000000

def z324 : W := mkw 0x00000802482838a8 0x00000040124141c5 0x00000000000018e2 0x80000000000000c7

def z325 : W := mkw 0x80282e0b58191d04 0x140141705ac0c8e8 0xc0e03e0ff8181f13 0x5e0701f07fc0c0f8

def z326 : W := mkw 0xfbf56c017fd6d405 0x17dfab600bfeb6a0 0xfffff801ffffe01c 0x77ffffc00fffff00

def z327 : W := mkw 0xf7203d527fb81ec2 0x27b901ea93fdc0f6 0xffe03ffffff81ff3 0xffff01ffffffc0ff

def z328 : W := mkw 0x7adfa6ed80000000 0xbbd6fd376c000000 0x23ffc67fc0000000 0x111ffe33fe000000

def z329 : W := mkw 0x0102c0b6030b6b60 0x40081605b0185b5b 0x8307c1f0071fffff 0xa4183e0f8038ffff

def z330 : W := mkw 0x7ff7d1e4b7d6c001 0xabffbe8f25beb600 0xffffc1f03fffe01c 0x77fffe0f81ffff00

def z331 : W := mkw 0xe0002c002c001400 0x07000160016000a0 0x4000380038000000 0x020001c001c00000

def z332 : W := mkw 0x769bb7ed80000000 0xbbb4ddbf6c000000 0x2319ffffc0000000 0x0918cffffe000000

def z333 : W := mkw 0x1e4791e480000000 0xa8f23c8f24000000 0x5fe7f9ffc0000000 0x7aff3fcffe000000

def z334 : W := mkw 0x7ffff7edb7d6c001 0xbbffffbf6dbeb600 0xffffffffffffe01c 0x7fffffffffffff00

def z335 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0xdc0038003fe01fe3 0x86e001c001ff00ff

def z336 : W := mkw 0x7ff75184b7f6e0a9 0x0bffba8c25bfb705 0xffffc1803fffe0fc 0xf7fffe0c01ffff07

def z337 : W := mkw 0xf7083f5b6fa91fc6 0x37b841fadb7d48fe 0xff003fffffe01fe3 0xeff801ffffff00ff

def z338 : W := mkw 0xfbf548027fdfdd05 0x07dfaa4013fefee8 0xffffc0003fffff1f 0x77fffe0001fffff8

def z339 : W := mkw 0x68f540003456c001 0x0347aa0001a2b600 0xe0ffc0003e1fe01c 0x5707fe0001f0ff00

def z340 : W := mkw 0x1f47d1f483026260 0xe8fa3e8fa4181313 0x1f07c1f00100e0e4 0xa0f83e0f80080707

def z341 : W := mkw 0x0c6ebfefd878b8a8 0xb86375ff7ec3c5c5 0xdce63ffff9f8f8f6 0xfee731ffffcfc7c7

def z342 : W := mkw 0x0d665996db7bfbe8 0x486b32ccb6dbdfdf 0xdce6398fffffffff 0xfee731cc7fffffff

def z343 : W := mkw 0x8000245000000642 0x2400012280000032 0x0000067000000701 0x0000003380000038

def z344 : W := mkw 0x0108c23a030b6b60 0x40084611d0185b5b 0xa319c670071fffff 0x8518ce338038ffff

def z345 : W := mkw 0xe4003d002c201480 0x072001e8016100a4 0xfc003f803fe01fe3 0xefe001fc01ff00ff

def z346 : W := mkw 0x1b4fc2be03cbeb61 0x40da7e15f01e5f5b 0xbf1fc7fe07ffffff 0xfdf8fe3ff03fffff

def z347 : W := mkw 0x0000000200082820 0x0000000010004141 0x800000000118f8f6 0x840000000008c7c7

def z348 : W := mkw 0xe0982e092c001400 0x1704c170496000a0 0xe0f83e0ffe001f03 0x5f07c1f07ff000f8

def z349 : W := mkw 0x0c641902d8789888 0x086320c816c3c4c4 0xdce0380ff8f81812 0x5ee701c07fc7c0c0

def z350 : W := mkw 0x1b45400003c2c001 0x00da2a00001e1600 0xbf1fc00007ffe01c 0x75f8fe00003fff00

def z351 : W := mkw 0x1e4f93ec80000000 0xa8f27c9f64000000 0x3f1fc7fe00000000 0x79f8fe3ff0000000

def z352 : W := mkw 0xfffe3fdffffdbfee 0x3ffff1feffffedff 0xfffe3fffffffffff 0xfffff1ffffffffff

def z353 : W := mkw 0x7adf82ad80000000 0x9bd6fc156c000000 0x7fffc00fc0000000 0x73fffe007e000000

def z354 : W := mkw 0xfed53d41aca01482 0xbff6a9ea0d6500a4 0x5ce03801f8e00000 0x02e701c00fc70000

def z355 : W := mkw 0xe0b02c003c141400 0x0705816001e0a0a0 0xe0f83e003e1f1f1b 0x5f07c1f001f0f8f8

def z356 : W := mkw 0x000a82ae00092920 0x4000541570004949 0x0000000e00000000 0x0000000070000000

def z357 : W := mkw 0xf6003d402ca01482 0x27b001ea016500a4 0x7f003ff038e00000 0x6bf801ff81c70000

def z358 : W := mkw 0x68dfa6ad80000000 0x9b46fd356c000000 0x60fffe0fc0000000 0x5b07fff07e000000

def z359 : W := mkw 0x08fe028fd05da92c 0x1847f0147e82ed49 0x00fe000fc01fe01c 0x1007f0007e00ff00

def z360 : W := mkw 0xe0982e092c051504 0x1704c170496028a8 0xe0183e003e071f0b 0x4f00c1f001f038f8

def z361 : W := mkw 0x040ab7ff80092b60 0xf82055bffc00495b 0x00003fffc0001fe3 0x880001fffe0000ff

def z362 : W := mkw 0x0000000000000000 0x0000000000000000 0x40e0380fc0000000 0x5a0701c07e000000

def z363 : W := mkw 0x8000080248091d04 0x04000040124048e8 0x0000000000001f03 0x00000000000000f8

def z364 : W := mkw 0x7bfd660937d6c001 0x13dfeb3049beb600 0xfffffe0fffffe01c 0x7ffffff07fffff00

def z365 : W := mkw 0x0864000010508000 0x0043200000828400 0x5ce0000038e00000 0x02e7000001c70000

def z366 : W := mkw 0x0100400003024000 0x0008020000181200 0x0307c0000100e004 0x20183e0000080700

def z367 : W := mkw 0x0100401003034340 0x4008020080181a1a 0x0000000006070709 0x0000000000303838

def z368 : W := mkw 0x7fffffeffffef8a9 0xbbffffff7ffff7c5 0xfffffffffffff8fe 0xffffffffffffffc7

def z369 : W := mkw 0x010a82bc03000240 0x00085415e0180012 0xa31fc7fe07001fe3 0xfd18fe3ff03800ff

def z370 : W := mkw 0x7effbfedd8709088 0xbbf7fdff6ec38484 0x7ffffffff8e00000 0x7bffffffffc70000

def z371 : W := mkw 0x7ffff7ffb7dfeb61 0xfbffffbffdbeff5b 0xffffffffffffffff 0xffffffffffffffff

def z372 : W := mkw 0x0c641900d8709088 0x086320c806c38484 0xdce03981f9e018e2 0xeee701cc0fcf00c7

def z373 : W := mkw 0xf30008102fa016c2 0x07980040817d00b6 0xff0000003fe01fe3 0xe7f8000001ff00ff

def z374 : W := mkw 0xf7b03d503fb416c2 0x27bd81ea81fda0b6 0xfff83ff03fff1ffb 0xffffc1ff81fff8ff

def z375 : W := mkw 0xfffd7f5b7fffdfc7 0x37ffebfadbfffefe 0xffffffffffffffff 0xffffffffffffffff

def z376 : W := mkw 0x0c641900d8709088 0x086320c806c38484 0xdce63801f9f8e014 0x76e731c00fcfc700

def z377 : W := mkw 0xe1b86e1b7f1f7f64 0x570dc370dbf8fbfb 0xe0f83e0fff1fffff 0xdf07c1f07ff8ffff

def z378 : W := mkw 0x00020086c0082828 0x0800100436004141 0x0000000fc0000000 0x000000007e000000

def z379 : W := mkw 0x73b1400037964001 0x039d8a0001bcb200 0xe3f9c0003e1f0018 0x571fce0001f0f800

def z380 : W := mkw 0xe1b8ee3b7f1f5f44 0x570dc771dbf8fafa 0xe3f9fe7ffe1f1f1b 0x5f1fcff3fff0f8f8

def z381 : W := mkw 0x0020080058101000 0x0001004002c08080 0x40e03801f8000000 0x020701c00fc00000

def z382 : W := mkw 0x7fdff7ed83024000 0xbbfeffbf6c181200 0xffffffffc71fe01c 0x7ffffffffe38ff00

def z383 : W := mkw 0xecf63d87fc7cbcac 0x1f67b1ec3fe3e5e5 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z384 : W := mkw 0x096ec2be135beb60 0x404b7615f09adf5b 0xffffc7fe3fffffff 0xfffffe3ff1ffffff

def z385 : W := mkw 0xf70abffdafa016c2 0xbfb855ffed7d00b6 0xff003fffffe01fe3 0xeff801ffffff00ff

def z386 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0x0307c7fe0100ffe7 0xa8183e3ff00807ff

def z387 : W := mkw 0xf299a66924050504 0xb794cd3349202828 0x2319c67006070709 0x0118ce3380303838

def z388 : W := mkw 0x0100400003024000 0x0008020000181200 0x2319c00006070008 0x0118ce0000303800

def z389 : W := mkw 0xff463dd4afe0b6ea 0x2ffa31eea57f05b7 0xff063ff03fe0ffe7 0xeff831ff81ff07ff

def z390 : W := mkw 0xe10aeebe2f0b7f60 0x47085775f1785bfb 0xe31ffffe3f1fffff 0xff18fffff1f8ffff

def z391 : W := mkw 0xe0b8260b741d0d04 0x1705c1305ba0e868 0x20f8060fc61f0719 0x1107c0307e30f838

def z392 : W := mkw 0x08f540001056c001 0x0047aa000082b600 0xdcffc00039ffe01c 0x76e7fe0001cfff00

def z393 : W := mkw 0x1f4fd3fe830b6b60 0xe8fa7e9ff4185b5b 0xbf1fc7fe071fffff 0xfdf8fe3ff038ffff

def z394 : W := mkw 0x0102c0b403026260 0x40081605a0181313 0xa307c7f00700ffe7 0xed183e3f803807ff

def z395 : W := mkw 0xffffffffff1f7f64 0xfffffffffff8fbfb 0xffffffffff1fffff 0xfffffffffff8ffff

def z396 : W := mkw 0x60b8020a341d0900 0x0305c01051a0e848 0xe0f8060e3e1f1f1b 0x5f07c03071f0f8f8

def z397 : W := mkw 0xe0982e0b6c0d1d04 0x1704c1705b6068e8 0x20183e0fc6071f0b 0x0900c1f07e3038f8

def z398 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0xa01806003e1f1f1b 0x0500c03001f0f8f8

def z399 : W := mkw 0x80000810082016c2 0x04000040804100b6 0x0000000000001fe3 0x80000000000000ff

def z400 : W := mkw 0x0c44110080608088 0x0862208804030404 0x1c00000000e00000 0x00e0000000070000

def z401 : W := mkw 0xe0b82e0b7c7dbdac 0x1705c1705be3eded 0xe0f83e0fffffffff 0xdf07c1f07fffffff

def z402 : W := mkw 0x0c6611849070a0a8 0x0863308c24838505 0xdce6018039f8e0f4 0xf6e7300c01cfc707

def z403 : W := mkw 0x0420190258381880 0x002100c812c1c0c4 0xdce0398ff9f818f2 0xfee701cc7fcfc0c7

def z404 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0x2319c7fe06071feb 0x8918ce3ff03038ff

def z405 : W := mkw 0x0000001000000240 0x0000000080000012 0x000007f000001fe3 0x8800003f800000ff

def z406 : W := mkw 0x739be6ff030b6b60 0xf39cdf37f8185b5b 0xa31fc7fe071fffff 0xfd18fe3ff038ffff

def z407 : W := mkw 0x010ac2ae030b6920 0x4008561570185b49 0xa31fc00e071fe01c 0x7518fe007038ff00

def z408 : W := mkw 0x7bffc2ac37d6c001 0x03dffe1561beb600 0xffffc7fe3fffe01c 0x7ffffe3ff1ffff00

def z409 : W := mkw 0x000a82ac00000000 0x0000541560000000 0x001fc00e00000000 0x1000fe0070000000

def z410 : W := mkw 0xf3002c502f801642 0x27980162817c00b2 0xe3003e703e001f03 0x4f1801f381f000f8

def z411 : W := mkw 0x002008025878b8a8 0x0001004012c3c5c5 0xc0e0380ff9f8f8f6 0xde0701c07fcfc7c7

def z412 : W := mkw 0x0120401237dfeb61 0x4009020091beff5b 0x800000003fffffff 0x8400000001ffffff

def z413 : W := mkw 0xfe663dc6fcf8bcaa 0x2ff331ee37e7c5e5 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z414 : W := mkw 0x08df82ad80000000 0x9846fc156c000000 0x23ffc7ffc0000000 0x791ffe3ffe000000

def z415 : W := mkw 0x8000000024050504 0x0400000001202828 0x0000000006070709 0x0000000000303838

def z416 : W := mkw 0x1300005003800242 0x20980002801c0012 0x0300007000000000 0x0018000380000000

def z417 : W := mkw 0x7bf7408637dee821 0x03dfba0431bef741 0xffffc18e3ffff8fe 0xfffffe0c71ffffc7

def z418 : W := mkw 0xff457d502fe2d6c3 0x27fa2bea817f16b6 0xff07fff03fe0ffe7 0xeff83fff81ff07ff

def z419 : W := mkw 0x802008007c141404 0x0401004003e0a0a0 0x0000000038000000 0x0000000001c00000

def z420 : W := mkw 0x7effbfefd8181800 0xbbf7fdff7ec0c0c0 0xfffffffff8181812 0x7fffffffffc0c0c0

def z421 : W := mkw 0x0c661186d078a8a8 0x0863308c3683c545 0x1ce6018fc1f8e0f4 0xb0e7300c7e0fc707

def z422 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0x5ce0398ff8e018e2 0x8ae701cc7fc700c7

def z423 : W := mkw 0x08660086d058a828 0x084330043682c541 0x80e6018fc118f8f6 0xfc07300c7e08c7c7

def z424 : W := mkw 0x6cde378d80000000 0x1b66f1bc6c000000 0x7cfe3f8fc0000000 0x7be7f1fc7e000000

def z425 : W := mkw 0x0cf75986d87ef8a9 0x0867bacc36c3f7c5 0xdcfff98ff9fff8fe 0xfee7ffcc7fcfffc7

def z426 : W := mkw 0x086ec2aed05be928 0x484376157682df49 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z427 : W := mkw 0x0000000000000000 0x0000000000000000 0xa0180000061f0018 0x5500c0000030f800

def z428 : W := mkw 0xfe643d40fcf0948a 0x2ff321ea07e784a4 0x5ce03801f8e00000 0x02e701c00fc70000

def z429 : W := mkw 0xf6003d50082016c2 0x27b001ea804100b6 0x7f003ff000001fe3 0xebf801ff800000ff

def z430 : W := mkw 0x7e47b5e480000000 0xabf23daf24000000 0x7f07fff000000000 0x6bf83fff80000000

def z431 : W := mkw 0x0000080008001000 0x0000004000400080 0xc000380038001802 0x4e0001c001c000c0

def z432 : W := mkw 0x840abfefc8091d04 0xbc2055ff7e4048e8 0x00003fffc0001f03 0x080001fffe0000f8

def z433 : W := mkw 0x7effb7efd01d0904 0xbbf7fdbf7e80e848 0x7fffffffc01f0018 0x7bfffffffe00f800

def z434 : W := mkw 0x7399e66927864001 0xb39ccf33493c3200 0x2319c67006070008 0x0118ce3380303800

def z435 : W := mkw 0x086408025878b8a8 0x0043204012c3c5c5 0xdce6000039f8f8f6 0xf6e7300001cfc7c7

def z436 : W := mkw 0x08660886d858b828 0x0843304436c2c5c1 0xc0e6380ff818f816 0x5e0731c07fc0c7c0

def z437 : W := mkw 0x7291000000000000 0x0394880000000000 0x2319c00000000000 0x0118ce0000000000

def z438 : W := mkw 0x840a3f8fc8293dac 0x1c2051fc7e4149ed 0x00003f8fc0001fe3 0x880001fc7e0000ff

def z439 : W := mkw 0xfffffffdbff6d6c3 0xbfffffffedffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z440 : W := mkw 0xfedfbffd882016c2 0xbff6fdffec4100b6 0x7fffffffc0001fe3 0xfbfffffffe0000ff

def z441 : W := mkw 0x000a82ae00082820 0x0000541570004141 0xa31fc7fe0118f8f6 0xfd18fe3ff008c7c7

def z442 : W := mkw 0x0099822900000000 0x9004cc1148000000 0x0019c00000000000 0x0000ce0000000000

def z443 : W := mkw 0x000a82be00092b60 0x40005415f000495b 0xa01807fe061f1ffb 0xdd00c03ff030f8ff

def z444 : W := mkw 0x0c46198488201080 0x086230cc24410084 0xdce6398ff9e018e2 0xfee731cc7fcf00c7

def z445 : W := mkw 0x1edf93ed80000000 0xb8f6fc9f6c000000 0x1fffc1ffc0000000 0x30fffe0ffe000000

def z446 : W := mkw 0x09f540001356c001 0x004faa00009ab600 0xa3ffc000071fe01c 0x751ffe000038ff00

def z447 : W := mkw 0x01024096030b6b60 0x40081204b0185b5b 0x8006018e071fffff 0xfc00300c7038ffff

def z448 : W := mkw 0x7ff559003ff6d081 0x03ffaac801ffb684 0xfffff9803ffff8fe 0xffffffcc01ffffc7

def z449 : W := mkw 0xf399660927874505 0x179ccb30493c3a28 0x2319c60006070709 0x0118ce3000303838

def z450 : W := mkw 0xedfeffbfff7fffec 0x5f6ff7fdfffbffff 0xffffffffffffffff 0xffffffffffffffff

def z451 : W := mkw 0xf200244024800402 0x2790012201240020 0x0000000000000000 0x0000000000000000

def z452 : W := mkw 0x0cdfb7ed80000000 0xb866fdbf6c000000 0x00ffffffc0000000 0x1807fffffe000000

def z453 : W := mkw 0x760ab7ed80000000 0xbbb055bf6c000000 0x7f003fffc0000000 0x6bf801fffe000000

def z454 : W := mkw 0x760ab7ec00000000 0x23b055bf60000000 0x7f1ffffe00000000 0x7bf8fffff0000000

def z455 : W := mkw 0x7adda66900000000 0xb3d6ed3348000000 0x7fffc67000000000 0x73fffe3380000000

def z456 : W := mkw 0x0c661984d870b0a8 0x086330cc26c38585 0x5ce63981f9e0e0e4 0xa2e731cc0fcf0707

def z457 : W := mkw 0x0000080248081800 0x00000040124040c0 0x0000380fc0001802 0x080001c07e0000c0

def z458 : W := mkw 0x0108421a030b6b60 0x40084210d0185b5b 0xa018060e071fffff 0xdd00c0307038ffff

def z459 : W := mkw 0x840abffd882016c2 0xbc2055ffec4100b6 0x00003fffc0001fe3 0x880001fffe0000ff

def z460 : W := mkw 0xe4b83f0b7c3d1d84 0x1725c1f85be1e8ec 0xfcf83f8fffff1ffb 0xffe7c1fc7ffff8ff

def z461 : W := mkw 0x000a82ae00090900 0x0000541570004848 0xa31fc7fe061f1f1b 0x7d18fe3ff030f8f8

def z462 : W := mkw 0xe0082e0a2c091d00 0x07004170516048e8 0xe0183e0e3e1f1f1b 0x5f00c1f071f0f8f8

def z463 : W := mkw 0x040abfefc82838a8 0xb82055ff7e4141c5 0x00003fffc00018e2 0x880001fffe0000c7

def z464 : W := mkw 0x7effb7edb4140000 0xbbf7fdbf6da0a000 0xfffffffffe1f0018 0x7ffffffffff0f800

def z465 : W := mkw 0x1b47c0b403c2e261 0x40da3e05a01e1713 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z466 : W := mkw 0x97003d500ba016c2 0x24b801ea805d00b6 0x1f003ff001e01fe3 0xa8f801ff800f00ff

def z467 : W := mkw 0x7ed5354180000000 0xbbf6a9aa0c000000 0x7ffff801c0000000 0x73ffffc00e000000

def z468 : W := mkw 0x7edfbfed88201080 0xbbf6fdff6c410084 0xfffffffff9e018e2 0xffffffffffcf00c7

def z469 : W := mkw 0x7edfb7ff80092b60 0xfbf6fdbffc00495b 0x7fffffffc0001fe3 0xfbfffffffe0000ff

def z470 : W := mkw 0x7fffffffdb7bfbe8 0xfbfffffffedbdfdf 0xffffffffffffffff 0xffffffffffffffff

def z471 : W := mkw 0xe0baeeaf7c1f7d24 0x5705d7757be0fbe9 0xe0fffe0ffe1fff1f 0x5f07fff07ff0fff8

def z472 : W := mkw 0x08f74086d05ee829 0x0847ba043682f741 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z473 : W := mkw 0x7f661986fff8b8a8 0x0bfb30cc37ffc5c5 0xffe6398ffff8f8f6 0xffff31cc7fffc7c7

def z474 : W := mkw 0x0000400000024000 0x0000020000001200 0x001fc000001fe01c 0x1000fe000000ff00

def z475 : W := mkw 0x0008020800000000 0x0000401040000000 0x2018060e00000000 0x5900c03070000000

def z476 : W := mkw 0x050019100b2012c0 0x002800c880590096 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z477 : W := mkw 0x770af7fe030b6b60 0x63b857bff0185b5b 0xff1ffffe071fffff 0xfff8fffff038ffff

def z478 : W := mkw 0x0c661186d058a828 0x0863308c3682c541 0x5ce6398fc018e014 0x7ae731cc7e00c700

def z479 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0x7ff9c0003ee70008 0x03ffce0001f73800

def z480 : W := mkw 0x7bffc2ae37dfe921 0x43dffe1571beff49 0xffffc00e3fffe01c 0x77fffe0071ffff00

def z481 : W := mkw 0x8100001027800642 0x04080000813c0032 0x0000000006000701 0x0000000000300038

def z482 : W := mkw 0x7bf548027ffef8a9 0x03dfaa4013fff7c5 0xffffc0003ffff8fe 0xf7fffe0001ffffc7

def z483 : W := mkw 0x84023dd6c8283eea 0x2c2011eeb64141f7 0x00003fffc0001fe3 0x880001fffe0000ff

def z484 : W := mkw 0xf300245027800642 0x27980122813c0032 0xff0006703fe00701 0x67f8003381ff0038

def z485 : W := mkw 0x812acabe7f1f7f64 0x44095655f3f8fbfb 0xa31fc7fe3f1fffff 0xfd18fe3ff1f8ffff

def z486 : W := mkw 0x00b8020b501d0904 0x1005c0105a80e848 0xa0f8060fc61f1f1b 0x5d07c0307e30f8f8

def z487 : W := mkw 0xf7203d527ff8beea 0x27b901ea93ffc5f7 0xff003ff03ff8fff7 0xeff801ff81ffc7ff

def z488 : W := mkw 0x000ac2be000b6b60 0x40005615f0005b5b 0x001fc7fe001fffff 0x9800fe3ff000ffff

def z489 : W := mkw 0x0100000003000000 0x0008000000180000 0xa300000007000000 0x6518000000380000

def z490 : W := mkw 0xf799bf792fa016c2 0xb7bccdfbc97d00b6 0xff19fff03fe01fe3 0xeff8cfff81ff00ff

def z491 : W := mkw 0x08ff82afd01d0904 0x9847fc157e80e848 0x00ffc00fc01f0018 0x1007fe007e00f800

def z492 : W := mkw 0xf308e67827834742 0x67984733c13c1a3a 0x2319c67006070709 0x0118ce3380303838

def z493 : W := mkw 0xe0982e0b48091d04 0x1704c1705a4048e8 0x60f83e0fc0001f03 0x5b07c1f07e0000f8

def z494 : W := mkw 0xf70abffe2fa93fe2 0x67b855fff17d49ff 0xff003ffe3fe01fe3 0xeff801fff1ff00ff

def z495 : W := mkw 0x012048027ffef8a9 0x0009024013fff7c5 0x800000003ffff8fe 0x8400000001ffffc7

def z496 : W := mkw 0xf7023dd62fa83ee2 0x27b811eeb17d41f7 0xff063ffe3ff8fff7 0xfff831fff1ffc7ff

def z497 : W := mkw 0x810008102fa016c2 0x04080040817d00b6 0xa30007f03fe01fe3 0xed18003f81ff00ff

def z498 : W := mkw 0x7bfd420a37dfc901 0x03dfea1051befe48 0xffffc60e3fffff1f 0x7ffffe3071fffff8

def z499 : W := mkw 0x7ed791e480000000 0xabf6bc8f24000000 0x7fffc1f000000000 0x73fffe0f80000000

def z500 : W := mkw 0x0400110000000000 0x0020008800000000 0x5c00398000000000 0x6ae001cc00000000

def z501 : W := mkw 0x010a82be03092b60 0x40085415f018495b 0xa30007fe07001fe3 0xed18003ff03800ff

def z502 : W := mkw 0xf7003d402fa01482 0x27b801ea017d00a4 0xff0038003fe00000 0x67f801c001ff0000

def z503 : W := mkw 0x1600114000a00082 0x20b0008a00050004 0x1c00000000e00000 0x00e0000000070000

def z504 : W := mkw 0xe8fc2e0b7c5d9d04 0x1747e1705be2ece8 0xfcfe3e0fffffff1f 0x7fe7f1f07ffffff8

def z505 : W := mkw 0x80002c0148001404 0x140001600a4000a0 0x00003801c0000000 0x000001c00e000000

def z506 : W := mkw 0x60b0000034140000 0x0305800001a0a000 0x40e0000038000000 0x0207000001c00000

def z507 : W := mkw 0xffd53d502fa016c2 0x27fea9ea817d00b6 0xfffffff03fe01fe3 0xffffffff81ff00ff

def z508 : W := mkw 0x0d665986db7af8a8 0x086b32cc36dbd7c5 0xfffff98ffffff8fe 0xffffffcc7fffffc7

def z509 : W := mkw 0x000280b400002260 0x40001405a0000113 0x000001f0000000e0 0x8000000f80000007

def z510 : W := mkw 0x1b65400013d2c001 0x00db2a00009e9600 0xdfe7c00039f8e014 0x76ff3e0001cfc700

def z511 : W := mkw 0xe4ba3f8ffc3d3dac 0x1f25d1fc7fe1e9ed 0xe0f83f8ffe1f1ffb 0xdf07c1fc7ff0f8ff

def z512 : W := mkw 0xf3b82e5b7f9d1f46 0x379dc172dbfce8fa 0xe3f83e7ffe1f1f1b 0x5f1fc1f3fff0f8f8

def z513 : W := mkw 0x08fd420b505fc905 0x1047ea105a82fe48 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z514 : W := mkw 0x0098020900050104 0x1004c01048002808 0x0018000000070008 0x0000c00000003800

def z515 : W := mkw 0x1e4fb7ed80000000 0xb8f27dbf6c000000 0x1f07ffffc0000000 0x28f83ffffe000000

def z516 : W := mkw 0x7bfd420b77dfc905 0x13dfea105bbefe48 0xffffc00fffffe01c 0x77fffe007fffff00

def z517 : W := mkw 0x04021986082838a0 0x002010cc304141c5 0xdc06398e39f8f8f6 0xfee031cc71cfc7c7

def z518 : W := mkw 0x76003d4008201080 0x23b001ea00410084 0xff003ff039e018e2 0xeff801ff81cf00c7

def z519 : W := mkw 0x7ad5000000000000 0x03d6a80000000000 0x5ce0000000000000 0x02e7000000000000

def z520 : W := mkw 0x7edd374980000000 0xbbf6e9ba4c000000 0x7cf83e0fc0000000 0x5be7c1f07e000000

def z521 : W := mkw 0x6090000024040000 0x0304800001202000 0x2018000006070008 0x0100c00000303800

def z522 : W := mkw 0x0100401003026260 0x4008020080181313 0x000000000100e0e4 0x8000000000080707

def z523 : W := mkw 0x0d4ed3be830b6b60 0x486a769df4185b5b 0xffffffffc71fffff 0xfffffffffe38ffff

def z524 : W := mkw 0xe8ffaeaffc1d1d04 0x9f47fd757fe0e8e8 0xe0fffe0ffe1f1f1b 0x5f07fff07ff0f8f8

def z525 : W := mkw 0x0008823800010340 0x40004411c000081a 0x0000067000000701 0x0000003380000038

def z526 : W := mkw 0x000280a400000000 0x0000140520000000 0x0307c1f000000000 0x20183e0f80000000

def z527 : W := mkw 0x012ac2be37dfeb61 0x40095615f1beff5b 0xa31fc7fe3fffffff 0xfd18fe3ff1ffffff

def z528 : W := mkw 0xe0b8260934150504 0x1705c13049a0a828 0xe0f806003e1f0719 0x5707c03001f0f838

def z529 : W := mkw 0x0c6e1b8ed879b9a8 0x086370dc76c3cdcd 0xfcfe3f8fffffffff 0xffe7f1fc7fffffff

def z530 : W := mkw 0x649ab7ed80000000 0xbb24d5bf6c000000 0x60f83fffc0000000 0x5b07c1fffe000000

def z531 : W := mkw 0x80280a0a7c1d1d04 0x0401405053e0e8e8 0xa018060e3e1f1f1b 0x5d00c03071f0f8f8

def z532 : W := mkw 0x73b1400037d6c001 0x039d8a0001beb600 0xa319c0003fffe01c 0x0518ce0001ffff00

def z533 : W := mkw 0xfffffffe3fffffe3 0x67fffffff1ffffff 0xfffffffe3fffffff 0xfffffffff1ffffff

def z534 : W := mkw 0xe0b82e097c141404 0x1705c1704be0a0a0 0x60f83e0ff8000000 0x5b07c1f07fc00000

def z535 : W := mkw 0x619ae6bf030b6b60 0x530cd735f8185b5b 0xe3ffffffc71fffff 0xff1ffffffe38ffff

def z536 : W := mkw 0x0000000000000000 0x0000000000000000 0x80000180010018e2 0xec00000c000800c7

def z537 : W := mkw 0x0008822800000000 0x0000441140000000 0x2319c67000000000 0x0118ce3380000000

def z538 : W := mkw 0x08f5000010548001 0x0047a8000082a400 0x00e0000000000000 0x0007000000000000

def z539 : W := mkw 0x7ed7b5e580000000 0xbbf6bdaf2c000000 0x5fe7f9f1c0000000 0x22ff3fcf8e000000

def z540 : W := mkw 0x7391400027864001 0x039c8a00013c3200 0xff19c0003fe70008 0x67f8ce0001ff3800

def z541 : W := mkw 0x7bffc2adb7d6c001 0x9bdffe156dbeb600 0xffffc00fffffe01c 0x77fffe007fffff00

def z542 : W := mkw 0x000a028e00092920 0x0000501470004949 0xa01e078e071fffff 0xfd00f03c7038ffff

def z543 : W := mkw 0x7fdfb7eda7800000 0xbbfefdbf6d3c0000 0xffffffffffe00000 0x7fffffffffff0000

def z544 : W := mkw 0x770019002fa01080 0x03b800c8017d0084 0xff0039803fe018e2 0xeff801cc01ff00c7

def z545 : W := mkw 0x000a82ad80000000 0x980054156c000000 0x0000000fc0000000 0x000000007e000000

def z546 : W := mkw 0x0102c0b403026260 0x40081605a0181313 0xa31fc1f0071fe0fc 0xf518fe0f8038ff07

def z547 : W := mkw 0x7af5000010508000 0x03d7a80000828400 0xffffc00039f8e014 0x77fffe0001cfc700

def z548 : W := mkw 0x0100400003c2c001 0x00080200001e1600 0x0000000001e0e004 0x00000000000f0700

def z549 : W := mkw 0x09ffc2be135feb61 0x404ffe15f09aff5b 0xa3ffc7fe071fffff 0xfd1ffe3ff038ffff

def z550 : W := mkw 0x7ff5754037d6c001 0x23ffabaa01beb600 0xfffffff03fffe01c 0x7fffffff81ffff00

def z551 : W := mkw 0xffdfb7fda7800642 0xbffefdbfed3c0032 0x7fffffffc6000701 0x7bfffffffe300038

def z552 : W := mkw 0x00b0000010140000 0x000580000080a000 0x00f80000001f0018 0x1007c0000000f800

def z553 : W := mkw 0xe1002c102fa016c2 0x07080160817d00b6 0xe0003e003fe01fe3 0xcf0001f001ff00ff

def z554 : W := mkw 0x0108021a03090b40 0x00084010d018485a 0xa31807fe071f1ffb 0xfd18c03ff038f8ff

def z555 : W := mkw 0x0008c22800034100 0x4000461140001a08 0x0019c00000070008 0x0000ce0000003800

def z556 : W := mkw 0xf70abffc2fa016c2 0x27b855ffe17d00b6 0xff1ffffe3fe01fe3 0xfff8fffff1ff00ff

def z557 : W := mkw 0x002040001056c001 0x000102000082b600 0x00000000001fe01c 0x000000000000ff00

def z558 : W := mkw 0x800aaebf48093f64 0x54005575fa4049fb 0x00003fffc0001fe3 0x880001fffe0000ff

def z559 : W := mkw 0x84003d50082016c2 0x242001ea804100b6 0xdc003ff039e01fe3 0xeee001ff81cf00ff

def z560 : W := mkw 0xe8fe2e8ffc5dbd2c 0x1f47f1747fe2ede9 0xe0fe3e0ffe1fff1f 0x5f07f1f07ff0fff8

def z561 : W := mkw 0x7bd5000027800000 0x03dea800013c0000 0xffffc0003fe00000 0x77fffe0001ff0000

def z562 : W := mkw 0x1700115003a002c2 0x20b8008a801d0016 0xbf0007f007e01fe3 0xedf8003f803f00ff

def z563 : W := mkw 0x0108c23803034340 0x40084611c0181a1a 0xa31fc670071fe71d 0x7518fe338038ff38

def z564 : W := mkw 0x04221986d878b8a8 0x082110cc36c3c5c5 0x8000398ff9f8f8f6 0x8c0001cc7fcfc7c7

def z565 : W := mkw 0x01004012030b6b60 0x4008020090185b5b 0xa30007f0071fffff 0xed18003f8038ffff

def z566 : W := mkw 0x0cff9bafd878b8a8 0x9867fcdd7ec3c5c5 0xdcfff98ff9f8f8f6 0xfee7ffcc7fcfc7c7

def z567 : W := mkw 0x810aeebf4b0b7f64 0x54085775fa585bfb 0xa31fffffc71fffff 0xfd18fffffe38ffff

def z568 : W := mkw 0x0000000000000000 0x0000000000000000 0x800600000118e014 0x740030000008c700

def z569 : W := mkw 0xfff53d503ff496c3 0x27ffa9ea81ffa4b6 0xffe03ff03fe01fe3 0xefff01ff81ff00ff

def z570 : W := mkw 0x0d66d9b6db7afae8 0x486b36cdb6dbd7d7 0xdfe7f9fff9f8f8f6 0xfeff3fcfffcfc7c7

def z571 : W := mkw 0x7ef53d41d8709088 0xbbf7a9ea0ec38484 0x5ce03801f8e00000 0x02e701c00fc70000

def z572 : W := mkw 0x7e4635c480000000 0x2bf231ae24000000 0x7fe63fffc0000000 0x7bff31fffe000000

def z573 : W := mkw 0x850afffe0b2b7fe2 0x642857fff0595bff 0xa31ffffe071fffff 0xfd18fffff038ffff

def z574 : W := mkw 0xe198e63927074744 0x570cc731c9383a3a 0x2319c67006070709 0x0118ce3380303838

def z575 : W := mkw 0x7bd5400003c2c001 0x03deaa00001e1600 0x7fffc00001e0e004 0x73fffe00000f0700

def z576 : W := mkw 0x0008020a00090900 0x0000401050004848 0x0018000e001f0018 0x1000c0007000f800

def z577 : W := mkw 0x000a82be00092b60 0x40005415f000495b 0x800607fe0118fff7 0xfc00303ff008c7ff

def z578 : W := mkw 0xfbffeebf7fdfff65 0x57dfff75fbfefffb 0xffffffffffffffff 0xffffffffffffffff

def z579 : W := mkw 0x7af5000034d48001 0x03d7a80001a6a400 0x7fffc00038e00000 0x73fffe0001c70000

def z580 : W := mkw 0xe1b86e0b7f1f5d04 0x170dc3705bf8fae8 0xe3fffe0fff1fff1f 0x7f1ffff07ff8fff8

def z581 : W := mkw 0xe0baaebf7c1d3f64 0x5705d575fbe0e9fb 0xe0f83ffffe1f1ffb 0xdf07c1fffff0f8ff

def z582 : W := mkw 0x7200000024800000 0x0390000001240000 0x5c00000038e00000 0x02e0000001c70000

def z583 : W := mkw 0x0c46118680082820 0x0862308c34004141 0xdce6398fc118f8f6 0xfee731cc7e08c7c7

def z584 : W := mkw 0x084780a480000000 0x88423c0524000000 0x0007c00000000000 0x00003e0000000000

def z585 : W := mkw 0x0864080258589800 0x0043204012c2c4c0 0xdce6380ff9f8f816 0x7ee731c07fcfc7c0

def z586 : W := mkw 0x60b8260b501d0904 0x1305c1305a80e848 0x60f83e0fc01f0018 0x5b07c1f07e00f800

def z587 : W := mkw 0x0c6e9bbed879bbe8 0x486374ddf6c3cddf 0xdce63ffff9f8fff7 0xfee731ffffcfc7ff

def z588 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0x5ce03fffc0000000 0x0ae701fffe000000

def z589 : W := mkw 0x00004002000b6920 0x4000020010005b49 0x00000000001fe01c 0x000000000000ff00

def z590 : W := mkw 0x7fdff7eda7864001 0xbbfeffbf6d3c3200 0x7fffffffc6070008 0x7bfffffffe303800

def z591 : W := mkw 0x1f675986dbfaf8a9 0x08fb3acc36dfd7c5 0xdfe7f98ff9f8f8f6 0xfeff3fcc7fcfc7c7

def z592 : W := mkw 0x010ac2bc03026260 0x40085615e0181313 0x231fc7fe0100e0e4 0xf918fe3ff0080707

def z593 : W := mkw 0x0020080058709088 0x0001004002c38484 0x0000000038e00000 0x0000000001c70000

def z594 : W := mkw 0xe1002c102f001640 0x07080160817800b2 0xe3003ff03f001fe3 0xef1801ff81f800ff

def z595 : W := mkw 0x0020000010100000 0x0001000000808000 0xc0e0000038180010 0x5607000001c0c000

def z596 : W := mkw 0xecf43d01fc74948c 0x1f67a1e80fe3a4a4 0x5ce03801f8e00000 0x02e701c00fc70000

def z597 : W := mkw 0xe0b008027c1d1d04 0x0705804013e0e8e8 0xe0f800003e1f1f1b 0x5707c00001f0f8f8

def z598 : W := mkw 0x812008127fbd1fc6 0x0409004093fde8fe 0x800000003fff1ffb 0x8400000001fff8ff

def z599 : W := mkw 0x086600861058a820 0x004330043082c541 0xdce6018e39f8f8f6 0xfee7300c71cfc7c7

def z600 : W := mkw 0x0400190008201080 0x002000c800410084 0x00003980000018e2 0x880001cc000000c7

def z601 : W := mkw 0x0c661986d8181800 0x086330cc36c0c0c0 0xdce6398ff8181812 0x7ee731cc7fc0c0c0

def z602 : W := mkw 0x1bf5400013d6c001 0x00dfaa00009eb600 0x1fffc00001ffe01c 0x30fffe00000fff00

def z603 : W := mkw 0x7ef71986fcfcb8a9 0x0bf7b8cc37e7e5c5 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z604 : W := mkw 0x7fdff7fd83026260 0xfbfeffbfec181313 0x7fffffffc100e0e4 0xfbfffffffe080707

def z605 : W := mkw 0xe000240024000400 0x0700012001200020 0x2000060006000701 0x0100003000300038

def z606 : W := mkw 0x7291000024840001 0x0394880001242000 0x0000000000000000 0x0000000000000000

def z607 : W := mkw 0x084540000042c001 0x00422a0000021600 0x0007c0000000e004 0x00003e0000000700

def z608 : W := mkw 0xf3002c002f801400 0x07980160017c00a0 0xff003e003fe01f03 0x6ff801f001ff00f8

def z609 : W := mkw 0x7af540001056c001 0x03d7aa000082b600 0x7fffc000001fe01c 0x73fffe000000ff00

def z610 : W := mkw 0xff643d503ff096c2 0x27fb21ea81ff84b6 0xffe63ff03ff8fff7 0xffff31ff81ffc7ff

def z611 : W := mkw 0x0c4eb7ed80000000 0xb86275bf6c000000 0x5ce63fffc0000000 0x7ae731fffe000000

def z612 : W := mkw 0x0002008400002020 0x0000100420000101 0x000601800100e0e4 0xa000300c00080707

def z613 : W := mkw 0x010ac2bc03034340 0x40085615e0181a1a 0x231fc7fe06070709 0x7918fe3ff0303838

def z614 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0x23ffc000061fe01c 0x111ffe000030ff00

def z615 : W := mkw 0x000ac2ae000b6920 0x4000561570005b49 0x801fc18e011ff8fe 0xfc00fe0c7008ffc7

def z616 : W := mkw 0x80082e0b48091d04 0x140041705a4048e8 0xa0183e0fc61f1f1b 0x5d00c1f07e30f8f8

def z617 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0xdce000003fffe01c 0x06e7000001ffff00

def z618 : W := mkw 0x0020000010508000 0x0001000000828400 0x8000000039f8e014 0x0400000001cfc700

def z619 : W := mkw 0xffffbffffff8beea 0xbffffdffffffc5f7 0xfffffffffff8fff7 0xffffffffffffc7ff

def z620 : W := mkw 0x0008260900000000 0x1000413048000000 0x00003e0fc0000000 0x080001f07e000000

def z621 : W := mkw 0xfef53d41fc141404 0xbff7a9ea0fe0a0a0 0x5ce03801f8000000 0x02e701c00fc00000

def z622 : W := mkw 0x0002008400000000 0x0000100420000000 0x0006018e00000000 0x7800300c70000000

def z623 : W := mkw 0x0100001003000240 0x0008000080180012 0x030001f0010000e0 0xa018000f80080007

def z624 : W := mkw 0x7bd5400027864001 0x03deaa00013c3200 0x7fffc00006070008 0x73fffe0000303800

def z625 : W := mkw 0x0020000250180800 0x000100001280c040 0x00e0000fc0180010 0x100700007e00c000

def z626 : W := mkw 0x1e6799e6d878b8a8 0xa8f33ccf36c3c5c5 0xdfe7f9fff9f8f8f6 0xfeff3fcfffcfc7c7

def z627 : W := mkw 0x042019025878b8a8 0x002100c812c3c5c5 0xdc00398039f8f8f6 0xeee001cc01cfc7c7

def z628 : W := mkw 0x7edfbfefc82838a8 0xbbf6fdff7e4141c5 0x7fffffffc00018e2 0xfbfffffffe0000c7

def z629 : W := mkw 0xecfe3f8ffc1d1d04 0x1f67f1fc7fe0e8e8 0xfcfe3f8ffe1f1f1b 0x7fe7f1fc7ff0f8f8

def z630 : W := mkw 0x0c4611868068a8a8 0x0862308c34034545 0x9c06018e01f8f8f6 0xfce0300c700fc7c7

def z631 : W := mkw 0x0d4ed3be836bebe8 0x486a769df41b5f5f 0xbf1fc7fe07ffffff 0xfdf8fe3ff03fffff

def z632 : W := mkw 0x7add260900000000 0x13d6e93048000000 0x7ffffe0fc0000000 0x7bfffff07e000000

def z633 : W := mkw 0x04021986c82838a8 0x082010cc364141c5 0xdc00398ff9e018e2 0xeee001cc7fcf00c7

def z634 : W := mkw 0xe0b82e097c151504 0x1705c1704be0a8a8 0x60f83e01fe070709 0x0307c1f00ff03838

def z635 : W := mkw 0x0844000000408000 0x0042200000020400 0x1c06000001e0e004 0x20e03000000f0700

def z636 : W := mkw 0xf6003d402ca01482 0x27b001ea016500a4 0xdc00398039e018e2 0xeee001cc01cf00c7

def z637 : W := mkw 0x09f5400037d6c001 0x004faa0001beb600 0x80ffc0003fffe01c 0x1407fe0001ffff00

def z638 : W := mkw 0xf6b03d417cb41486 0x37b581ea0be5a0a4 0x5ce03801f8e00000 0x02e701c00fc70000

def z639 : W := mkw 0x00bac2af501f6924 0x5005d6157a80fb49 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z640 : W := mkw 0x002000025058a828 0x000100001282c541 0x000000000018e014 0x000000000000c700

def z641 : W := mkw 0x850019102fa016c2 0x042800c8817d00b6 0xdc0039803fe01fe3 0xeee001cc01ff00ff

def z642 : W := mkw 0x68f4000034548000 0x0347a00001a2a400 0xfcfe00003fffe01c 0x77e7f00001ffff00

def z643 : W := mkw 0xf7083f5a2fa91fc2 0x27b841fad17d48fe 0xff183ffe3fff1ffb 0xfff8c1fff1fff8ff

def z644 : W := mkw 0x7bfde66937d6c001 0xb3dfef3349beb600 0xffffc6703fffe01c 0x77fffe3381ffff00

def z645 : W := mkw 0xe0202c027c181c00 0x0701016013e0c0e0 0xe0e03e0ffe181f13 0x5f0701f07ff0c0f8

def z646 : W := mkw 0xec663d86fc78bca8 0x0f6331ec37e3c5e5 0xfce63f8ffff8fff7 0xffe731fc7fffc7ff

def z647 : W := mkw 0x0020000034d48001 0x0001000001a6a400 0x0000000038e00000 0x0000000001c70000

def z648 : W := mkw 0x08dfc2af800b6920 0xd846fe157c005b49 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z649 : W := mkw 0x0c46118480000000 0x0862308c24000000 0x1c06018000000000 0x20e0300c00000000

def z650 : W := mkw 0x0008020800010100 0x0000401040000808 0x2018060006070709 0x0100c03000303838

def z651 : W := mkw 0xe0082e0b6c091d04 0x170041705b6048e8 0xe0003e0ffe001f03 0x4f0001f07ff000f8

def z652 : W := mkw 0x7ff5515037f6c2c3 0x23ffaa8a81bfb616 0xffffc1f03fffe0fc 0xf7fffe0f81ffff07

def z653 : W := mkw 0x0008a66900000000 0xb000453348000000 0x0000067000000000 0x0000003380000000

def z654 : W := mkw 0x1f45515003e2c2c3 0x20fa2a8a801f1616 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z655 : W := mkw 0x0964400037d6c001 0x004b220001beb600 0xdce600003fffe01c 0x76e7300001ffff00

def z656 : W := mkw 0xe1b82e1b7fbd1fc6 0x170dc170dbfde8fe 0xe0f83e0fffff1ffb 0xdf07c1f07ffff8ff

def z657 : W := mkw 0xf7203d527fbd1fc6 0x27b901ea93fde8fe 0xff003ff03fff1ffb 0xeff801ff81fff8ff

def z658 : W := mkw 0xe0202c027c1d1d04 0x0701016013e0e8e8 0xe0003e003e1f1f1b 0x4f0001f001f0f8f8

def z659 : W := mkw 0x002208865878b8a8 0x0001104432c3c5c5 0x8006018e39f8f8f6 0xfc00300c71cfc7c7

def z660 : W := mkw 0xffffffefffdfdd05 0xbfffffff7ffefee8 0xffffffffffffff1f 0x7ffffffffffffff8

def z661 : W := mkw 0xfedfbfefc8091d04 0xbff6fdff7e4048e8 0x7fffffffc0001f03 0x7bfffffffe0000f8

def z662 : W := mkw 0x0c4619848860b0a8 0x086230cc24430585 0xdc06398039e0f8e6 0xeee031cc01cf07c7

def z663 : W := mkw 0x0000001200092b60 0x400000009000495b 0x0000000000001fe3 0x80000000000000ff

def z664 : W := mkw 0xe8fd6e0b7c5fdd05 0x1747eb705be2fee8 0xe0fffe0ffe1fff1f 0x5f07fff07ff0fff8

def z665 : W := mkw 0x08ffc2ad9056c001 0x9847fe156c82b600 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z666 : W := mkw 0x01bac2bf531f6b64 0x500dd615fa98fb5b 0xa3ffc7ffc71fffff 0xfd1ffe3ffe38ffff

def z667 : W := mkw 0xf7baffff7fbf7fe6 0x77bdd7fffbfdfbff 0xffffffffffffffff 0xffffffffffffffff

def z668 : W := mkw 0x84003d4008201482 0x242001ea004100a4 0x0000380000000000 0x000001c000000000

def z669 : W := mkw 0xfafd2e0b7c1d1d04 0x17d7e9705be0e8e8 0xfffffe0ffe1f1f1b 0x7ffffff07ff0f8f8

def z670 : W := mkw 0x000ac2ae000b6920 0x4000561570005b49 0x231fc7fe001fe01c 0x7918fe3ff000ff00

def z671 : W := mkw 0x7b45400027c2c001 0x03da2a00013e1600 0xff07c0003fe0e004 0x67f83e0001ff0700

def z672 : W := mkw 0x7399c23827874341 0x439cce11c13c3a1a 0x2319c67006070709 0x0118ce3380303838

def z673 : W := mkw 0x0020080258181800 0x0001004012c0c0c0 0x8000000038181812 0x0400000001c0c0c0

def z674 : W := mkw 0x0cfe1b8fd87db9ac 0x1867f0dc7ec3edcd 0xdcfe398ff9fff8fe 0xfee7f1cc7fcfffc7

def z675 : W := mkw 0x73b0000037940000 0x039d800001bca000 0xfff800003fff0018 0x77ffc00001fff800

def z676 : W := mkw 0x1300000003800000 0x00980000001c0000 0x1f00000001e00000 0x20f80000000f0000

def z677 : W := mkw 0x6cfe3f8fd878b8a8 0x1b67f1fc7ec3c5c5 0xfcfe3f8ff9f8f8f6 0xffe7f1fc7fcfc7c7

def z678 : W := mkw 0x7fdff7fd83034340 0xfbfeffbfec181a1a 0x7fffffffc6070709 0x7bfffffffe303838

def z679 : W := mkw 0x0d665986fffef8a9 0x086b32cc37fff7c5 0xdce6398ffffff8fe 0xfee731cc7fffffc7

def z680 : W := mkw 0x0108c23803034340 0x40084611c0181a1a 0xa319c7f007071feb 0xed18ce3f803838ff

def z681 : W := mkw 0x7200000000000000 0x0390000000000000 0x7f00000000000000 0x63f8000000000000

def z682 : W := mkw 0xf7983f592fa016c2 0x37bcc1fac97d00b6 0xfff83fffffe01fe3 0xffffc1ffffff00ff

def z683 : W := mkw 0x0100400003024000 0x0008020000181200 0x80000000071fe01c 0x040000000038ff00

def z684 : W := mkw 0x0100001003a002c2 0x00080000801d0016 0x0000000001e000e0 0x80000000000f0007

def z685 : W := mkw 0xf398265927850746 0x379cc132c93c283a 0x2318067006070709 0x0118c03380303838

def z686 : W := mkw 0x7300000027800000 0x03980000013c0000 0x2300000006000000 0x0118000000300000

def z687 : W := mkw 0x04221986d83838a8 0x082110cc36c1c1c5 0xc0e0398ff81818f2 0xde0701cc7fc0c0c7

def z688 : W := mkw 0x6000240000000000 0x0300012000000000 0x60003e0000000000 0x4b0001f000000000

def z689 : W := mkw 0xf702fdf42fa276e2 0x67b817efa17d13b7 0xff07fff03fe0ffe7 0xeff83fff81ff07ff

def z690 : W := mkw 0x7bf5000037d48001 0x03dfa80001bea400 0xffe000003fe00000 0x67ff000001ff0000

def z691 : W := mkw 0x0864000010508000 0x0043200000828400 0x00e600000018e014 0x100730000000c700

def z692 : W := mkw 0x85003d502fa016c2 0x242801ea817d00b6 0x80003ff03fe01fe3 0x8c0001ff81ff00ff

def z693 : W := mkw 0x01004012030b6b60 0x4008020090185b5b 0xa31fc000071fffff 0xf518fe000038ffff

def z694 : W := mkw 0x7fdfb7fd83a002c2 0xbbfefdbfec1d0016 0x7fffffffc1e000e0 0xfbfffffffe0f0007

def z695 : W := mkw 0xf7b03d517fb416c6 0x37bd81ea8bfda0b6 0xffe03ff1ffe01fe3 0xefff01ff8fff00ff

def z696 : W := mkw 0xe1b82e1b7f1d1f44 0x170dc170dbf8e8fa 0xe3f83fffff1f1ffb 0xff1fc1fffff8f8ff

def z697 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0x23003ff006001fe3 0x891801ff803000ff

def z698 : W := mkw 0x0846008480000000 0x0842300424000000 0x00e6000fc0000000 0x100730007e000000

def z699 : W := mkw 0x1b65400037d6c001 0x00db2a0001beb600 0x9f07c0003fffe01c 0x24f83e0001ffff00

def z700 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0x031fc1fe011fe0fc 0xb018fe0ff008ff07

def z701 : W := mkw 0x7adf82ac00000000 0x03d6fc1560000000 0x7fffc7fe00000000 0x7bfffe3ff0000000

def z702 : W := mkw 0x7effb7ed90508000 0xbbf7fdbf6c828400 0xfffffffff9f8e014 0x7fffffffffcfc700

def z703 : W := mkw 0x7effb7efd058a828 0xbbf7fdbf7e82c541 0x7fffffffc018e014 0x7bfffffffe00c700

def z704 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0x800007fe071fffff 0x8c00003ff038ffff

def z705 : W := mkw 0x80b82e0b581d1d04 0x1405c1705ac0e8e8 0x00f83e0fc01f1f1b 0x1807c1f07e00f8f8

def z706 : W := mkw 0x7700355003a002c2 0x23b801aa801d0016 0x7f003ff001e000e0 0xebf801ff800f0007

def z707 : W := mkw 0xe1b2ecb57f167664 0x570d9765abf8b3b3 0x43e7f9f1f900e0e4 0xa21f3fcf8fc80707

def z708 : W := mkw 0x08ff82afd05da92c 0x9847fc157e82ed49 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z709 : W := mkw 0x052af7edb7d6c001 0xb82957bf6dbeb600 0x80003fffffffe01c 0x0c0001ffffffff00

def z710 : W := mkw 0x9e6799e6fc1d1d04 0xacf33ccf37e0e8e8 0x9f07c1f03e1f1f1b 0x24f83e0f81f0f8f8

def z711 : W := mkw 0x7edfb7ed80010100 0xbbf6fdbf6c000808 0x7fffffffc6070709 0x7bfffffffe303838

def z712 : W := mkw 0x6098a62900000000 0x1304c53148000000 0x63f9fe7fc0000000 0x5b1fcff3fe000000

def z713 : W := mkw 0xf7913d502fa016c2 0x27bc89ea817d00b6 0xff19fff03fe01fe3 0xeff8cfff81ff00ff

def z714 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0xff1ffff03fe01fe3 0xfff8ffff81ff00ff

def z715 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0x5ce6398ff9e0f8e6 0xaae731cc7fcf07c7

def z716 : W := mkw 0xe0b82e0b7c7d9d8c 0x1705c1705be3ecec 0xe0f83e0ffeff1f1b 0x5f07c1f07ff7f8f8

def z717 : W := mkw 0x812048127fbf7fe6 0x4409024093fdfbff 0x800000003fffffff 0x8400000001ffffff

def z718 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0xe0fe3e0fff1fff1f 0x7f07f1f07ff8fff8

def z719 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0xff063ff03ff8fff7 0xfff831ff81ffc7ff

def z720 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0xffffffffc10018e2 0xfffffffffe0800c7

def z721 : W := mkw 0x840abfbfc8293fec 0x5c2055fdfe4149ff 0x00003fffc0001fe3 0x880001fffe0000ff

def z722 : W := mkw 0x840abfff88293fe2 0xfc2055fffc4149ff 0x00003fffc0001fe3 0x880001fffe0000ff

def z723 : W := mkw 0xfb6624d6f7d8ae6a 0x2fdb3126b7bec573 0x23e6067fc618e715 0x111f3033fe30c738

def z724 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0xffffc7f03fffe01c 0x7ffffe3f81ffff00

def z725 : W := mkw 0xf2b9ae6b7c1d1d04 0xb795cd735be0e8e8 0xa319c6703e1f1f1b 0x0518ce3381f0f8f8

def z726 : W := mkw 0x7edfb7ed8040a028 0xbbf6fdbf6c020501 0x7fffffffc000e004 0x7bfffffffe000700

def z727 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0x60f83e0ffe1f0719 0x1307c1f07ff0f838

def z728 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0xc0e03e0ffe1f1f1b 0x0e0701f07ff0f8f8

def z729 : W := mkw 0x0020080258191900 0x0001004012c0c8c8 0xc0e0380ffe1f1f1b 0x5e0701c07ff0f8f8

def z730 : W := mkw 0xf398e67927874746 0x779cc733c93c3a3a 0x2319c67006070709 0x0118ce3380303838

def z731 : W := mkw 0x72b9ae6b5878b8a8 0xb395cd735ac3c5c5 0xa319c67039f8f8f6 0x8518ce3381cfc7c7

def z732 : W := mkw 0x0c64190258789880 0x006320c812c3c4c4 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z733 : W := mkw 0xe0b82e0b7c1d3d24 0x1705c1705be0e9e9 0xe0f83e0fff1fffff 0xdf07c1f07ff8ffff

def z734 : W := mkw 0x7399e67927874341 0xf39ccf33c93c3a1a 0x2319c67006070709 0x0118ce3380303838

def z735 : W := mkw 0x012048125b7afae8 0x4009024092dbd7d7 0x8000000039f8f8f6 0x8400000001cfc7c7

def z736 : W := mkw 0xe0b8ae2b7c1d1d04 0x1705c5715be0e8e8 0xe3f9fe7ffe1f1f1b 0x5f1fcff3fff0f8f8

def z737 : W := mkw 0xe0b8ae6b7c1d1d04 0xb705c5735be0e8e8 0xe0f83e7ffe1f1f1b 0x5f07c1f3fff0f8f8

def z738 : W := mkw 0x0c661986d87db9ac 0x086330cc36c3edcd 0xdce6398ff9fff8fe 0xfee731cc7fcfffc7

def z739 : W := mkw 0x97003d502fa016c2 0x24b801ea817d00b6 0x9f003ff03fe01fe3 0xacf801ff81ff00ff

def z740 : W := mkw 0x17b8135b53bd0bc6 0x30bdc09ada9de85e 0x1ff801ffc1ff00f8 0xb0ffc00ffe0ff807

def z741 : W := mkw 0x77003d500b2012c0 0x23b801ea80590096 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z742 : W := mkw 0x7e4eb7ec80000000 0x2bf275bf64000000 0x7fffffffc0000000 0x7bfffffffe000000

def z743 : W := mkw 0x09f540001356c001 0x004faa00009ab600 0xffffc0003fffe01c 0x77fffe0001ffff00

def z744 : W := mkw 0x7aff82be34ddab61 0x43d7fc15f1a6ed5b 0x5ce007fe38e01fe3 0x8ae7003ff1c700ff

def z745 : W := mkw 0x812048127fffdfc7 0x0409024093fffefe 0x800000003fffffff 0x8400000001ffffff

def z746 : W := mkw 0x9b4d6e0b4bcbdd05 0x14da6b705a5e5ee8 0x1f07fe0fc1e0ff07 0x28f83ff07e0f07f8

def z747 : W := mkw 0x0964400037d6c001 0x004b220001beb600 0xffffc0003fffe01c 0x77fffe0001ffff00

def z748 : W := mkw 0x7af5400034d6c001 0x03d7aa0001a6b600 0xdcffc00039ffe01c 0x76e7fe0001cfff00

def z749 : W := mkw 0x7edfb7ed80608088 0xbbf6fdbf6c030404 0x7fffffffc0e00000 0x7bfffffffe070000

def z750 : W := mkw 0xe0b8260934150504 0x1705c13049a0a828 0xe0f83e0ffe1f0719 0x5f07c1f07ff0f838

def z751 : W := mkw 0xe0b82e093c141400 0x1705c17049e0a0a0 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z752 : W := mkw 0xf30008102fa016c2 0x07980040817d00b6 0xff0007f03fe01fe3 0xeff8003f81ff00ff

def z753 : W := mkw 0x7edfb7ed80c08001 0xbbf6fdbf6c060400 0x7fffffffc0e00000 0x7bfffffffe070000

def z754 : W := mkw 0x7fd57553830b6b60 0xfbfeabaa9c185b5b 0xdce03801c71fffff 0x86e701c00e38ffff

def z755 : W := mkw 0x010ac2bc03024240 0x00085615e0181212 0xa31fc7fe071fffff 0xfd18fe3ff038ffff

def z756 : W := mkw 0x8cf57d501876d6c3 0x2467abea80c3b6b6 0x00fffff0001fffff 0x9807ffff8000ffff

def z757 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0x7ff9ffffc0000000 0x0bffcffffe000000

def z758 : W := mkw 0xf399e63927874745 0x579ccf31c93c3a3a 0x2319c67006070709 0x0118ce3380303838

def z759 : W := mkw 0x7edfb7ed80408000 0xbbf6fdbf6c020400 0x7fffffffc1e0e004 0x7bfffffffe0f0700

def z760 : W := mkw 0xf6003d50082016c2 0x27b001ea804100b6 0xff003ff039e01fe3 0xeff801ff81cf00ff

def z761 : W := mkw 0x7edfb7ed80050104 0xbbf6fdbf6c002808 0x7fffffffc0070008 0x7bfffffffe003800

def z762 : W := mkw 0x01004012030b6b60 0x4008020090185b5b 0xa31fc7f0071fffff 0xfd18fe3f8038ffff

def z763 : W := mkw 0x7700115027a002c2 0x23b8008a813d0016 0xff0007f03fe01fe3 0xeff8003f81ff00ff

def z764 : W := mkw 0x7bf5644037d6c001 0x23dfab2201beb600 0xffffc6703fffe01c 0x77fffe3381ffff00

def z765 : W := mkw 0xf7913d512fa016c2 0xb7bc89ea897d00b6 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z766 : W := mkw 0x1e4f93ec80000000 0xa8f27c9f64000000 0x7fffffffc0000000 0x7bfffffffe000000

def z767 : W := mkw 0x68dfa6ad80000000 0x9b46fd356c000000 0x63ffffffc0000000 0x7b1ffffffe000000

def z768 : W := mkw 0x7edfb7eda4000000 0xbbf6fdbf6d200000 0xfffffffffe000000 0x7ffffffffff00000

def z769 : W := mkw 0xe0b82e097c151504 0x1705c1704be0a8a8 0x60f83e0ffe070709 0x5b07c1f07ff03838

def z770 : W := mkw 0x0c641902d878b8a8 0x086320c816c3c5c5 0xdce0380ff9f8f8f6 0xdee701c07fcfc7c7

def z771 : W := mkw 0x010ac2bec30b6b68 0x48085615f6185b5b 0xa31fc7ffc71fffff 0xfd18fe3ffe38ffff

def z772 : W := mkw 0xe4003d502c2016c2 0x272001ea816100b6 0xfc003ff03fe01fe3 0xefe001ff81ff00ff

def z773 : W := mkw 0xf7007d502fa256c2 0x27b803ea817d12b6 0xff07fff03fe0ffe7 0xeff83fff81ff07ff

def z774 : W := mkw 0x77935986efae78a9 0x0bbc9acc377d73c5 0x2319f98fc60718ea 0x8918cfcc7e3038c7

def z775 : W := mkw 0xecde378da465a5ac 0x1f66f1bc6d232d2d 0x3c1e078007e7e7ed 0xa1e0f03c003f3f3f

def z776 : W := mkw 0x09f5400037d6c001 0x004faa0001beb600 0xdcffc0003fffe01c 0x76e7fe0001ffff00

def z777 : W := mkw 0x80b80a0b7c1d1d04 0x1405c0505be0e8e8 0xc0f8380ffe1f1f1b 0x5e07c1c07ff0f8f8

def z778 : W := mkw 0x69f440003756c000 0x034fa20001bab600 0xffffc0003fffe01c 0x77fffe0001ffff00

def z779 : W := mkw 0x840abfff48293fe6 0x742055fffa4149ff 0x00003fffc0001fe3 0x880001fffe0000ff

def z780 : W := mkw 0xfedfb7eda4040404 0xbff6fdbf6d202020 0x7fffffffc0000000 0x7bfffffffe000000

def z781 : W := mkw 0x84003d50082016c2 0x242001ea804100b6 0x5c003ff038e01fe3 0x8ae001ff81c700ff

def z782 : W := mkw 0x1e6799e6d878b8a8 0xa8f33ccf36c3c5c5 0x9f07c1f039f8f8f6 0xa4f83e0f81cfc7c7

def z783 : W := mkw 0x0c6799a6d878b8a8 0x88633ccd36c3c5c5 0xdce7f98ff9f8f8f6 0xfee73fcc7fcfc7c7

def z784 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0xe3f83ffffe1f1f1b 0x7f1fc1fffff0f8f8

def z785 : W := mkw 0x1b65400037d6c001 0x00db2a0001beb600 0xbf1fc0003fffe01c 0x75f8fe0001ffff00

def z786 : W := mkw 0xf7007d502fa656c3 0x27b803ea817d32b6 0xff003ff03fe71feb 0xeff801ff81ff38ff

def z787 : W := mkw 0x7af5000034548000 0x03d7a80001a2a400 0xffffc0003fffe01c 0x77fffe0001ffff00

def z788 : W := mkw 0x80282e0b58191d04 0x140141705ac0c8e8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z789 : W := mkw 0x812048127f7fffec 0x4409024093fbffff 0x800000003fffffff 0x8400000001ffffff

def z790 : W := mkw 0x7af5400034d6c001 0x03d7aa0001a6b600 0xfcffc0003effe01c 0x57e7fe0001f7ff00

def z791 : W := mkw 0x6cdeb7ad80000000 0x1b66f5bd6c000000 0x7fffffffc0000000 0x7bfffffffe000000

def z792 : W := mkw 0xe0282e0a7c191d00 0x0701417053e0c8e8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z793 : W := mkw 0x7bd5400027824000 0x03deaa00013c1200 0xffffc0003fffe01c 0x77fffe0001ffff00

def z794 : W := mkw 0x1f47d1f483a262e2 0xe8fa3e8fa41d1317 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z795 : W := mkw 0x85003d502fa016c2 0x242801ea817d00b6 0xdc003ff03fe01fe3 0xeee001ff81ff00ff

def z796 : W := mkw 0x68f540003456c001 0x0347aa0001a2b600 0xfcffc0003fffe01c 0x77e7fe0001ffff00

def z797 : W := mkw 0x85003d500b2016c2 0x242801ea805900b6 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z798 : W := mkw 0xf300245027800642 0x27980122813c0032 0xff0007f03fe01fe3 0xeff8003f81ff00ff

def z799 : W := mkw 0x0d4651948362e2e8 0x486a328ca41b1717 0x1c06018001e0e0e4 0xa0e0300c000f0707

def z800 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0xfce63f8ffff8fff7 0xffe731fc7fffc7ff

def z801 : W := mkw 0x7af540001056c001 0x03d7aa000082b600 0xffffc00039ffe01c 0x77fffe0001cfff00

def z802 : W := mkw 0x086408025878b8a8 0x0043204012c3c5c5 0xdce6380ff9f8f8f6 0xfee731c07fcfc7c7

def z803 : W := mkw 0xe0b02c027c1c1c00 0x0705816013e0e0e0 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z804 : W := mkw 0xfef53d41bcf49483 0xbff7a9ea0de7a4a4 0x5ce03801f8e00000 0x02e701c00fc70000

def z805 : W := mkw 0x80280a0a7c1d1d04 0x0401405053e0e8e8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z806 : W := mkw 0x7391400027864001 0x039c8a00013c3200 0xff1fc0003fffe01c 0x77f8fe0001ffff00

def z807 : W := mkw 0x80282e0b7c1d1d04 0x140141705be0e8e8 0xc0e03e0ffe1f1f1b 0x5e0701f07ff0f8f8

def z808 : W := mkw 0xe0b82e0b7c3d1d84 0x1705c1705be1e8ec 0xe0f83e0fffff1ffb 0xdf07c1f07ffff8ff

def z809 : W := mkw 0xfedfb7eda4050504 0xbff6fdbf6d202828 0x3f1fc7f006070709 0x21f8fe3f80303838

def z810 : W := mkw 0x8c661986fc7dbdac 0x0c6330cc37e3eded 0x9c0601803fffffff 0xa4e0300c01ffffff

def z811 : W := mkw 0x7edfb7eda4840001 0xbbf6fdbf6d242000 0x7fffffffc0000000 0x7bfffffffe000000

def z812 : W := mkw 0x0c461986882838a0 0x086230cc344141c5 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z813 : W := mkw 0xf7903d502fa416c2 0x27bc81ea817d20b6 0xff183ff03fe71feb 0xeff8c1ff81ff38ff

def z814 : W := mkw 0x012048125b1b7b60 0x4009024092d8dbdb 0x800000003f1fffff 0x8400000001f8ffff

def z815 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0xffffc1803ffff8fe 0xfffffe0c01ffffc7

def z816 : W := mkw 0xfbf5645037d6c643 0x27dfab2281beb632 0xffffc7f03fffffff 0xfffffe3f81ffffff

def z817 : W := mkw 0xe0982e0b2c091d00 0x1704c170596048e8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z818 : W := mkw 0x7af5400034d6c001 0x03d7aa0001a6b600 0x7fffc00038ffe01c 0x73fffe0001c7ff00

def z819 : W := mkw 0x1bf5400013d6c001 0x00dfaa00009eb600 0xdfffc00039ffe01c 0x76fffe0001cfff00

def z820 : W := mkw 0xf3002c102f801640 0x07980160817c00b2 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z821 : W := mkw 0xfbf5640137d6c405 0x17dfab2009beb620 0xffffc0003fffe01c 0x77fffe0001ffff00

def z822 : W := mkw 0x1f47d1f483024240 0xe8fa3e8fa4181212 0x1f07c1f000000000 0x20f83e0f80000000

def z823 : W := mkw 0x7edfb7eda4040000 0xbbf6fdbf6d202000 0x7fffffffc6070008 0x7bfffffffe303800

def z824 : W := mkw 0x086440001052c000 0x0043220000829600 0xdcffc00039ffe01c 0x76e7fe0001cfff00

def z825 : W := mkw 0x6098260900010100 0x1304c13048000808 0x60f83e0fc6070709 0x5b07c1f07e303838

def z826 : W := mkw 0xf60affee2cab7da2 0x67b057ff71655bed 0x5c1ff80e38ffe01c 0x12e0ffc071c7ff00

def z827 : W := mkw 0xfbf5644037d6c403 0x27dfab2201beb620 0xffffc0003fffe01c 0x77fffe0001ffff00

def z828 : W := mkw 0x649ab7ed80000000 0xbb24d5bf6c000000 0x63ffffffc0000000 0x7b1ffffffe000000

def z829 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0xa31fc7f0071fffff 0xa518fe3f8038ffff

def z830 : W := mkw 0x1f47d1f483e2c2c3 0xa8fa3e8fa41f1616 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z831 : W := mkw 0x730a82be27892b60 0x43985415f13c495b 0xff0007fe3fe01fe3 0xeff8003ff1ff00ff

def z832 : W := mkw 0x000a82ae00092920 0x0000541570004949 0xa31fc7fe071fffff 0xfd18fe3ff038ffff

def z833 : W := mkw 0xfbf5640037d6c401 0x07dfab2001beb620 0xffffc6003fffe71d 0x77fffe3001ffff38

def z834 : W := mkw 0x89df8abdafa016c2 0x9c4efc55ed7d00b6 0x80ffc00fffe01fe3 0x9407fe007fff00ff

def z835 : W := mkw 0xf7007d502fa256c2 0x27b803ea817d12b6 0xff003ff03fffffff 0xeff801ff81ffffff

def z836 : W := mkw 0x01024096030a6a60 0x00081204b0185353 0xa31fc7fe071fffff 0xfd18fe3ff038ffff

def z837 : W := mkw 0x0c6611849070a0a8 0x0863308c24838505 0xdce6398ff9f8e0f4 0xfee731cc7fcfc707

def z838 : W := mkw 0x85007d500b2256c2 0x242803ea805912b6 0xa31ffff0071fffff 0xfd18ffff8038ffff

def z839 : W := mkw 0x1e4fb7ed80000000 0xb8f27dbf6c000000 0x5fe7ffffc0000000 0x7aff3ffffe000000

def z840 : W := mkw 0xf6003d402c201480 0x27b001ea016100a4 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z841 : W := mkw 0x0d6cdb38db73d3c8 0x486b66d9c6db9e9e 0x7ff9fe71fee70709 0x03ffcff38ff73838

def z842 : W := mkw 0x7adfa6ed80000000 0xbbd6fd376c000000 0x63fffe7fc0000000 0x5b1ffff3fe000000

def z843 : W := mkw 0x0c661984d870b0a8 0x086330cc26c38585 0x5ce6398ff9e0e0e4 0xfae731cc7fcf0707

def z844 : W := mkw 0x60b8260b341d0900 0x1305c13059a0e848 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z845 : W := mkw 0xf7917d502fa656c3 0x27bc8bea817d32b6 0xff1ffff03fffffff 0xfff8ffff81ffffff

def z846 : W := mkw 0x0c6699e6d878b8a8 0xa86334cf36c3c5c5 0xdce639fff9f8f8f6 0xfee731cfffcfc7c7

def z847 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0xdce6380ff9f8f8f6 0x96e731c07fcfc7c7

def z848 : W := mkw 0x0100400003024000 0x0008020000181200 0xff1fc0003fffe01c 0x77f8fe0001ffff00

def z849 : W := mkw 0x850019102fa016c2 0x042800c8817d00b6 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z850 : W := mkw 0x0c4691a480000000 0x0862348d24000000 0x5fe7f9ffc0000000 0x7aff3fcffe000000

def z851 : W := mkw 0x7ed791e480000000 0xabf6bc8f24000000 0x7ffff9ffc0000000 0x7bffffcffe000000

def z852 : W := mkw 0x7adda66900000000 0xb3d6ed3348000000 0x7ffffe7fc0000000 0x7bfffff3fe000000

def z853 : W := mkw 0x040abfffc8293be8 0xf82055fffe4149df 0x00003fffc0001fe3 0x880001fffe0000ff

def z854 : W := mkw 0x1f46d1f483e2e2ea 0x68fa368fa41f1717 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z855 : W := mkw 0xe0b82e0b7c5d9d04 0x1705c1705be2ece8 0xe0f83e0fffffff1f 0x5f07c1f07ffffff8

def z856 : W := mkw 0x0d46d1b483026260 0x486a368da4181313 0x1f07c1f00100e0e4 0xa0f83e0f80080707

def z857 : W := mkw 0x000a82ac00000000 0x0000541560000000 0x63ffffffc0000000 0x7b1ffffffe000000

def z858 : W := mkw 0x812048127ffefeeb 0x0409024093fff7f7 0x800000003fffffff 0x8400000001ffffff

def z859 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0x5fe7ffffc0000000 0x2aff3ffffe000000

def z860 : W := mkw 0xf6003d502ca016c2 0x27b001ea816500b6 0x7f003ff038e01fe3 0xebf801ff81c700ff

def z861 : W := mkw 0xf7003d51afa016c2 0xbfb801ea8d7d00b6 0xff003ff1ffe01fe3 0xeff801ff8fff00ff

def z862 : W := mkw 0x7bf54001b7d6c001 0x9bdfaa000dbeb600 0xffffc001ffffe01c 0x77fffe000fffff00

def z863 : W := mkw 0x08ffc2af905fe921 0xd847fe157c82ff49 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z864 : W := mkw 0x73b0400037964000 0x039d820001bcb200 0xffffc0003fffe01c 0x77fffe0001ffff00

def z865 : W := mkw 0x7bf5400177d6c005 0x13dfaa000bbeb600 0xffffc001ffffe01c 0x77fffe000fffff00

def z866 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0x231fc7fe061fffff 0x9918fe3ff030ffff

def z867 : W := mkw 0x1edfb7ed80000000 0xb8f6fdbf6c000000 0x1fffffffc0000000 0x38fffffffe000000

def z868 : W := mkw 0x7bf5401037d6c241 0x03dfaa0081beb612 0xffffc1f03fffe0fc 0xf7fffe0f81ffff07

def z869 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0xe0f83f8fff1f1ffb 0xff07c1fc7ff8f8ff

def z870 : W := mkw 0x04001910082012c0 0x002000c880410096 0xdc003ff039e01fe3 0xeee001ff81cf00ff

def z871 : W := mkw 0x0102c0b403026260 0x40081605a0181313 0xa31fc7f0071fffff 0xfd18fe3f8038ffff

def z872 : W := mkw 0x0c4eb7ed80000000 0xb86275bf6c000000 0x7fffffffc0000000 0x7bfffffffe000000

def z873 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0xdcffc0003fffe01c 0x16e7fe0001ffff00

def z874 : W := mkw 0x7bf5640137d6c001 0x13dfab2009beb600 0xfffff801ffffe01c 0x77ffffc00fffff00

def z875 : W := mkw 0x7b45400027c2c001 0x03da2a00013e1600 0xff1fc0003fffe01c 0x77f8fe0001ffff00

def z876 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0xe3ffffffc71fffff 0xff1ffffffe38ffff

def z877 : W := mkw 0x840abffec8293fea 0x6c2055fff64149ff 0x00003fffc0001fe3 0x880001fffe0000ff

def z878 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0xffe03fffffe01fe3 0xffff01ffffff00ff

def z879 : W := mkw 0x1f47d1f48362e2e8 0xe8fa3e8fa41b1717 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z880 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0xdce0398ff9f8f8f6 0x8ee701cc7fcfc7c7

def z881 : W := mkw 0x7ed735c480000000 0x2bf6b9ae24000000 0x7fffffffc0000000 0x7bfffffffe000000

def z882 : W := mkw 0xf399e67927864643 0xb79ccf33c93c3232 0x2319c67006070709 0x0118ce3380303838

def z883 : W := mkw 0x010ac2bf830b6b60 0xd8085615fc185b5b 0xa31fc7ffc71fffff 0xfd18fe3ffe38ffff

def z884 : W := mkw 0xfef53d417cf49487 0x37f7a9ea0be7a4a4 0x5ce03801f8e00000 0x02e701c00fc70000

def z885 : W := mkw 0x7edf93ac80000000 0x0bf6fc9d64000000 0x7fffffffc0000000 0x7bfffffffe000000

def z886 : W := mkw 0x7700355027800240 0x23b801aa813c0012 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z887 : W := mkw 0x08ffc2af505fe925 0x5047fe157a82ff49 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z888 : W := mkw 0xe0b82e0b7cdd9d05 0x1705c1705be6ece8 0xe0f83e0ffeff1f1b 0x5f07c1f07ff7f8f8

def z889 : W := mkw 0xfbf5401037d6c643 0x07dfaa0081beb632 0xffffc0003fffe71d 0x77fffe0001ffff38

def z890 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0x5fffc00039ffe01c 0x32fffe0001cfff00

def z891 : W := mkw 0xe0b82e0b7cbd1d86 0x1705c1705be5e8ec 0xe0f83e0ffeff1f1b 0x5f07c1f07ff7f8f8

def z892 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0xbf1fc0003fffe01c 0x25f8fe0001ffff00

def z893 : W := mkw 0x8c661986d879bdac 0x0c6330cc36c3cded 0xdce6398ff9f8fff7 0xfee731cc7fcfc7ff

def z894 : W := mkw 0xfef53d40fcf4948b 0x2ff7a9ea07e7a4a4 0x5ce03801f8e00000 0x02e701c00fc70000

def z895 : W := mkw 0xf7903d502fa016c2 0x27bc81ea817d00b6 0xfff83ff03fe01fe3 0xffffc1ff81ff00ff

def z896 : W := mkw 0x042019025878b8a8 0x002100c812c3c5c5 0xdce0398ff9f8f8f6 0xfee701cc7fcfc7c7

def z897 : W := mkw 0x7eddb76980000000 0xbbf6edbb4c000000 0x7ff9fe7fc0000000 0x5bffcff3fe000000

def z898 : W := mkw 0x0008020a00090900 0x0000401050004848 0xe0f83e0fc61f1f1b 0x5f07c1f07e30f8f8

def z899 : W := mkw 0x012048127ffffbe9 0x4009024093ffffdf 0x800000003fffffff 0x8400000001ffffff

def z900 : W := mkw 0x08ffc2aed05fe929 0x4847fe157682ff49 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z901 : W := mkw 0xe098260b240d0d04 0x1704c13059206868 0xe0f83e0fc61f1f1b 0x5f07c1f07e30f8f8

def z902 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0xffffffffc118e014 0x7ffffffffe08c700

def z903 : W := mkw 0x7bf5401037d6c241 0x03dfaa0081beb612 0xffffc6703fffe71d 0x77fffe3381ffff38

def z904 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0xffffffffc61f0018 0x7ffffffffe30f800

def z905 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0xc0f8380ffe1f1f1b 0x1607c1c07ff0f8f8

def z906 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0xfcf83e0fffff1f1b 0x7fe7c1f07ffff8f8

def z907 : W := mkw 0x7bf54000f7d6c009 0x0bdfaa0007beb600 0xffffc001ffffe01c 0x77fffe000fffff00

def z908 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0xe3fffe0ffe1f1f1b 0x7f1ffff07ff0f8f8

def z909 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0x5f003ff039e01fe3 0xaaf801ff81cf00ff

def z910 : W := mkw 0x0c6611869058a820 0x0863308c3482c541 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z911 : W := mkw 0xe0b82e0b7c3d3dac 0x1705c1705be1e9ed 0xe0f83e0ffe1f1ffb 0xdf07c1f07ff0f8ff

def z912 : W := mkw 0xfedfb7eda4000400 0xbff6fdbf6d200020 0x7fffffffc6000701 0x7bfffffffe300038

def z913 : W := mkw 0x7e47b5e480000000 0xabf23daf24000000 0x7fe7ffffc0000000 0x7bff3ffffe000000

def z914 : W := mkw 0x7bf5640037d6c001 0x03dfab2001beb600 0xfffffe003fffe01c 0x7ffffff001ffff00

def z915 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0x7f003ff03ee01fe3 0x8bf801ff81f700ff

def z916 : W := mkw 0x170019500ba012c2 0x20b800ca805d0096 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z917 : W := mkw 0x00b80a0b581d1904 0x1005c0505ac0e8c8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z918 : W := mkw 0x7ed7b5e580000000 0xbbf6bdaf2c000000 0x5fe7f9ffc0000000 0x7aff3fcffe000000

def z919 : W := mkw 0x769bb7ed80000000 0xbbb4ddbf6c000000 0x63f9ffffc0000000 0x5b1fcffffe000000

def z920 : W := mkw 0xe0982e0b6c0d1d04 0x1704c1705b6068e8 0x60f83e0fc6071f0b 0x5b07c1f07e3038f8

def z921 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0x20f83e0fc61f1f1b 0x1907c1f07e30f8f8

def z922 : W := mkw 0xe0b9ae2b7c1d1d04 0x9705cd715be0e8e8 0xe0f9fe0ffe1f1f1b 0x5f07cff07ff0f8f8

def z923 : W := mkw 0x0c6699a6d878b8a8 0x086334cd36c3c5c5 0xdfe7f9fff9f8f8f6 0xfeff3fcfffcfc7c7

def z924 : W := mkw 0x09f540101356c241 0x004faa00809ab612 0xa3ffc7f0071fffff 0xfd1ffe3f8038ffff

def z925 : W := mkw 0x7bf5644137d6c001 0xb3dfab2209beb600 0xffffc0003fffe01c 0x77fffe0001ffff00

def z926 : W := mkw 0x086ec2ae105be920 0x404376157082df49 0x00ffc00e001fe01c 0x1007fe007000ff00

def z927 : W := mkw 0x7edfb7ed802020a8 0xbbf6fdbf6c010105 0x7fffffffc00000e0 0xfbfffffffe000007

def z928 : W := mkw 0x7699b76900000000 0xb3b4cdbb48000000 0x7ff9ffffc0000000 0x7bffcffffe000000

def z929 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0x7fffc0003effe01c 0x13fffe0001f7ff00

def z930 : W := mkw 0xf399665927874747 0x379ccb32c93c3a3a 0x2319c67006070709 0x0118ce3380303838

def z931 : W := mkw 0x0c4619848860b0a8 0x086230cc24430585 0xdce6398ff9e0f8e6 0xfee731cc7fcf07c7

def z932 : W := mkw 0x7b64400037d2c000 0x03db220001be9600 0xffffc0003fffe01c 0x77fffe0001ffff00

def z933 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0xff183ff03fff1ffb 0xfff8c1ff81fff8ff

def z934 : W := mkw 0x7edd374900000000 0x33f6e9ba48000000 0x7fffffffc0000000 0x7bfffffffe000000

def z935 : W := mkw 0x7edfb7ed80002020 0xbbf6fdbf6c000101 0x7fffffffc100e0e4 0xfbfffffffe080707

def z936 : W := mkw 0x1bf5400037d6c001 0x00dfaa0001beb600 0x9fffc0003fffe01c 0x34fffe0001ffff00

def z937 : W := mkw 0x80b82e0b581d1d04 0x1405c1705ac0e8e8 0xa0f83e0fc61f1f1b 0x5d07c1f07e30f8f8

def z938 : W := mkw 0x0108421a030b4b40 0x00084210d0185a5a 0xa31fc7fe071fffff 0xfd18fe3ff038ffff

def z939 : W := mkw 0xf6003d502ca016c2 0x27b001ea816500b6 0xdc003ff039e01fe3 0xeee001ff81cf00ff

def z940 : W := mkw 0x7adfa6ad00000000 0x13d6fd3568000000 0x7fffffffc0000000 0x7bfffffffe000000

def z941 : W := mkw 0x7320400037d6c001 0x0399020001beb600 0xff1fc0003fffe01c 0x77f8fe0001ffff00

def z942 : W := mkw 0x010ac2be030b6b60 0x40085615f0185b5b 0xff1fc7fe3fffffff 0xfff8fe3ff1ffffff

def z943 : W := mkw 0xf7003d516fa016c6 0x37b801ea8b7d00b6 0xff003ff1ffe01fe3 0xeff801ff8fff00ff

def z944 : W := mkw 0x60b8260b501d0904 0x1305c1305a80e848 0xe0f83e0fc61f1f1b 0x5f07c1f07e30f8f8

def z945 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0x23ffffffc0000000 0x191ffffffe000000

def z946 : W := mkw 0x840abfefc8293dac 0xbc2055ff7e4149ed 0x00003fffc0001fe3 0x880001fffe0000ff

def z947 : W := mkw 0x812048127fdfff65 0x4409024093fefffb 0x800000003fffffff 0x8400000001ffffff

def z948 : W := mkw 0x730ac2ae278b6920 0x43985615713c5b49 0xff1fc00e3fffe01c 0x77f8fe0071ffff00

def z949 : W := mkw 0xfef53d41fc74948c 0xbff7a9ea0fe3a4a4 0x5ce03801f8e00000 0x02e701c00fc70000

def z950 : W := mkw 0xf6003d502ca016c2 0x27b001ea816500b6 0xfc003ff03ee01fe3 0xcfe001ff81f700ff

def z951 : W := mkw 0x7bf5405037d6c243 0x23dfaa0281beb612 0xffffc0703fffe01c 0x77fffe0381ffff00

def z952 : W := mkw 0x812048127ffbffea 0x4409024093ffdfff 0x800000003fffffff 0x8400000001ffffff

def z953 : W := mkw 0x812048127f1f5f44 0x4409024093f8fafa 0x800000003e1f1f1b 0x0400000001f0f8f8

def z954 : W := mkw 0x1f4751d483e2e2eb 0x28fa3a8ea41f1717 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z955 : W := mkw 0xe0b82e0b7c1d1d04 0x1705c1705be0e8e8 0x60f83e0ffe071f0b 0x0b07c1f07ff038f8

def z956 : W := mkw 0xf7003d50efa016ca 0x2fb801ea877d00b6 0xff003ff1ffe01fe3 0xeff801ff8fff00ff

def z957 : W := mkw 0x040a9baec82939a8 0x482054dd764149cd 0x0000398fc00018e2 0x880001cc7e0000c7

def z958 : W := mkw 0x7edfb7ed80200080 0xbbf6fdbf6c010004 0x7fffffffc1e000e0 0xfbfffffffe0f0007

def z959 : W := mkw 0xf7903d512fa016c2 0x37bc81ea897d00b6 0xffe03ff1ffe01fe3 0xefff01ff8fff00ff

def z960 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0x5ffff9ffc0000000 0x32ffffcffe000000

def z961 : W := mkw 0xe0b82e0b7c5dbd2c 0x1705c1705be2ede9 0xe0f83e0ffe1fff1f 0x5f07c1f07ff0fff8

def z962 : W := mkw 0xf2b82e4b7c1d1d04 0x3795c1725be0e8e8 0xe3f83e7ffe1f1f1b 0x5f1fc1f3fff0f8f8

def z963 : W := mkw 0x0cdfb7ed80000000 0xb866fdbf6c000000 0x23ffffffc0000000 0x791ffffffe000000

def z964 : W := mkw 0xf2b82e0b7c1d1d04 0x1795c1705be0e8e8 0xfff83e0ffe1f1f1b 0x7fffc1f07ff0f8f8

def z965 : W := mkw 0xe0b02c037c1d1d04 0x170581601be0e8e8 0xc0e0380ffe1f1f1b 0x5e0701c07ff0f8f8

def z966 : W := mkw 0x086608865858b820 0x0043304432c2c5c1 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z967 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0xffe63ffff9f8f8f6 0xffff31ffffcfc7c7

def z968 : W := mkw 0xe0b008027c1d1d04 0x0705804013e0e8e8 0xe0f8380ffe1f1f1b 0x5f07c1c07ff0f8f8

def z969 : W := mkw 0xfedfb7eda4800402 0xbff6fdbf6d240020 0x7fffffffc0000000 0x7bfffffffe000000

def z970 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0x7ffffe7fc0000000 0x13fffff3fe000000

def z971 : W := mkw 0x1f47d1b483e2e2e9 0x48fa3e8da41f1717 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z972 : W := mkw 0x770019102fa012c0 0x03b800c8817d0096 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z973 : W := mkw 0xf399e67927834742 0xf79ccf33c93c1a3a 0x2319c67006070709 0x0118ce3380303838

def z974 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0xbf0007f03fe01fe3 0xa5f8003f81ff00ff

def z975 : W := mkw 0x0c66198498709080 0x086330cc24c38484 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z976 : W := mkw 0x729ba6ed00000000 0xb394dd3768000000 0x63ffffffc0000000 0x7b1ffffffe000000

def z977 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0xfcfe398ffffff8fe 0xffe7f1cc7fffffc7

def z978 : W := mkw 0x97003d500ba016c2 0x24b801ea805d00b6 0xdf003ff039e01fe3 0xeef801ff81cf00ff

def z979 : W := mkw 0x04221986583838a0 0x002110cc32c1c1c5 0xdce6398ff9f8f8f6 0xfee731cc7fcfc7c7

def z980 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0xfffff98ff9f8f8f6 0xffffffcc7fcfc7c7

def z981 : W := mkw 0xf2b82e4b7c9d1d06 0x3795c1725be4e8e8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z982 : W := mkw 0xf7007d502fa256c2 0x27b803ea817d12b6 0xff19fff03fe71feb 0xeff8cfff81ff38ff

def z983 : W := mkw 0xe0982e092c051504 0x1704c170496028a8 0xe0f83e0ffe071f0b 0x5f07c1f07ff038f8

def z984 : W := mkw 0x60b80a0a7c1d1900 0x0305c05053e0e8c8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z985 : W := mkw 0x1f47d1f483c2e261 0xe8fa3e8fa41e1713 0x1f07c1f001e0e0e4 0xa0f83e0f800f0707

def z986 : W := mkw 0x7bf5401037d6c241 0x03dfaa0081beb612 0xffffc0003fffffff 0xf7fffe0001ffffff

def z987 : W := mkw 0x7edfb7ed80a00082 0xbbf6fdbf6c050004 0x7fffffffc0e00000 0x7bfffffffe070000

def z988 : W := mkw 0x0108c23803034340 0x40084611c0181a1a 0xa31fc7f0071fffff 0xfd18fe3f8038ffff

def z989 : W := mkw 0xf7913d502fa416c3 0x27bc89ea817d20b6 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z990 : W := mkw 0xe0202c027c1d1d04 0x0701016013e0e8e8 0xe0e03e0ffe1f1f1b 0x5f0701f07ff0f8f8

def z991 : W := mkw 0x040a9bbe08293be0 0x402054ddf04149df 0x00003ffe00001fe3 0x880001fff00000ff

def z992 : W := mkw 0x7bf540001352c000 0x03dfaa00009a9600 0xffffc0003fffe01c 0x77fffe0001ffff00

def z993 : W := mkw 0xf2b92e4b7c1d1d04 0xb795c9725be0e8e8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z994 : W := mkw 0xf7903d512fa416c6 0x37bc81ea897d20b6 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z995 : W := mkw 0xe0982e0b48091d04 0x1704c1705a4048e8 0xe0f83e0fc61f1f1b 0x5f07c1f07e30f8f8

def z996 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0xffffc6003fffff1f 0x7ffffe3001fffff8

def z997 : W := mkw 0x0100001003000240 0x0008000080180012 0xff0007f03fe01fe3 0xeff8003f81ff00ff

def z998 : W := mkw 0xf2b92e0b7c1d1d04 0x1795c9705be0e8e8 0xe3f9fe0ffe1f1f1b 0x5f1fcff07ff0f8f8

def z999 : W := mkw 0xe0b8260b741d0d04 0x1705c1305ba0e868 0x60f83e0fc61f0719 0x5b07c1f07e30f838

def z1000 : W := mkw 0x010ac2bf430b6b64 0x50085615fa185b5b 0xa31fc7ffc71fffff 0xfd18fe3ffe38ffff

def z1001 : W := mkw 0xfedfb7ed80010504 0xbff6fdbf6c000828 0x7fffffffc0000701 0x7bfffffffe000038

def z1002 : W := mkw 0x60b82e0b58191900 0x1305c1705ac0c8c8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z1003 : W := mkw 0x08fec2afd05fe92c 0x5847f6157e82ff49 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z1004 : W := mkw 0x7edfb7eda4800000 0xbbf6fdbf6d240000 0x7ffffffff8e00000 0x7bffffffffc70000

def z1005 : W := mkw 0xf2b82e0b7c9d1d04 0x1795c1705be4e8e8 0xfcf83e0ffeff1f1b 0x5fe7c1f07ff7f8f8

def z1006 : W := mkw 0x7bf5400037d6c001 0x03dfaa0001beb600 0xfffff80fffffe01c 0x7fffffc07fffff00

def z1007 : W := mkw 0x08ffc2afd05be928 0xd847fe157e82df49 0x00ffc00fc01fe01c 0x1007fe007e00ff00

def z1008 : W := mkw 0x086e82aed059a928 0x484374157682cd49 0x00e6000fc018e014 0x100730007e00c700

def z1009 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0xfffffffff9e00000 0x7fffffffffcf0000

def z1010 : W := mkw 0x08f540001056c001 0x0047aa000082b600 0x5cffc00038ffe01c 0x12e7fe0001c7ff00

def z1011 : W := mkw 0x0cdf93ad80000000 0x9866fc9d6c000000 0x7fffffffc0000000 0x7bfffffffe000000

def z1012 : W := mkw 0x0c661986d878b8a8 0x086330cc36c3c5c5 0x5ce6398ff9f8e0f4 0xb2e731cc7fcfc707

def z1013 : W := mkw 0xf2b92e0b7c9d1d05 0x1795c9705be4e8e8 0xe0f83e0ffe1f1f1b 0x5f07c1f07ff0f8f8

def z1014 : W := mkw 0x7edfb7ed80000000 0xbbf6fdbf6c000000 0xffffffffc6001f03 0x7ffffffffe3000f8

def z1015 : W := mkw 0x769ab7ed00000000 0x33b4d5bf68000000 0x7fffffffc0000000 0x7bfffffffe000000

def z1016 : W := mkw 0xf7017d502fa256c3 0x27b80bea817d12b6 0xff01fff03fe01fe3 0xeff80fff81ff00ff

def z1017 : W := mkw 0x80b82e0b7c1d1d04 0x1405c1705be0e8e8 0x80f83e0ffe1f1f1b 0x1c07c1f07ff0f8f8

def z1018 : W := mkw 0xf7003d502fa016c2 0x27b801ea817d00b6 0xdc003ff03fe01fe3 0x8ee001ff81ff00ff

def z1019 : W := mkw 0x1b65400013d2c001 0x00db2a00009e9600 0xffffc0003fffe01c 0x77fffe0001ffff00

def z1020 : W := mkw 0x1edf93ed80000000 0xb8f6fc9f6c000000 0x5ffff9ffc0000000 0x7affffcffe000000

def z1021 : W := mkw 0x0c661986d879b9a8 0x086330cc36c3cdcd 0xdce6398fffffffff 0xfee731cc7fffffff

def z1022 : W := mkw 0xe5003d102f2016c0 0x072801e8817900b6 0xff003ff03fe01fe3 0xeff801ff81ff00ff

def z1023 : W := mkw 0x970019502fa016c2 0x24b800ca817d00b6 0xbf0007f03fe01fe3 0xedf8003f81ff00ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z7,z8,z4,z5,z6]),(0,[z9,z1,z2,z10,z8,z5,z6]),(0,[z1,z2,z10,z11,z8,z5,z6]),(0,[z1,z2,z8,z4,z12,z6,z13])],[(0,[z14,z1,z2,z15,z8,z4,z6]),(0,[z1,z16,z2,z8,z3,z4,z5]),(0,[z1,z17,z2,z18,z4,z5,z6]),(1,[z1,z2,z8,z4,z19,z6]),(0,[z1,z20,z2,z8,z4,z5,z6])],[(0,[z21,z1,z22,z2,z4,z5,z6]),(0,[z23,z1,z24,z2,z8,z4,z5]),(0,[z1,z2,z8,z4,z5,z25,z6])],[(0,[z1,z2,z8,z4,z5,z26,z6]),(0,[z1,z2,z18,z8,z4,z5,z27])],[(0,[z1,z2,z8,z8,z4,z5,z6]),(0,[z1,z28,z2,z8,z4,z5,z6]),(0,[z29,z1,z2,z8,z4,z5,z6]),(0,[z30,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z31,z8,z4,z5,z6]),(0,[z1,z32,z33,z2,z8,z5,z6]),(0,[z1,z34,z2,z35,z8,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z36]),(0,[z1,z2,z8,z4,z5,z6,z37]),(1,[z1,z2,z38,z4,z5,z6]),(0,[z1,z2,z8,z4,z39,z5,z6]),(0,[z1,z17,z40,z2,z4,z5,z6])],[(0,[z1,z41,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z42,z5,z6]),(0,[z43,z1,z2,z8,z4,z44,z6]),(0,[z1,z2,z8,z4,z5,z6,z45]),(0,[z1,z46,z2,z8,z4,z5,z6]),(0,[z1,z2,z47,z8,z4,z5,z6])],[(0,[z48,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z49,z5,z6]),(0,[z1,z50,z2,z8,z4,z5,z6]),(0,[z1,z2,z51,z8,z4,z5,z6])]],
   [[(0,[z1,z2,z52,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z53,z5,z6])],[(0,[z1,z2,z54,z8,z5,z55,z6]),(0,[z1,z2,z8,z4,z5,z6,z56]),(0,[z1,z57,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z58,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z36])],[(0,[z59,z1,z15,z8,z4,z5,z6]),(1,[z1,z60,z2,z4,z5,z6]),(0,[z1,z2,z8,z4,z61,z5,z6]),(0,[z1,z33,z2,z62,z8,z5,z6])],[(0,[z1,z60,z2,z8,z4,z5,z6]),(0,[z1,z2,z63,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z64,z5,z6]),(0,[z21,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z65,z8,z4,z5]),(0,[z1,z2,z66,z8,z4,z5,z6]),(0,[z1,z67,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z68,z6]),(0,[z1,z2,z8,z4,z5,z6,z69]),(0,[z1,z2,z8,z4,z70,z5,z6])],[(0,[z71,z43,z1,z2,z8,z4,z6]),(0,[z1,z72,z2,z8,z4,z5,z6]),(0,[z73,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z11,z8,z74,z5,z6]),(0,[z75,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z76,z8,z4,z5,z6]),(0,[z1,z2,z77,z8,z4,z78,z6])],[(0,[z79,z1,z2,z8,z4,z5,z6]),(0,[z1,z17,z2,z4,z80,z5,z6]),(0,[z1,z81,z2,z8,z4,z82,z6]),(0,[z1,z83,z2,z8,z4,z5,z6]),(0,[z1,z84,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z85,z6]),(0,[z1,z34,z2,z8,z86,z5,z6]),(1,[z87,z1,z2,z88,z8,z4])],[(0,[z1,z2,z8,z4,z5,z6,z89]),(0,[z1,z2,z8,z4,z5,z6,z90])]],
   [[(0,[z1,z91,z8,z4,z74,z5,z6]),(1,[z1,z24,z8,z4,z5,z92]),(0,[z93,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z94,z5,z6])],[(0,[z1,z2,z95,z8,z4,z5,z6]),(0,[z1,z2,z96,z8,z4,z5,z6]),(0,[z97,z2,z8,z4,z98,z5,z6]),(1,[z1,z2,z8,z4,z99,z6])],[(0,[z1,z2,z8,z100,z4,z5,z6]),(1,[z101,z102,z8,z4,z5,z6]),(0,[z1,z2,z103,z8,z4,z5,z6]),(0,[z104,z1,z2,z8,z4,z5,z6]),(1,[z105,z2,z8,z106,z5,z6]),(0,[z1,z2,z38,z4,z5,z6,z107]),(0,[z1,z2,z8,z4,z108,z5,z6]),(0,[z1,z109,z2,z8,z4,z5,z6])],[(0,[z1,z18,z8,z4,z80,z5,z6]),(0,[z1,z2,z8,z4,z110,z5,z6]),(0,[z1,z2,z8,z4,z82,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z111]),(0,[z1,z2,z8,z4,z112,z5,z6]),(0,[z1,z2,z8,z4,z113,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z114]),(0,[z1,z2,z8,z44,z5,z6,z115])],[(0,[z116,z1,z2,z8,z4,z5,z6]),(0,[z1,z117,z2,z8,z4,z5,z6]),(0,[z1,z118,z2,z8,z4,z119,z5]),(0,[z1,z2,z120,z8,z4,z5,z6])],[(0,[z101,z1,z2,z8,z4,z5,z6]),(0,[z121,z1,z122,z2,z8,z5,z6]),(0,[z43,z1,z8,z4,z5,z123,z6]),(0,[z1,z118,z8,z4,z5,z124,z6]),(0,[z1,z2,z125,z8,z4,z5,z6]),(0,[z1,z2,z126,z8,z4,z5,z6])]],
   [[(0,[z1,z40,z2,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z127,z6])],[(0,[z1,z2,z128,z8,z4,z5,z6]),(0,[z1,z2,z129,z8,z4,z5,z6]),(0,[z1,z130,z2,z8,z4,z5,z6])],[(0,[z131,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z132,z5,z6]),(0,[z133,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z134,z5,z6])],[(0,[z1,z2,z8,z4,z4,z5,z6]),(0,[z105,z1,z2,z8,z106,z5,z6]),(0,[z1,z2,z135,z8,z4,z5,z6])],[(0,[z102,z2,z15,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z136,z6]),(0,[z1,z2,z8,z4,z5,z6,z137]),(0,[z1,z2,z8,z4,z5,z138,z6])],[(0,[z9,z1,z2,z8,z4,z139,z6]),(0,[z140,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z141,z5,z6])],[(0,[z1,z2,z142,z8,z4,z5,z6]),(0,[z143,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z144,z4,z5,z6,z145]),(0,[z1,z2,z146,z8,z4,z5,z6])],[(0,[z0,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z147]),(1,[z1,z2,z77,z4,z78,z6])]],
   [[(0,[z1,z2,z8,z4,z5,z148,z6]),(0,[z1,z2,z8,z4,z149,z5,z6]),(0,[z1,z2,z8,z4,z150,z5,z6])],[(0,[z1,z2,z8,z4,z151,z5,z6]),(0,[z1,z2,z8,z4,z5,z152,z6]),(0,[z1,z2,z153,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z86,z5,z6])],[(0,[z21,z2,z8,z4,z5,z154,z6]),(0,[z1,z2,z8,z4,z5,z5,z6]),(0,[z155,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z156]),(0,[z1,z2,z35,z8,z4,z86,z5]),(0,[z1,z2,z157,z8,z4,z5,z6])],[(0,[z1,z2,z158,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z159]),(1,[z1,z2,z8,z4,z5,z27]),(0,[z1,z2,z8,z4,z5,z6,z160]),(0,[z1,z2,z11,z8,z4,z5,z6]),(0,[z1,z2,z161,z8,z4,z5,z6])],[(0,[z1,z81,z8,z4,z82,z5,z6]),(1,[z162,z2,z8,z4,z5,z6])],[(0,[z1,z122,z2,z8,z74,z5,z6]),(0,[z1,z2,z163,z8,z4,z5,z6])],[(0,[z1,z164,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z165,z5,z6]),(0,[z166,z1,z2,z8,z4,z5,z6]),(0,[z167,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z168,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z154,z6]),(1,[z1,z2,z35,z8,z5,z169])]],
   [[(0,[z1,z2,z170,z8,z4,z5,z6]),(0,[z2,z171,z8,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z27]),(0,[z9,z1,z2,z8,z4,z5,z6]),(0,[z1,z172,z2,z8,z4,z5,z6])],[(0,[z1,z2,z173,z8,z4,z5,z6]),(0,[z1,z2,z174,z8,z4,z5,z6]),(0,[z1,z2,z175,z8,z4,z5,z6]),(0,[z176,z1,z2,z8,z4,z5,z6])],[(0,[z21,z1,z2,z8,z4,z5,z6]),(0,[z1,z177,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z178]),(0,[z1,z2,z163,z4,z5,z6,z36]),(0,[z1,z2,z8,z4,z179,z5,z6]),(0,[z1,z2,z8,z4,z12,z5,z13])],[(0,[z1,z180,z2,z8,z4,z5,z6]),(0,[z1,z2,z181,z8,z4,z5,z6])],[(0,[z182,z1,z2,z8,z4,z5,z6]),(0,[z23,z1,z2,z8,z4,z5,z107]),(0,[z183,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z184,z5,z6]),(0,[z185,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z186,z8,z4,z5,z6]),(0,[z1,z2,z88,z8,z4,z12,z5])],[(0,[z1,z2,z8,z4,z5,z6,z187]),(0,[z1,z188,z2,z8,z4,z5,z6]),(0,[z79,z1,z118,z2,z8,z4,z5]),(0,[z1,z2,z38,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z189,z6]),(0,[z1,z40,z2,z8,z4,z119,z5])],[(0,[z0,z1,z17,z2,z4,z5,z6]),(0,[z1,z2,z8,z190,z4,z5,z6]),(0,[z191,z1,z2,z8,z4,z5,z6])],[(0,[z1,z1,z2,z8,z4,z5,z6]),(0,[z192,z1,z2,z8,z4,z5,z6]),(0,[z21,z1,z2,z8,z4,z5,z193]),(0,[z1,z2,z8,z4,z5,z6,z194])]],
   [[(0,[z71,z1,z2,z10,z8,z4,z6]),(0,[z1,z2,z8,z4,z5,z19,z6]),(0,[z1,z195,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z196,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z169])],[(0,[z1,z2,z197,z8,z4,z5,z6]),(0,[z1,z118,z2,z8,z4,z5,z36]),(0,[z1,z2,z8,z4,z5,z198,z6]),(0,[z1,z199,z2,z8,z4,z5,z6])],[(0,[z101,z1,z15,z8,z4,z5,z6]),(0,[z1,z2,z200,z8,z4,z5,z6]),(0,[z105,z2,z8,z106,z4,z5,z6]),(0,[z1,z2,z201,z8,z4,z5,z6]),(0,[z1,z2,z202,z8,z4,z5,z6]),(0,[z1,z2,z203,z8,z4,z5,z6]),(0,[z1,z2,z35,z8,z4,z5,z169]),(0,[z1,z2,z8,z86,z5,z6,z169])],[(0,[z1,z204,z2,z8,z4,z5,z6])],[(0,[z1,z205,z2,z8,z4,z5,z6]),(0,[z206,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z207,z4,z5,z6])],[(0,[z1,z2,z8,z4,z208,z5,z6]),(1,[z1,z2,z8,z4,z5,z209]),(0,[z79,z1,z40,z2,z8,z4,z5]),(0,[z1,z210,z2,z8,z4,z5,z6])],[(0,[z1,z2,z211,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z212,z5,z6]),(0,[z1,z213,z2,z8,z4,z5,z6]),(0,[z1,z2,z163,z8,z4,z5,z36])],[(0,[z1,z2,z8,z4,z5,z6,z214]),(1,[z1,z2,z215,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z123,z6]),(0,[z1,z81,z2,z8,z4,z44,z6]),(0,[z1,z40,z2,z8,z4,z5,z6]),(1,[z1,z2,z163,z4,z5,z36]),(0,[z1,z2,z8,z4,z216,z5,z6]),(0,[z217,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z12,z5,z6])]],
   [[(0,[z97,z1,z81,z2,z8,z4,z6]),(0,[z1,z2,z11,z8,z4,z123,z6])],[(0,[z1,z2,z8,z4,z5,z6,z218]),(0,[z1,z2,z8,z4,z5,z219,z6]),(0,[z21,z1,z17,z2,z4,z5,z6]),(0,[z121,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z220,z5,z55,z6]),(0,[z1,z2,z221,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z222]),(0,[z1,z2,z8,z4,z223,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z209]),(0,[z1,z2,z4,z49,z5,z6,z107]),(0,[z1,z2,z8,z224,z4,z5,z6])],[(0,[z101,z102,z2,z8,z4,z5,z6]),(1,[z1,z2,z8,z4,z5,z193]),(0,[z23,z1,z2,z8,z4,z5,z6]),(0,[z1,z24,z2,z8,z4,z5,z124]),(1,[z1,z2,z4,z5,z6,z56])],[(0,[z1,z2,z8,z4,z5,z6,z225]),(0,[z1,z17,z2,z8,z4,z5,z6]),(0,[z1,z32,z33,z2,z4,z5,z6])],[(0,[z1,z2,z35,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z226,z6]),(0,[z1,z227,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z228,z5,z6])]],
   [[(0,[z1,z2,z8,z4,z229,z5,z6]),(0,[z1,z2,z8,z230,z4,z5,z6]),(0,[z1,z2,z8,z4,z231,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z232]),(0,[z1,z2,z8,z4,z233,z5,z6]),(1,[z1,z2,z10,z8,z44,z6])],[(0,[z1,z17,z2,z4,z5,z6,z36]),(0,[z1,z2,z8,z4,z5,z234,z6])],[(0,[z235,z1,z2,z8,z4,z5,z6]),(1,[z121,z2,z8,z229,z5,z6]),(0,[z1,z2,z8,z4,z236,z5,z6]),(0,[z1,z2,z8,z4,z5,z237,z6])],[(0,[z1,z2,z8,z4,z238,z5,z6]),(0,[z1,z239,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z240,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z241,z6]),(0,[z1,z2,z242,z8,z4,z5,z6]),(0,[z243,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z244,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z245,z6])],[(0,[z79,z1,z2,z246,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z247,z6]),(0,[z1,z2,z91,z8,z4,z5,z6])],[(0,[z71,z2,z8,z4,z5,z55,z6]),(0,[z248,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z249,z8,z4,z5,z6])]],
   [[(0,[z1,z250,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z215,z4,z5,z6]),(0,[z1,z2,z8,z4,z251,z5,z6]),(0,[z1,z40,z2,z8,z4,z5,z36]),(0,[z1,z2,z252,z8,z4,z5,z6])],[(0,[z1,z16,z2,z8,z4,z5,z6]),(0,[z253,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z254,z6])],[(0,[z255,z1,z2,z8,z4,z5,z6]),(0,[z121,z2,z8,z4,z229,z5,z6]),(0,[z1,z256,z2,z8,z4,z5,z6])],[(0,[z257,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z258,z8,z4,z5,z6]),(0,[z1,z2,z259,z8,z4,z5,z6])],[(0,[z260,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z119,z5,z107])],[(0,[z121,z105,z2,z8,z4,z5,z6]),(0,[z97,z1,z2,z8,z4,z5,z6]),(0,[z261,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z262]),(0,[z1,z2,z8,z4,z5,z6,z263])],[(0,[z1,z264,z2,z8,z4,z5,z6]),(0,[z1,z2,z265,z8,z4,z5,z6]),(0,[z1,z266,z2,z8,z4,z5,z6])]],
   [[(0,[z267,z1,z2,z8,z4,z5,z6]),(0,[z1,z122,z2,z91,z8,z5,z6]),(0,[z1,z2,z8,z4,z268,z5,z6])],[(0,[z269,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z82,z5,z6,z45]),(0,[z1,z2,z270,z8,z4,z5,z6])],[(0,[z1,z271,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z163,z4,z5,z6]),(0,[z79,z1,z2,z215,z4,z5,z6]),(0,[z272,z1,z2,z8,z4,z5,z6]),(0,[z1,z32,z2,z62,z4,z5,z6]),(0,[z1,z2,z35,z8,z5,z6,z169])],[(0,[z1,z102,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z273]),(0,[z121,z1,z2,z8,z44,z5,z6]),(0,[z1,z2,z274,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z275,z5,z6]),(0,[z1,z2,z4,z5,z124,z6,z56]),(0,[z1,z2,z8,z4,z276,z5,z6])],[(0,[z1,z2,z8,z4,z277,z5,z6]),(0,[z71,z1,z2,z8,z4,z55,z6]),(0,[z1,z2,z278,z8,z4,z5,z6]),(1,[z79,z2,z8,z4,z5,z107]),(0,[z1,z2,z91,z8,z4,z19,z6])],[(0,[z1,z2,z8,z4,z279,z5,z6]),(0,[z1,z2,z8,z4,z280,z5,z6]),(0,[z1,z2,z281,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z282])],[(0,[z1,z283,z2,z8,z4,z5,z6]),(0,[z1,z2,z284,z8,z4,z5,z6]),(0,[z1,z2,z8,z285,z4,z5,z6]),(0,[z1,z122,z2,z10,z8,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z115])],[(0,[z1,z2,z8,z4,z286,z5,z6]),(0,[z1,z2,z8,z4,z5,z287,z6]),(0,[z1,z288,z2,z8,z4,z5,z6]),(0,[z1,z118,z2,z8,z4,z5,z92]),(0,[z1,z2,z11,z8,z4,z6,z115]),(0,[z1,z2,z8,z4,z5,z6,z289])]],
   [[(0,[z1,z2,z290,z8,z4,z5,z6])],[(0,[z1,z2,z8,z291,z4,z5,z6]),(0,[z1,z2,z292,z8,z4,z5,z6]),(0,[z293,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z294,z4,z5,z6]),(0,[z1,z2,z8,z4,z295,z5,z6]),(0,[z23,z1,z118,z2,z8,z4,z5]),(0,[z1,z296,z2,z8,z4,z5,z6]),(0,[z1,z2,z144,z8,z4,z5,z6]),(0,[z1,z297,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z298,z5,z6]),(0,[z1,z2,z8,z4,z119,z5,z6]),(0,[z1,z2,z8,z4,z5,z299,z6]),(0,[z1,z300,z2,z8,z4,z5,z6])],[(0,[z1,z301,z2,z8,z4,z5,z6]),(0,[z79,z1,z2,z8,z4,z5,z154]),(0,[z302,z1,z2,z8,z4,z5,z6])],[(0,[z21,z1,z2,z163,z4,z5,z6]),(0,[z1,z2,z8,z4,z303,z5,z6]),(0,[z1,z2,z304,z8,z4,z5,z6]),(0,[z1,z2,z305,z8,z4,z5,z6])],[(0,[z14,z1,z2,z8,z4,z5,z6]),(0,[z121,z1,z2,z8,z229,z5,z6]),(0,[z1,z2,z306,z8,z4,z5,z6]),(0,[z1,z17,z18,z8,z4,z5,z6]),(0,[z307,z1,z2,z8,z4,z5,z6])],[(0,[z2,z8,z4,z5,z154,z6,z107]),(0,[z1,z2,z8,z4,z308,z5,z6]),(0,[z1,z2,z309,z8,z4,z5,z6])]],
   [[(0,[z1,z310,z2,z8,z4,z5,z6]),(0,[z1,z2,z91,z8,z44,z5,z6])],[(0,[z1,z311,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z312])],[(0,[z1,z2,z8,z313,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z314,z6]),(0,[z1,z2,z8,z4,z315,z5,z6]),(0,[z23,z1,z40,z2,z8,z4,z5]),(0,[z316,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z317,z8,z4,z5,z6]),(0,[z1,z2,z144,z8,z4,z78,z6])],[(0,[z9,z1,z2,z8,z5,z6,z115]),(0,[z1,z118,z2,z8,z4,z5,z6])],[(1,[z1,z205,z2,z4,z5,z6]),(0,[z1,z318,z2,z8,z4,z5,z6]),(0,[z1,z22,z2,z18,z4,z5,z6]),(0,[z1,z2,z91,z8,z4,z99,z6]),(0,[z1,z2,z8,z4,z5,z319,z6]),(0,[z1,z2,z8,z320,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z321])],[(0,[z1,z2,z8,z322,z4,z5,z6]),(0,[z1,z323,z2,z8,z4,z5,z6])],[(0,[z105,z1,z2,z11,z8,z5,z6]),(0,[z2,z8,z4,z98,z5,z55,z6]),(0,[z324,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z325,z5,z6])],[(0,[z1,z2,z54,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z326]),(0,[z1,z2,z8,z4,z5,z6,z327]),(0,[z1,z2,z328,z8,z4,z5,z6]),(0,[z329,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z330,z5,z6])]],
   [[(1,[z97,z2,z8,z4,z98,z6]),(0,[z1,z2,z8,z4,z331,z5,z6]),(0,[z1,z2,z332,z8,z4,z5,z6]),(0,[z1,z22,z40,z2,z4,z5,z6]),(0,[z1,z2,z333,z8,z82,z5,z6]),(1,[z1,z2,z62,z334,z5,z6]),(0,[z1,z2,z77,z8,z4,z6,z145])],[(0,[z1,z2,z8,z4,z5,z335,z6]),(0,[z1,z2,z8,z4,z336,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z337]),(0,[z2,z8,z4,z5,z6,z114,z36]),(0,[z1,z2,z8,z4,z5,z6,z338]),(0,[z1,z2,z339,z8,z4,z5,z6])],[(0,[z2,z171,z8,z4,z5,z154,z6]),(1,[z1,z2,z340,z8,z4,z6]),(0,[z1,z2,z341,z8,z4,z5,z6]),(0,[z1,z40,z2,z163,z4,z5,z6])],[(0,[z1,z2,z342,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z343,z5,z6])],[(0,[z21,z1,z2,z8,z4,z5,z209]),(0,[z344,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z345,z6]),(0,[z1,z2,z346,z8,z4,z5,z6])],[(0,[z1,z164,z2,z15,z8,z5,z6]),(0,[z162,z2,z8,z4,z5,z6,z36])],[(1,[z1,z2,z246,z4,z5,z6]),(0,[z1,z24,z2,z8,z4,z119,z5])],[(0,[z347,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z340,z8,z4,z229,z6]),(0,[z1,z2,z11,z8,z4,z82,z6]),(0,[z1,z2,z8,z4,z348,z5,z6])]],
   [[(0,[z1,z349,z2,z8,z4,z5,z6]),(0,[z1,z2,z350,z8,z4,z5,z6]),(0,[z1,z2,z351,z8,z4,z5,z6]),(1,[z1,z122,z8,z74,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z352]),(1,[z1,z2,z8,z280,z5,z6]),(0,[z1,z2,z333,z8,z4,z5,z6])],[(0,[z1,z22,z2,z4,z80,z5,z6]),(0,[z1,z2,z353,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z354])],[(0,[z1,z2,z8,z4,z355,z5,z6])],[(0,[z356,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z357,z6]),(0,[z1,z2,z358,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z193,z6]),(0,[z121,z9,z1,z2,z8,z5,z6]),(0,[z1,z359,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z360,z5,z6])],[(0,[z1,z361,z2,z8,z4,z5,z6])],[(0,[z0,z1,z2,z4,z119,z5,z6]),(0,[z362,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z363,z5,z6]),(0,[z1,z2,z8,z364,z4,z5,z6])],[(0,[z1,z365,z2,z8,z4,z5,z6]),(0,[z366,z1,z2,z8,z4,z5,z6])]],
   [[(0,[z367,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z368,z5,z6]),(0,[z1,z24,z2,z8,z4,z5,z6]),(0,[z369,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z370,z5,z6]),(0,[z1,z2,z8,z4,z371,z5,z6]),(0,[z1,z372,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z373,z6])],[(0,[z1,z2,z8,z4,z5,z55,z6]),(0,[z1,z2,z8,z4,z5,z6,z374]),(0,[z1,z2,z8,z4,z5,z6,z375])],[(0,[z1,z376,z2,z8,z4,z5,z6]),(0,[z2,z8,z106,z4,z229,z5,z6]),(0,[z1,z2,z8,z4,z5,z377,z6]),(0,[z378,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z379,z8,z4,z5,z6]),(0,[z87,z1,z2,z88,z8,z4,z6])],[(0,[z1,z2,z8,z4,z5,z380,z6]),(0,[z381,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z382,z5,z6]),(0,[z1,z2,z8,z4,z5,z383,z6]),(0,[z1,z384,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z385]),(0,[z386,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z387,z6])],[(0,[z388,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z389]),(0,[z1,z2,z8,z4,z5,z390,z6])],[(0,[z1,z122,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z391,z5,z6]),(0,[z1,z392,z2,z4,z5,z124,z6]),(0,[z1,z2,z393,z8,z4,z5,z6]),(0,[z394,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z395])]],
   [[(0,[z1,z2,z396,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z397,z5,z6]),(0,[z1,z2,z8,z4,z398,z5,z6]),(0,[z1,z2,z8,z4,z399,z5,z6])],[(0,[z1,z400,z2,z8,z4,z5,z6]),(0,[z21,z1,z2,z4,z119,z5,z6]),(0,[z97,z1,z2,z10,z8,z4,z6]),(0,[z9,z1,z2,z8,z4,z401,z6]),(0,[z1,z81,z2,z265,z8,z5,z6]),(0,[z1,z402,z2,z8,z4,z5,z6]),(0,[z1,z2,z10,z8,z44,z5,z6]),(0,[z1,z403,z2,z8,z4,z5,z6])],[(0,[z404,z1,z2,z8,z4,z5,z6]),(1,[z1,z2,z144,z4,z6,z145]),(0,[z1,z2,z77,z4,z78,z5,z6])],[(0,[z405,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z406,z8,z4,z5,z6]),(1,[z1,z81,z8,z4,z82,z6]),(1,[z1,z32,z33,z2,z5,z6]),(0,[z407,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z408,z4,z5,z6]),(0,[z409,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z410,z6]),(0,[z411,z1,z2,z8,z4,z5,z6])],[(0,[z1,z412,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z413]),(0,[z1,z414,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z415,z5,z6]),(0,[z1,z2,z416,z8,z4,z5,z6])],[],[(0,[z1,z2,z8,z417,z4,z5,z6]),(0,[z121,z1,z2,z8,z106,z5,z6]),(1,[z1,z17,z18,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z418])]],
   [[(0,[z1,z2,z8,z4,z419,z5,z6]),(0,[z1,z2,z8,z4,z420,z5,z6]),(0,[z1,z421,z2,z8,z4,z5,z6])],[(0,[z1,z422,z2,z8,z4,z5,z6]),(0,[z23,z1,z2,z8,z4,z5,z154]),(0,[z1,z423,z2,z8,z4,z5,z6]),(0,[z1,z2,z424,z8,z4,z5,z6]),(0,[z1,z24,z2,z8,z4,z5,z36]),(0,[z1,z2,z425,z8,z4,z5,z6])],[(1,[z1,z426,z2,z8,z4,z5]),(0,[z427,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z428]),(0,[z1,z2,z8,z4,z5,z429,z6]),(0,[z1,z2,z8,z430,z4,z5,z6])],[(0,[z431,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z62,z4,z334,z5,z6]),(0,[z1,z2,z8,z4,z432,z5,z6]),(0,[z87,z1,z2,z8,z4,z12,z6]),(0,[z1,z2,z8,z4,z433,z5,z6])],[(1,[z1,z2,z63,z8,z4,z6]),(0,[z1,z2,z434,z8,z4,z5,z6]),(0,[z1,z435,z2,z8,z4,z5,z6]),(0,[z1,z436,z2,z8,z4,z5,z6])],[(0,[z1,z2,z437,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z438,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z439]),(0,[z1,z2,z8,z4,z5,z6,z440])],[(0,[z441,z1,z2,z8,z4,z5,z6]),(0,[z442,z1,z2,z8,z4,z5,z6]),(0,[z1,z40,z2,z4,z119,z5,z6])],[(0,[z1,z122,z8,z4,z74,z5,z6]),(1,[z1,z2,z8,z4,z401,z6]),(0,[z443,z1,z2,z8,z4,z5,z6]),(0,[z1,z444,z2,z8,z4,z5,z6]),(0,[z1,z2,z445,z8,z4,z5,z6])]],
   [[(0,[z1,z446,z2,z8,z4,z5,z6]),(0,[z447,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z448,z5,z6]),(0,[z1,z2,z8,z4,z5,z449,z6])],[(0,[z59,z101,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z450,z6]),(0,[z1,z2,z8,z4,z5,z451,z6]),(0,[z43,z97,z1,z2,z8,z4,z6]),(0,[z43,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z452,z8,z4,z5,z6]),(0,[z1,z2,z453,z8,z4,z5,z6])],[(1,[z14,z1,z2,z8,z4,z6]),(0,[z1,z2,z454,z8,z4,z5,z6])],[(0,[z71,z97,z2,z8,z4,z5,z6]),(0,[z1,z2,z455,z8,z4,z5,z6]),(0,[z162,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z106,z4,z5,z6]),(0,[z1,z456,z2,z8,z4,z5,z6]),(0,[z457,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z99,z5,z6])],[(0,[z0,z2,z171,z8,z4,z5,z6]),(0,[z458,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z459,z5,z6])],[(0,[z1,z2,z8,z4,z5,z460,z6]),(0,[z461,z1,z2,z8,z4,z5,z6])],[(1,[z1,z16,z2,z8,z4,z5]),(0,[z71,z1,z2,z8,z4,z98,z6]),(0,[z1,z2,z8,z4,z462,z5,z6]),(0,[z1,z463,z2,z8,z4,z5,z6]),(0,[z1,z32,z2,z8,z334,z5,z6]),(0,[z1,z2,z8,z4,z464,z5,z6])]],
   [[(0,[z1,z426,z2,z15,z8,z4,z5]),(0,[z1,z2,z465,z8,z4,z5,z6]),(0,[z1,z2,z11,z8,z4,z44,z6])],[],[(0,[z1,z2,z8,z4,z466,z5,z6])],[(0,[z1,z2,z8,z467,z4,z5,z6]),(0,[z1,z2,z8,z4,z468,z5,z6]),(0,[z1,z2,z10,z8,z4,z6,z115])],[(0,[z1,z2,z8,z4,z469,z5,z6])],[(0,[z79,z21,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z470,z5,z6]),(0,[z1,z2,z8,z4,z5,z471,z6]),(0,[z1,z472,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z74,z44,z5,z6]),(0,[z1,z33,z2,z4,z334,z5,z6]),(0,[z1,z2,z8,z4,z473,z5,z6])],[(0,[z474,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z65,z8,z3,z4,z5]),(0,[z475,z1,z2,z8,z4,z5,z6]),(0,[z79,z1,z2,z163,z8,z4,z5]),(0,[z1,z22,z2,z8,z4,z5,z6])]],
   [[(1,[z1,z476,z2,z8,z4,z5]),(1,[z1,z22,z4,z80,z5,z6]),(0,[z1,z2,z477,z8,z4,z5,z6]),(0,[z1,z478,z2,z8,z4,z5,z6])],[(0,[z1,z2,z479,z8,z4,z5,z6]),(0,[z1,z2,z8,z480,z4,z5,z6]),(0,[z1,z2,z8,z4,z481,z5,z6]),(0,[z1,z2,z8,z482,z4,z5,z6]),(0,[z1,z2,z8,z4,z483,z5,z6]),(0,[z1,z2,z11,z8,z5,z6,z115])],[(0,[z1,z2,z8,z4,z5,z484,z6]),(0,[z1,z2,z8,z4,z485,z5,z6]),(0,[z1,z2,z88,z8,z4,z6,z13])],[(0,[z1,z301,z2,z15,z8,z5,z6]),(0,[z486,z1,z2,z8,z4,z5,z6]),(1,[z1,z392,z2,z4,z5,z6])],[(0,[z71,z1,z81,z2,z8,z4,z6]),(0,[z1,z22,z2,z4,z5,z6,z36]),(0,[z1,z2,z8,z4,z5,z6,z487]),(0,[z488,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z171,z8,z4,z5,z6]),(0,[z489,z1,z2,z8,z4,z5,z6]),(0,[z97,z1,z2,z8,z4,z55,z6]),(0,[z1,z2,z8,z4,z5,z6,z490]),(0,[z1,z491,z2,z8,z4,z5,z6])],[(1,[z21,z2,z3,z4,z5,z6]),(1,[z1,z2,z197,z8,z4,z6]),(0,[z1,z2,z8,z4,z5,z492,z6]),(0,[z43,z1,z2,z8,z4,z123,z6]),(0,[z1,z2,z8,z4,z493,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z494]),(0,[z1,z495,z2,z8,z4,z5,z6])]],
   [[(0,[z1,z2,z8,z4,z5,z6,z496]),(0,[z1,z2,z8,z4,z5,z124,z6]),(0,[z87,z1,z2,z8,z4,z5,z13])],[(0,[z1,z2,z8,z4,z497,z5,z6]),(0,[z1,z2,z8,z498,z4,z5,z6]),(0,[z1,z2,z8,z4,z119,z5,z154]),(0,[z1,z2,z8,z499,z4,z5,z6])],[(1,[z59,z15,z8,z4,z5,z6]),(0,[z1,z2,z171,z4,z5,z6,z36]),(0,[z1,z2,z340,z8,z4,z5,z6]),(0,[z1,z500,z2,z8,z4,z5,z6]),(0,[z501,z1,z2,z8,z4,z5,z6]),(0,[z1,z34,z2,z8,z4,z86,z5])],[(0,[z1,z2,z8,z4,z5,z502,z6]),(0,[z105,z1,z122,z2,z8,z5,z6]),(0,[z1,z2,z503,z8,z4,z5,z6]),(0,[z23,z79,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z504,z6]),(0,[z1,z2,z77,z144,z4,z5,z6])],[(0,[z1,z2,z8,z4,z505,z5,z6]),(0,[z1,z2,z506,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z507])],[(0,[z1,z2,z508,z8,z4,z5,z6]),(0,[z509,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z220,z5,z6]),(0,[z1,z2,z246,z8,z4,z5,z6]),(0,[z1,z2,z510,z8,z4,z5,z6])],[(0,[z0,z21,z2,z8,z4,z5,z6]),(0,[z71,z1,z2,z11,z8,z4,z6]),(0,[z1,z2,z8,z4,z5,z511,z6]),(0,[z1,z2,z8,z4,z5,z512,z6]),(0,[z1,z513,z2,z8,z4,z5,z6])],[(0,[z59,z1,z102,z8,z4,z5,z6]),(1,[z71,z2,z8,z4,z55,z6]),(0,[z514,z1,z2,z8,z4,z5,z6]),(0,[z1,z24,z2,z8,z4,z5,z92]),(0,[z1,z2,z515,z8,z4,z5,z6]),(0,[z1,z2,z8,z516,z4,z5,z6])]],
   [[(0,[z1,z517,z2,z8,z4,z5,z6])],[(0,[z1,z2,z2,z8,z4,z5,z6]),(0,[z1,z2,z518,z8,z4,z5,z6])],[(0,[z1,z2,z519,z8,z4,z5,z6]),(1,[z1,z2,z54,z8,z5,z6]),(0,[z1,z2,z8,z520,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z107,z36]),(0,[z1,z2,z521,z8,z4,z5,z6]),(1,[z1,z2,z265,z8,z5,z6]),(1,[z1,z40,z2,z4,z119,z5])],[(0,[z522,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z523,z8,z4,z5,z6]),(0,[z1,z2,z10,z8,z4,z82,z6]),(0,[z1,z2,z8,z4,z5,z524,z6])],[(0,[z525,z1,z2,z8,z4,z5,z6]),(0,[z526,z1,z2,z8,z4,z5,z6]),(0,[z1,z527,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z528,z5,z6]),(0,[z1,z2,z8,z4,z139,z5,z6]),(0,[z1,z2,z8,z4,z334,z5,z6]),(0,[z87,z1,z2,z8,z4,z5,z6]),(0,[z87,z1,z2,z88,z8,z4,z5])],[(0,[z1,z2,z529,z8,z4,z5,z6]),(0,[z1,z2,z530,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z531,z5,z6]),(0,[z1,z2,z532,z8,z4,z5,z6]),(0,[z1,z2,z62,z8,z334,z5,z6])]],
   [[(0,[z1,z2,z8,z4,z5,z6,z533]),(0,[z1,z2,z8,z4,z534,z5,z6]),(1,[z1,z2,z333,z8,z5,z6]),(0,[z1,z2,z535,z8,z4,z5,z6])],[(0,[z536,z1,z2,z8,z4,z5,z6]),(0,[z537,z1,z2,z8,z4,z5,z6]),(0,[z1,z538,z2,z8,z4,z5,z6]),(0,[z1,z122,z2,z8,z5,z6,z115])],[(0,[z1,z2,z8,z539,z4,z5,z6]),(0,[z1,z2,z540,z8,z4,z5,z6]),(0,[z1,z32,z2,z8,z4,z5,z6])],[(0,[z1,z426,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z171,z4,z5,z6]),(0,[z9,z1,z122,z8,z4,z5,z6]),(0,[z1,z2,z8,z541,z4,z5,z6])],[(0,[z542,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z543,z5,z6]),(1,[z1,z2,z8,z4,z12,z13])],[(0,[z1,z2,z544,z8,z4,z5,z6]),(0,[z9,z1,z91,z8,z4,z5,z6]),(0,[z545,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z144,z8,z4,z6,z145]),(0,[z546,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z4,z119,z5,z6,z36])],[(0,[z1,z2,z547,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z401,z6]),(0,[z548,z1,z2,z8,z4,z5,z6]),(0,[z1,z549,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z550,z5,z6])],[(0,[z1,z2,z10,z8,z4,z123,z6]),(0,[z1,z2,z8,z4,z5,z6,z551]),(0,[z552,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z553,z6]),(1,[z1,z34,z2,z8,z86,z5]),(0,[z554,z1,z2,z8,z4,z5,z6])]],
   [[(1,[z1,z2,z11,z8,z6,z115])],[],[(0,[z555,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z556]),(0,[z1,z2,z8,z4,z74,z5,z6]),(0,[z1,z81,z2,z8,z4,z5,z6]),(0,[z557,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z77,z8,z4,z5,z6])],[(0,[z9,z105,z1,z2,z8,z5,z6]),(0,[z1,z2,z8,z4,z558,z5,z6]),(0,[z1,z2,z18,z8,z4,z559,z5]),(0,[z1,z2,z8,z4,z5,z560,z6]),(0,[z1,z2,z561,z8,z4,z5,z6])],[(0,[z1,z2,z562,z8,z4,z5,z6]),(0,[z1,z22,z8,z4,z80,z5,z6]),(0,[z563,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z78,z5,z6])],[(0,[z43,z1,z2,z8,z4,z6,z115]),(0,[z1,z564,z2,z8,z4,z5,z6]),(0,[z1,z34,z2,z8,z4,z5,z6]),(0,[z565,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z566,z8,z4,z5,z6])],[(0,[z21,z1,z2,z171,z4,z5,z6]),(0,[z1,z2,z8,z4,z567,z5,z6])],[(0,[z568,z1,z2,z8,z4,z5,z6]),(0,[z1,z476,z2,z8,z4,z5,z6]),(0,[z79,z2,z171,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z569]),(0,[z1,z2,z570,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z571,z5,z6]),(0,[z1,z2,z8,z572,z4,z5,z6]),(0,[z1,z2,z8,z4,z573,z5,z6])]],
   [[(0,[z1,z2,z8,z4,z5,z574,z6]),(1,[z1,z2,z8,z220,z5,z6]),(0,[z79,z2,z8,z4,z5,z6,z107]),(0,[z1,z2,z8,z4,z5,z6,z145]),(0,[z1,z2,z575,z8,z4,z5,z6])],[],[],[(0,[z576,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z15,z8,z4,z5,z6]),(1,[z1,z164,z2,z8,z5,z6]),(1,[z23,z2,z8,z4,z5,z154]),(0,[z23,z1,z2,z163,z8,z4,z5]),(0,[z577,z1,z2,z8,z4,z5,z6])],[(0,[z1,z60,z2,z15,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z578]),(0,[z105,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z579,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z580,z6]),(0,[z1,z2,z8,z4,z5,z581,z6]),(0,[z1,z2,z582,z8,z4,z5,z6]),(0,[z1,z583,z2,z8,z4,z5,z6]),(0,[z1,z584,z2,z8,z4,z5,z6])],[(0,[z59,z2,z15,z8,z4,z5,z6]),(0,[z9,z1,z2,z8,z74,z5,z6]),(0,[z1,z585,z2,z8,z4,z5,z6]),(0,[z1,z2,z586,z8,z4,z5,z6])]],
   [[(0,[z1,z2,z587,z8,z4,z5,z6])],[(0,[z1,z2,z8,z588,z4,z5,z6]),(0,[z589,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z590,z5,z6])],[(0,[z121,z1,z2,z11,z8,z5,z6]),(0,[z1,z2,z591,z8,z4,z5,z6]),(0,[z592,z1,z2,z8,z4,z5,z6])],[(0,[z593,z1,z2,z8,z4,z5,z6]),(0,[z1,z40,z2,z171,z4,z5,z6]),(0,[z1,z2,z18,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z594,z6]),(0,[z1,z17,z22,z8,z4,z5,z6]),(0,[z595,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z596,z6]),(0,[z1,z2,z8,z4,z597,z5,z6]),(0,[z1,z2,z8,z4,z598,z5,z6])],[(0,[z1,z599,z2,z8,z4,z5,z6]),(0,[z79,z1,z24,z2,z8,z4,z5]),(0,[z1,z600,z2,z8,z4,z5,z6]),(0,[z43,z1,z81,z8,z4,z5,z6]),(0,[z1,z601,z2,z8,z4,z5,z6]),(0,[z1,z2,z602,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z603,z5,z6]),(0,[z1,z2,z8,z4,z604,z5,z6]),(0,[z1,z2,z8,z4,z80,z5,z6]),(0,[z1,z2,z8,z4,z605,z5,z6])],[(0,[z1,z2,z606,z8,z4,z5,z6]),(0,[z101,z1,z102,z8,z4,z5,z6]),(0,[z1,z81,z2,z8,z4,z123,z6]),(0,[z1,z607,z2,z8,z4,z5,z6])]],
   [[(0,[z1,z2,z8,z4,z5,z608,z6]),(0,[z1,z2,z163,z8,z4,z119,z5]),(0,[z1,z2,z609,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z610]),(0,[z1,z611,z2,z8,z4,z5,z6]),(1,[z2,z8,z4,z5,z6,z114]),(0,[z1,z2,z88,z8,z4,z5,z6])],[(0,[z612,z1,z2,z8,z4,z5,z6]),(0,[z613,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z614,z8,z4,z5,z6]),(0,[z615,z1,z2,z8,z4,z5,z6]),(0,[z1,z392,z2,z8,z4,z5,z6]),(0,[z1,z2,z62,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z616,z5,z6])],[(0,[z1,z2,z617,z8,z4,z5,z6]),(0,[z618,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z619]),(0,[z620,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z621]),(0,[z1,z2,z10,z8,z4,z44,z6])],[(0,[z622,z1,z2,z8,z4,z5,z6]),(0,[z623,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z624,z8,z4,z5,z6]),(0,[z43,z1,z2,z8,z4,z82,z6]),(0,[z625,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z4,z78,z5,z6,z145]),(0,[z1,z2,z626,z8,z4,z5,z6]),(0,[z1,z627,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z628,z5,z6]),(0,[z1,z2,z8,z4,z5,z629,z6]),(1,[z1,z2,z8,z5,z6,z45])],[(0,[z1,z630,z2,z8,z4,z5,z6]),(0,[z1,z2,z631,z8,z4,z5,z6]),(0,[z1,z2,z632,z8,z4,z5,z6]),(0,[z1,z633,z2,z8,z4,z5,z6])]],
   [[(0,[z1,z2,z8,z4,z634,z5,z6]),(0,[z21,z2,z8,z3,z4,z5,z6]),(0,[z1,z635,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z636,z6]),(0,[z1,z637,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z638,z6])],[(0,[z639,z1,z2,z8,z4,z5,z6]),(0,[z640,z1,z2,z8,z4,z5,z6])],[(1,[z1,z2,z8,z4,z559,z5]),(0,[z1,z2,z8,z4,z641,z5,z6]),(0,[z1,z2,z642,z8,z4,z5,z6]),(0,[z1,z118,z2,z8,z4,z5,z124])],[],[(0,[z1,z2,z8,z3,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z643]),(0,[z1,z2,z8,z644,z4,z5,z6]),(0,[z1,z8,z4,z82,z5,z123,z6]),(0,[z1,z2,z8,z4,z645,z5,z6]),(0,[z1,z2,z8,z4,z5,z646,z6])],[(0,[z647,z1,z2,z8,z4,z5,z6]),(0,[z1,z648,z2,z8,z4,z5,z6]),(0,[z1,z649,z2,z8,z4,z5,z6])],[(0,[z1,z476,z2,z15,z8,z4,z5]),(0,[z650,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z65,z8,z4,z5,z6]),(0,[z105,z1,z2,z8,z44,z5,z6]),(0,[z1,z2,z8,z4,z651,z5,z6]),(0,[z1,z2,z8,z4,z652,z5,z6])]],
   [[(0,[z97,z1,z2,z8,z4,z98,z6]),(0,[z653,z1,z2,z8,z4,z5,z6]),(1,[z1,z2,z8,z4,z139,z6]),(0,[z1,z8,z4,z5,z124,z6,z92]),(0,[z1,z2,z654,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z107]),(0,[z1,z655,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z656,z6])],[(0,[z1,z2,z8,z4,z5,z6,z657]),(0,[z1,z2,z8,z4,z658,z5,z6])],[(0,[z659,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z660]),(0,[z1,z2,z8,z4,z5,z6,z661]),(0,[z1,z2,z8,z4,z5,z6,z13]),(0,[z1,z662,z2,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z92])],[(0,[z663,z1,z2,z8,z4,z5,z6]),(0,[z1,z33,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z664,z6])],[(0,[z1,z665,z2,z8,z4,z5,z6]),(0,[z1,z666,z2,z8,z4,z5,z6])],[(0,[z59,z1,z2,z8,z4,z5,z6]),(1,[z1,z301,z2,z8,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z667])]],
   [[(0,[z1,z2,z8,z4,z668,z5,z6]),(0,[z23,z2,z8,z4,z5,z154,z6]),(0,[z1,z2,z8,z4,z559,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z669]),(0,[z670,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z63,z15,z8,z4,z6]),(0,[z1,z2,z671,z8,z4,z5,z6])],[(0,[z1,z2,z672,z8,z4,z5,z6]),(0,[z105,z1,z2,z8,z229,z5,z6]),(0,[z673,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z44,z5,z6])],[(1,[z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z98,z5,z6])],[(1,[z1,z118,z8,z4,z5,z124]),(0,[z1,z2,z674,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z154,z36]),(0,[z1,z2,z11,z91,z8,z5,z6]),(0,[z1,z2,z675,z8,z4,z5,z6])],[(0,[z1,z205,z2,z15,z4,z5,z6]),(0,[z1,z2,z197,z8,z4,z229,z6]),(1,[z1,z2,z4,z49,z5,z6]),(0,[z1,z81,z2,z8,z4,z6,z115]),(0,[z1,z24,z8,z4,z5,z6,z92]),(0,[z1,z2,z676,z8,z4,z5,z6]),(0,[z1,z2,z677,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z678,z5,z6]),(0,[z0,z1,z22,z2,z4,z5,z6]),(1,[z43,z1,z8,z4,z123,z6]),(0,[z1,z2,z679,z8,z4,z5,z6])]],
   [[(0,[z1,z2,z8,z4,z5,z6,z6]),(1,[z9,z1,z91,z8,z5,z6])],[(0,[z1,z24,z118,z8,z4,z5,z6]),(0,[z680,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z681,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z682])],[(0,[z683,z1,z2,z8,z4,z5,z6]),(0,[z9,z1,z2,z91,z8,z5,z6]),(0,[z684,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z685,z6])],[(1,[z0,z2,z171,z4,z5,z6]),(0,[z1,z2,z686,z8,z4,z5,z6]),(0,[z1,z687,z2,z8,z4,z5,z6]),(0,[z1,z2,z688,z8,z4,z5,z6])],[(0,[z71,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z689]),(0,[z1,z2,z690,z8,z4,z5,z6]),(0,[z1,z691,z2,z8,z4,z5,z6]),(0,[z1,z81,z2,z8,z280,z5,z6]),(0,[z1,z2,z8,z4,z692,z5,z6])],[(0,[z693,z1,z2,z8,z4,z5,z6]),(0,[z1,z34,z2,z8,z4,z5,z169]),(0,[z1,z2,z8,z4,z694,z5,z6])],[(0,[z1,z2,z8,z4,z5,z6,z695]),(0,[z1,z2,z8,z4,z5,z696,z6]),(0,[z1,z2,z8,z4,z5,z697,z6]),(0,[z1,z698,z2,z8,z4,z5,z6]),(0,[z1,z2,z699,z8,z4,z5,z6]),(0,[z700,z1,z2,z8,z4,z5,z6])],[(0,[z1,z2,z701,z8,z4,z5,z6]),(0,[z97,z1,z2,z11,z8,z4,z6]),(0,[z79,z1,z2,z8,z4,z5,z107]),(0,[z1,z2,z8,z4,z702,z5,z6]),(0,[z1,z2,z8,z4,z703,z5,z6]),(0,[z704,z1,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z705,z5,z6]),(0,[z1,z2,z706,z8,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z2,z8,z4,z5,z6,z114]),(0,[z2,z8,z4,z5,z707,z6]),(0,[z1,z708,z2,z8,z4,z5]),(0,[z1,z33,z709,z2,z5,z6]),(0,[z1,z2,z8,z710,z5,z6])],[(0,[z59,z14,z15,z8,z4,z6]),(0,[z1,z60,z301,z2,z5,z6]),(0,[z1,z2,z8,z711,z5,z6]),(0,[z1,z2,z712,z8,z5,z6])],[(0,[z1,z426,z60,z2,z4,z5]),(0,[z1,z22,z425,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z713])],[(0,[z1,z2,z8,z4,z5,z714]),(0,[z1,z715,z8,z4,z5,z6]),(0,[z121,z1,z2,z8,z139,z6])]],
   [[(0,[z1,z476,z2,z8,z4,z5]),(0,[z1,z2,z8,z4,z716,z6]),(0,[z71,z1,z2,z265,z8,z6]),(0,[z1,z2,z8,z717,z5,z6]),(0,[z97,z2,z393,z8,z4,z6]),(0,[z1,z22,z4,z80,z5,z6]),(0,[z1,z84,z2,z4,z5,z36])],[(0,[z1,z2,z8,z4,z718,z6]),(0,[z1,z2,z8,z4,z5,z719]),(0,[z1,z2,z8,z720,z5,z6]),(0,[z1,z2,z4,z721,z5,z6]),(0,[z1,z426,z2,z63,z8,z4]),(0,[z1,z2,z4,z722,z5,z6]),(0,[z1,z2,z153,z8,z44,z6]),(0,[z1,z2,z8,z5,z6,z45]),(0,[z1,z8,z4,z5,z124,z723])],[(0,[z1,z2,z724,z4,z5,z6]),(0,[z1,z2,z8,z5,z725,z6]),(0,[z1,z2,z8,z726,z5,z6])],[(0,[z1,z2,z8,z4,z727,z6]),(0,[z14,z1,z205,z2,z4,z6]),(0,[z1,z426,z301,z2,z8,z5]),(0,[z1,z17,z587,z4,z5,z6])]],
   [[(0,[z1,z60,z2,z63,z4,z6]),(0,[z1,z2,z8,z4,z728,z6]),(0,[z162,z2,z8,z4,z5,z6]),(0,[z729,z1,z2,z8,z4,z6]),(0,[z1,z8,z4,z5,z730,z6]),(0,[z9,z1,z731,z8,z5,z6]),(0,[z1,z732,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z733,z6]),(0,[z1,z734,z8,z4,z5,z6]),(0,[z1,z735,z2,z8,z5,z6]),(0,[z79,z1,z2,z38,z4,z5]),(0,[z407,z2,z8,z4,z5,z154])],[(0,[z14,z1,z60,z2,z4,z6]),(0,[z1,z2,z8,z4,z736,z6]),(0,[z21,z2,z3,z4,z5,z6]),(0,[z1,z2,z197,z8,z4,z6]),(0,[z1,z2,z8,z4,z559,z5]),(0,[z1,z2,z8,z4,z737,z6]),(0,[z1,z738,z8,z4,z5,z6])],[(0,[z59,z164,z15,z8,z5,z6]),(0,[z9,z1,z342,z8,z5,z6]),(0,[z1,z2,z265,z8,z44,z6]),(0,[z1,z2,z8,z4,z739,z5])]],
   [[(0,[z162,z1,z2,z163,z4,z5]),(0,[z1,z2,z740,z8,z4,z6])],[(0,[z1,z2,z741,z8,z4,z5]),(0,[z1,z2,z8,z742,z5,z6]),(0,[z1,z743,z2,z4,z5,z6]),(0,[z1,z40,z2,z65,z4,z5]),(0,[z2,z171,z744,z4,z5,z6]),(0,[z1,z2,z8,z4,z707,z6]),(0,[z1,z118,z4,z5,z124,z56]),(0,[z1,z2,z8,z745,z5,z6]),(0,[z1,z2,z4,z78,z746,z6])],[(0,[z59,z15,z8,z4,z5,z6]),(0,[z1,z747,z2,z4,z5,z6]),(0,[z1,z2,z748,z4,z5,z6]),(0,[z1,z2,z8,z749,z5,z6]),(0,[z1,z2,z8,z4,z750,z6]),(0,[z1,z297,z8,z74,z5,z6]),(0,[z1,z2,z8,z4,z751,z6]),(1,[z1,z2,z740,z8,z4])],[(0,[z1,z2,z163,z4,z5,z209]),(0,[z2,z65,z171,z8,z4,z5]),(0,[z1,z2,z8,z4,z5,z752]),(0,[z1,z2,z8,z753,z5,z6]),(0,[z1,z2,z8,z4,z139,z6]),(0,[z1,z118,z8,z4,z5,z723])]],
   [[(1,[z21,z2,z65,z4,z5]),(1,[z2,z8,z754,z5,z6]),(1,[z2,z8,z4,z707,z6]),(0,[z755,z2,z8,z4,z5,z6]),(0,[z1,z2,z4,z756,z5,z6]),(0,[z1,z130,z2,z8,z6,z115])],[(0,[z1,z2,z8,z757,z5,z6]),(0,[z71,z20,z2,z8,z4,z6])],[(0,[z1,z8,z4,z5,z758,z6]),(0,[z23,z195,z2,z8,z4,z5]),(0,[z1,z2,z8,z759,z5,z6]),(0,[z1,z2,z8,z4,z5,z760]),(0,[z1,z2,z8,z761,z5,z6]),(0,[z1,z2,z614,z4,z119,z5]),(0,[z1,z32,z709,z2,z5,z6]),(0,[z762,z2,z8,z4,z5,z6])],[(0,[z1,z2,z763,z8,z4,z5]),(0,[z1,z2,z764,z4,z5,z6]),(0,[z1,z2,z8,z4,z756,z5])]],
   [[(0,[z1,z2,z8,z4,z5,z765]),(0,[z1,z2,z766,z8,z5,z6]),(0,[z1,z2,z767,z8,z5,z6]),(0,[z1,z24,z2,z4,z5,z56]),(0,[z1,z2,z8,z768,z5,z6])],[(0,[z14,z1,z476,z2,z8,z4]),(0,[z21,z2,z4,z668,z5,z6]),(1,[z1,z2,z4,z746,z6])],[(0,[z1,z2,z8,z4,z769,z6]),(0,[z1,z301,z2,z8,z5,z6]),(0,[z1,z2,z582,z4,z5,z36]),(0,[z1,z770,z8,z4,z5,z6]),(0,[z1,z2,z163,z215,z4,z5]),(0,[z771,z2,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z772]),(0,[z1,z2,z265,z8,z5,z6]),(1,[z1,z8,z4,z5,z723]),(0,[z1,z40,z2,z4,z119,z5]),(0,[z1,z2,z8,z4,z710,z6])],[(0,[z1,z2,z8,z4,z5,z773]),(0,[z1,z2,z744,z4,z5,z6]),(0,[z2,z171,z215,z4,z5,z6]),(0,[z162,z17,z2,z4,z5,z6])]],
   [[(0,[z1,z476,z60,z2,z4,z5]),(0,[z21,z1,z2,z65,z4,z5]),(0,[z1,z2,z8,z139,z6,z45]),(0,[z1,z8,z4,z5,z6,z723])],[(0,[z162,z2,z163,z8,z4,z5])],[(0,[z1,z2,z8,z4,z5,z6]),(1,[z2,z744,z4,z5,z6]),(0,[z1,z40,z2,z4,z149,z5]),(0,[z1,z2,z774,z4,z5,z6]),(0,[z1,z8,z4,z82,z775,z6])],[(0,[z1,z476,z2,z63,z8,z4]),(0,[z105,z2,z8,z754,z5,z6]),(0,[z1,z776,z2,z4,z5,z6]),(0,[z1,z118,z8,z4,z5,z124])]],
   [[(0,[z1,z731,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z777,z6])],[(0,[z1,z476,z301,z2,z8,z5]),(0,[z1,z2,z778,z4,z5,z6]),(0,[z1,z2,z4,z49,z5,z6]),(0,[z121,z2,z197,z8,z229,z6]),(0,[z1,z2,z4,z779,z5,z6])],[(0,[z1,z2,z8,z5,z6,z780]),(0,[z1,z2,z8,z4,z781,z5]),(0,[z1,z2,z782,z8,z5,z6]),(0,[z1,z783,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z193]),(0,[z1,z2,z8,z4,z784,z6]),(0,[z1,z2,z785,z4,z5,z6]),(0,[z23,z549,z2,z8,z4,z5]),(0,[z1,z2,z4,z5,z6,z56]),(0,[z1,z2,z8,z4,z5,z786]),(0,[z1,z2,z787,z4,z5,z6])]],
   [[(0,[z1,z2,z8,z4,z788,z6]),(0,[z1,z2,z8,z789,z5,z6]),(0,[z21,z2,z65,z4,z5,z6]),(0,[z1,z2,z4,z119,z5,z494]),(0,[z1,z2,z790,z4,z5,z6]),(0,[z1,z40,z2,z4,z5,z697]),(0,[z9,z1,z2,z8,z19,z6])],[(0,[z1,z2,z791,z8,z5,z6]),(0,[z1,z2,z8,z4,z792,z6]),(0,[z1,z2,z793,z4,z5,z6]),(0,[z1,z2,z794,z8,z4,z6]),(0,[z2,z8,z4,z707,z55,z6]),(0,[z1,z2,z8,z4,z795,z5]),(0,[z1,z2,z796,z4,z5,z6]),(0,[z1,z2,z4,z756,z5,z36])],[(0,[z1,z2,z8,z4,z797,z5]),(0,[z1,z2,z8,z4,z5,z798]),(0,[z1,z2,z65,z4,z5,z36]),(0,[z1,z2,z799,z8,z4,z6]),(0,[z1,z800,z8,z4,z5,z6]),(0,[z1,z22,z2,z4,z5,z27]),(0,[z1,z2,z801,z4,z5,z6]),(0,[z1,z802,z8,z4,z5,z6])],[(0,[z59,z205,z15,z4,z5,z6]),(0,[z162,z22,z2,z4,z5,z6]),(0,[z1,z2,z8,z4,z803,z6]),(0,[z2,z8,z4,z5,z6,z804]),(0,[z1,z34,z2,z8,z86,z5])]],
   [[(0,[z1,z2,z8,z4,z805,z6]),(0,[z1,z2,z806,z4,z5,z6]),(0,[z162,z2,z171,z4,z5,z6]),(0,[z97,z2,z8,z4,z707,z6]),(0,[z1,z24,z278,z8,z4,z5]),(0,[z1,z118,z2,z215,z4,z5]),(0,[z1,z2,z8,z4,z807,z6]),(0,[z1,z2,z8,z4,z808,z6]),(0,[z1,z2,z265,z8,z19,z6]),(0,[z1,z2,z8,z4,z6,z809]),(0,[z1,z2,z8,z4,z810,z6]),(0,[z1,z2,z11,z8,z6,z115])],[],[(0,[z1,z2,z8,z811,z5,z6]),(0,[z21,z2,z744,z4,z5,z6]),(0,[z1,z812,z8,z4,z5,z6]),(0,[z97,z2,z631,z8,z4,z6]),(0,[z1,z2,z8,z4,z5,z813]),(0,[z1,z814,z2,z8,z5,z6]),(0,[z1,z81,z265,z8,z82,z6]),(1,[z1,z2,z8,z710,z6])],[(0,[z1,z2,z815,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z816]),(0,[z1,z2,z10,z8,z604,z6]),(0,[z43,z1,z8,z4,z775,z6]),(0,[z162,z118,z2,z8,z4,z5])]],
   [[(0,[z1,z2,z8,z4,z817,z6]),(0,[z1,z2,z818,z4,z5,z6]),(0,[z1,z2,z8,z4,z19,z6]),(0,[z1,z2,z819,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z820]),(0,[z79,z538,z2,z8,z4,z5])],[(0,[z1,z2,z4,z5,z6,z821]),(0,[z1,z2,z822,z8,z4,z6]),(0,[z105,z1,z2,z8,z139,z6]),(0,[z1,z446,z2,z4,z119,z5]),(0,[z1,z2,z8,z823,z5,z6]),(0,[z1,z81,z8,z4,z82,z6]),(0,[z1,z2,z8,z190,z44,z6]),(0,[z1,z32,z33,z2,z5,z6])],[(0,[z1,z2,z38,z4,z5,z209]),(0,[z71,z2,z8,z220,z55,z6]),(0,[z1,z824,z2,z4,z5,z6]),(0,[z362,z1,z2,z8,z6,z115]),(0,[z1,z2,z540,z4,z5,z36])]],
   [[(0,[z1,z2,z825,z8,z4,z6]),(0,[z1,z2,z215,z4,z5,z154]),(0,[z1,z40,z2,z215,z4,z5]),(0,[z2,z8,z4,z5,z826,z107])],[(0,[z1,z2,z4,z5,z6,z827]),(0,[z1,z2,z828,z8,z5,z6]),(0,[z829,z2,z8,z4,z5,z6]),(0,[z1,z2,z830,z8,z4,z6])],[(0,[z59,z301,z15,z8,z5,z6]),(0,[z1,z2,z831,z4,z5,z6]),(0,[z1,z17,z18,z4,z5,z6])],[(0,[z2,z8,z106,z754,z5,z6]),(0,[z1,z81,z570,z8,z4,z6]),(0,[z832,z2,z8,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z833]),(0,[z162,z40,z2,z8,z4,z5]),(0,[z1,z2,z8,z86,z834,z5])]],
   [[(0,[z1,z164,z2,z8,z5,z6]),(0,[z1,z2,z8,z4,z5,z835]),(0,[z2,z744,z3,z4,z5,z6]),(0,[z836,z2,z8,z4,z5,z6]),(0,[z1,z118,z392,z4,z5,z124]),(0,[z1,z837,z8,z4,z5,z6]),(0,[z1,z2,z8,z44,z710,z6])],[(0,[z1,z426,z2,z8,z4,z5]),(0,[z1,z2,z4,z838,z5,z6]),(0,[z1,z2,z839,z8,z5,z6]),(0,[z1,z2,z8,z4,z5,z840]),(0,[z1,z709,z2,z62,z5,z6])],[(0,[z1,z841,z8,z4,z5,z6]),(0,[z14,z1,z426,z2,z8,z4]),(0,[z0,z1,z2,z65,z4,z5]),(0,[z1,z22,z774,z4,z5,z6]),(0,[z43,z1,z2,z8,z6,z45]),(0,[z1,z2,z842,z8,z5,z6])],[(0,[z59,z63,z15,z8,z4,z6]),(0,[z1,z2,z4,z119,z5,z209]),(0,[z1,z843,z8,z4,z5,z6]),(0,[z79,z2,z246,z4,z5,z107])]],
   [[(0,[z1,z22,z2,z4,z5,z209]),(0,[z1,z2,z844,z8,z4,z6]),(0,[z1,z2,z8,z710,z6,z115])],[(0,[z1,z2,z8,z4,z5,z845]),(0,[z105,z1,z2,z197,z8,z6]),(0,[z1,z118,z173,z8,z4,z5]),(0,[z1,z846,z8,z4,z5,z6])],[(0,[z1,z847,z8,z4,z5,z6]),(0,[z2,z8,z4,z754,z5,z6]),(0,[z1,z2,z8,z74,z139,z6]),(0,[z848,z1,z2,z4,z5,z6]),(0,[z1,z2,z144,z4,z746,z6])],[(0,[z1,z2,z8,z4,z849,z5]),(0,[z97,z1,z2,z265,z8,z6]),(0,[z411,z1,z8,z4,z123,z6]),(0,[z1,z24,z8,z4,z5,z92]),(0,[z1,z24,z8,z4,z5,z723])]],
   [[(0,[z501,z2,z171,z4,z5,z6]),(0,[z1,z850,z2,z8,z5,z6]),(0,[z1,z2,z8,z851,z5,z6]),(0,[z1,z2,z852,z8,z5,z6]),(0,[z1,z81,z8,z4,z387,z6]),(0,[z1,z2,z8,z834,z5,z169])],[(0,[z101,z102,z8,z4,z5,z6]),(0,[z1,z853,z2,z4,z5,z6]),(0,[z1,z2,z854,z8,z4,z6]),(0,[z1,z2,z8,z4,z855,z6]),(0,[z1,z2,z856,z8,z4,z6]),(0,[z857,z1,z2,z8,z5,z6])],[(0,[z1,z2,z8,z858,z5,z6]),(0,[z1,z81,z8,z82,z6,z45])],[(0,[z1,z2,z8,z859,z5,z6]),(0,[z2,z8,z4,z5,z826,z6]),(0,[z2,z38,z4,z5,z154,z6]),(0,[z162,z2,z163,z4,z5,z6])]],
   [[(0,[z21,z384,z2,z4,z5,z6])],[(0,[z841,z15,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z860]),(0,[z1,z2,z3,z4,z5,z209]),(0,[z1,z2,z8,z4,z5,z861]),(0,[z522,z1,z2,z11,z8,z6]),(0,[z1,z2,z862,z4,z5,z6])],[(0,[z1,z863,z2,z8,z4,z5]),(0,[z1,z122,z103,z8,z5,z6]),(0,[z1,z2,z864,z4,z5,z6]),(0,[z1,z2,z865,z4,z5,z6])],[(0,[z43,z1,z529,z8,z4,z6]),(0,[z79,z2,z215,z4,z5,z107]),(0,[z866,z2,z8,z4,z5,z6]),(0,[z1,z81,z8,z4,z775,z6]),(0,[z1,z2,z867,z8,z5,z6])]],
   [[(0,[z0,z2,z744,z4,z5,z6]),(0,[z1,z2,z868,z4,z5,z6]),(1,[z1,z8,z4,z775,z6]),(0,[z1,z2,z10,z8,z184,z6]),(0,[z1,z2,z4,z746,z5,z6])],[(0,[z1,z2,z8,z4,z869,z6]),(0,[z1,z164,z205,z2,z5,z6]),(0,[z21,z2,z65,z8,z4,z5]),(0,[z1,z870,z2,z8,z4,z5]),(0,[z121,z2,z535,z8,z5,z6]),(0,[z97,z1,z2,z54,z8,z6]),(0,[z871,z2,z8,z4,z5,z6])],[],[(0,[z1,z122,z2,z8,z19,z6]),(0,[z1,z731,z8,z74,z5,z6]),(0,[z1,z2,z8,z834,z5,z6])]],
   [[(0,[z1,z164,z60,z2,z5,z6]),(0,[z1,z872,z2,z8,z5,z6]),(0,[z2,z171,z4,z5,z154,z36]),(0,[z1,z2,z873,z4,z5,z6])],[(0,[z1,z2,z874,z4,z5,z6]),(0,[z1,z2,z875,z4,z5,z6]),(0,[z876,z2,z8,z4,z5,z6])],[(1,[z1,z709,z2,z5,z6]),(0,[z1,z709,z2,z4,z5,z6]),(0,[z1,z2,z77,z4,z78,z6]),(0,[z1,z2,z163,z4,z756,z5]),(0,[z1,z2,z740,z8,z4,z5])],[(0,[z1,z2,z4,z877,z5,z6]),(0,[z1,z2,z8,z4,z5,z878])]],
   [[(0,[z1,z205,z2,z4,z5,z6]),(0,[z1,z2,z879,z8,z4,z6]),(0,[z1,z880,z8,z4,z5,z6]),(0,[z1,z2,z8,z881,z5,z6]),(0,[z1,z8,z4,z5,z882,z6])],[(0,[z59,z60,z15,z4,z5,z6]),(0,[z59,z426,z15,z8,z4,z5]),(0,[z0,z2,z4,z573,z5,z6]),(0,[z79,z2,z8,z4,z5,z826]),(0,[z1,z2,z4,z5,z484,z36]),(0,[z1,z2,z10,z8,z398,z6]),(0,[z883,z2,z8,z4,z5,z6]),(0,[z2,z8,z4,z5,z6,z884])],[(0,[z1,z2,z8,z885,z5,z6]),(0,[z1,z205,z426,z2,z4,z5]),(0,[z162,z2,z8,z4,z5,z209]),(0,[z1,z2,z8,z754,z5,z6]),(0,[z1,z2,z8,z44,z377,z6]),(0,[z79,z2,z38,z4,z5,z107]),(0,[z1,z2,z8,z4,z5,z27]),(0,[z1,z392,z2,z4,z5,z6]),(0,[z1,z2,z265,z8,z6,z115]),(0,[z1,z81,z2,z8,z6,z45]),(0,[z1,z2,z11,z8,z387,z6])],[(0,[z1,z2,z886,z8,z4,z5]),(0,[z1,z887,z2,z8,z4,z5]),(0,[z1,z2,z8,z4,z888,z6]),(0,[z121,z1,z2,z197,z8,z6]),(0,[z71,z1,z2,z54,z8,z6]),(0,[z166,z1,z2,z4,z5,z36]),(0,[z1,z2,z4,z5,z6,z889]),(0,[z1,z118,z8,z4,z5,z234]),(0,[z1,z709,z2,z8,z5,z6])]],
   [[(0,[z14,z1,z301,z2,z8,z6]),(0,[z21,z2,z3,z4,z5,z209]),(0,[z79,z2,z8,z4,z5,z209]),(0,[z97,z2,z8,z4,z98,z6]),(0,[z1,z2,z890,z4,z5,z6]),(0,[z162,z2,z215,z4,z5,z6]),(0,[z1,z24,z2,z215,z4,z5]),(0,[z1,z2,z62,z334,z5,z6]),(0,[z162,z2,z163,z4,z5,z36])],[(0,[z1,z2,z8,z4,z891,z6]),(0,[z1,z2,z892,z4,z5,z6]),(0,[z1,z8,z4,z893,z5,z6]),(0,[z1,z2,z8,z4,z746,z6]),(0,[z1,z34,z2,z8,z834,z5])],[(0,[z59,z841,z8,z4,z5,z6]),(0,[z21,z2,z4,z119,z5,z154]),(0,[z1,z2,z340,z8,z4,z6]),(0,[z105,z109,z2,z8,z5,z6]),(0,[z2,z8,z4,z5,z6,z894]),(0,[z1,z2,z8,z4,z5,z895]),(0,[z1,z896,z8,z4,z5,z6]),(0,[z1,z2,z35,z8,z5,z169])],[(0,[z1,z2,z8,z897,z5,z6]),(0,[z2,z744,z8,z4,z5,z6]),(0,[z79,z21,z2,z163,z4,z5]),(0,[z1,z2,z215,z4,z5,z107]),(0,[z898,z1,z2,z8,z4,z6]),(0,[z162,z24,z2,z8,z4,z5]),(0,[z2,z163,z4,z5,z114,z36])]],
   [[(0,[z1,z899,z2,z8,z5,z6]),(0,[z1,z900,z2,z8,z4,z5]),(0,[z1,z164,z2,z63,z8,z6]),(0,[z1,z2,z8,z4,z901,z6]),(0,[z0,z67,z2,z4,z5,z6])],[(0,[z1,z2,z8,z902,z5,z6]),(0,[z1,z2,z903,z4,z5,z6]),(0,[z2,z8,z4,z98,z707,z6]),(0,[z2,z8,z4,z5,z154,z826]),(0,[z9,z1,z91,z8,z139,z6]),(0,[z1,z2,z8,z4,z5,z723])],[(0,[z1,z2,z8,z904,z5,z6]),(0,[z1,z2,z246,z4,z5,z6]),(0,[z21,z2,z3,z4,z5,z193]),(0,[z71,z2,z54,z8,z55,z6])],[(0,[z1,z22,z508,z4,z5,z6]),(0,[z1,z2,z8,z4,z905,z6]),(0,[z1,z2,z8,z4,z906,z6]),(0,[z1,z2,z740,z8,z4,z12])]],
   [[(0,[z101,z841,z8,z4,z5,z6]),(0,[z1,z2,z907,z4,z5,z6]),(0,[z1,z2,z8,z4,z908,z6]),(0,[z1,z2,z8,z4,z5,z909]),(0,[z2,z8,z4,z5,z154,z209]),(0,[z1,z910,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z911,z6]),(0,[z1,z122,z8,z74,z5,z6]),(0,[z1,z2,z8,z280,z5,z6]),(0,[z1,z2,z11,z8,z6,z45])],[(0,[z1,z2,z731,z8,z5,z6]),(0,[z1,z2,z8,z5,z6,z912]),(0,[z1,z2,z8,z913,z5,z6])],[(0,[z102,z841,z8,z4,z5,z6]),(0,[z71,z2,z8,z4,z55,z6]),(0,[z162,z2,z8,z4,z5,z154]),(0,[z1,z2,z10,z8,z6,z45]),(0,[z1,z2,z914,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z915]),(0,[z1,z2,z916,z8,z4,z5]),(0,[z917,z1,z2,z8,z4,z6]),(0,[z1,z2,z8,z918,z5,z6]),(0,[z71,z2,z535,z8,z4,z6]),(0,[z1,z2,z919,z8,z5,z6])]],
   [[(0,[z1,z164,z476,z2,z8,z5]),(0,[z21,z2,z65,z3,z4,z5]),(0,[z1,z2,z8,z4,z920,z6])],[(0,[z21,z2,z174,z4,z5,z6]),(0,[z1,z2,z54,z8,z5,z6]),(0,[z1,z2,z8,z4,z5,z826]),(0,[z79,z2,z38,z4,z5,z6]),(0,[z1,z2,z8,z4,z921,z6]),(0,[z1,z17,z2,z4,z5,z27]),(0,[z1,z2,z8,z4,z922,z6])],[(0,[z1,z2,z65,z215,z4,z5]),(0,[z1,z923,z8,z4,z5,z6]),(1,[z79,z2,z38,z4,z5]),(0,[z1,z924,z2,z8,z4,z5])],[(0,[z1,z205,z301,z2,z5,z6]),(0,[z14,z1,z164,z2,z8,z6]),(0,[z79,z2,z174,z8,z4,z5]),(0,[z1,z17,z18,z4,z559,z5]),(0,[z1,z122,z626,z8,z5,z6]),(0,[z43,z1,z8,z4,z123,z6]),(0,[z1,z2,z174,z4,z5,z36]),(1,[z1,z2,z4,z756,z5])]],
   [[(0,[z1,z2,z925,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z209]),(0,[z1,z2,z11,z8,z236,z6]),(1,[z2,z8,z4,z5,z826]),(0,[z1,z926,z2,z8,z4,z5]),(0,[z1,z2,z8,z927,z5,z6]),(0,[z9,z1,z91,z8,z5,z6]),(0,[z1,z40,z2,z4,z756,z5])],[(1,[z1,z731,z8,z5,z6]),(0,[z1,z2,z928,z8,z5,z6]),(0,[z1,z130,z8,z4,z82,z6]),(0,[z87,z1,z2,z740,z8,z4])],[(0,[z1,z2,z929,z4,z5,z6]),(0,[z1,z2,z215,z4,z5,z6]),(0,[z2,z171,z4,z5,z6,z89]),(0,[z1,z17,z18,z4,z5,z27]),(0,[z1,z8,z4,z5,z930,z6]),(0,[z1,z2,z163,z4,z5,z36]),(0,[z1,z931,z8,z4,z5,z6])],[(0,[z59,z476,z15,z8,z4,z5]),(0,[z1,z2,z932,z4,z5,z6]),(0,[z0,z2,z171,z4,z5,z6]),(0,[z1,z2,z8,z4,z5,z933]),(0,[z1,z2,z38,z4,z119,z5]),(1,[z1,z774,z4,z5,z6]),(0,[z1,z2,z333,z8,z5,z6]),(0,[z1,z2,z8,z934,z5,z6]),(0,[z162,z2,z4,z119,z5,z6])]],
   [[(0,[z1,z2,z8,z935,z5,z6]),(0,[z1,z709,z2,z334,z5,z6]),(0,[z1,z2,z936,z4,z5,z6])],[(0,[z2,z8,z4,z5,z154,z569]),(0,[z1,z2,z8,z4,z937,z6]),(0,[z121,z2,z340,z8,z229,z6]),(0,[z23,z1,z2,z38,z4,z5]),(0,[z1,z774,z8,z4,z5,z6]),(0,[z1,z2,z91,z8,z139,z6]),(0,[z938,z2,z8,z4,z5,z6])],[(0,[z1,z205,z2,z63,z4,z6]),(0,[z1,z2,z8,z4,z5,z939]),(0,[z1,z2,z940,z8,z5,z6]),(0,[z2,z8,z754,z229,z5,z6]),(0,[z1,z2,z941,z4,z5,z6]),(0,[z942,z2,z8,z4,z5,z6]),(0,[z1,z2,z265,z8,z82,z6]),(0,[z1,z2,z35,z8,z834,z5])],[(0,[z1,z2,z8,z4,z5,z943]),(0,[z1,z2,z944,z8,z4,z6]),(0,[z1,z2,z8,z945,z5,z6]),(0,[z1,z17,z4,z5,z234,z6]),(0,[z1,z2,z4,z946,z5,z6]),(0,[z1,z130,z91,z8,z5,z6]),(0,[z1,z2,z8,z4,z12,z13])]],
   [[(0,[z21,z16,z2,z3,z4,z5]),(0,[z1,z2,z8,z947,z5,z6]),(0,[z1,z2,z948,z8,z4,z5]),(0,[z23,z2,z8,z4,z5,z826]),(0,[z2,z8,z4,z5,z6,z949]),(0,[z1,z81,z8,z280,z82,z6])],[(0,[z1,z2,z8,z4,z5,z950]),(0,[z1,z2,z951,z4,z5,z6])],[(0,[z1,z2,z8,z952,z5,z6]),(0,[z1,z2,z8,z953,z5,z6]),(0,[z1,z2,z954,z8,z4,z6]),(0,[z1,z2,z144,z4,z6,z145]),(0,[z1,z2,z4,z746,z6,z145]),(0,[z1,z2,z8,z4,z834,z5])],[(0,[z1,z2,z8,z4,z955,z6]),(0,[z121,z2,z523,z8,z5,z6]),(0,[z1,z2,z10,z8,z139,z6]),(1,[z162,z2,z163,z4,z5]),(0,[z1,z2,z10,z8,z44,z6])]],
   [[(0,[z1,z2,z8,z4,z5,z956]),(0,[z356,z1,z2,z163,z4,z5]),(0,[z1,z957,z2,z4,z5,z6]),(0,[z1,z122,z731,z8,z5,z6]),(0,[z1,z2,z8,z139,z6,z115]),(0,[z1,z2,z8,z958,z5,z6]),(0,[z1,z2,z88,z740,z8,z4])],[(0,[z1,z2,z38,z4,z5,z6]),(0,[z162,z2,z3,z4,z5,z6]),(0,[z121,z2,z8,z229,z5,z6]),(0,[z1,z2,z8,z4,z5,z959]),(0,[z1,z2,z8,z960,z5,z6]),(0,[z1,z17,z774,z4,z5,z6]),(0,[z1,z2,z8,z4,z961,z6]),(0,[z1,z2,z8,z4,z962,z6]),(0,[z1,z24,z8,z4,z141,z5])],[(0,[z1,z205,z476,z2,z4,z5]),(0,[z1,z2,z963,z8,z5,z6]),(0,[z1,z91,z731,z8,z5,z6]),(0,[z9,z1,z91,z8,z19,z6]),(0,[z1,z2,z8,z4,z964,z6]),(0,[z1,z2,z4,z119,z756,z5])],[(0,[z1,z2,z8,z4,z965,z6]),(0,[z1,z17,z2,z4,z5,z209]),(0,[z1,z966,z8,z4,z5,z6]),(0,[z1,z967,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z968,z6]),(0,[z9,z1,z8,z5,z387,z6])]],
   [[(0,[z1,z2,z8,z5,z6,z969]),(0,[z1,z8,z4,z5,z775,z6]),(0,[z1,z118,z2,z4,z5,z56]),(0,[z1,z2,z11,z8,z710,z6])],[(0,[z1,z2,z8,z970,z5,z6]),(0,[z1,z2,z971,z8,z4,z6]),(0,[z1,z2,z972,z8,z4,z5]),(0,[z21,z2,z215,z4,z5,z6]),(0,[z1,z8,z4,z5,z973,z6]),(0,[z1,z40,z2,z480,z4,z5]),(0,[z1,z2,z8,z4,z5,z974]),(0,[z1,z975,z8,z4,z5,z6])],[(0,[z1,z60,z2,z4,z5,z6]),(0,[z1,z2,z976,z8,z5,z6]),(0,[z1,z977,z8,z4,z5,z6]),(0,[z1,z2,z8,z4,z978,z5]),(0,[z1,z2,z265,z8,z123,z6]),(0,[z1,z2,z10,z8,z710,z6])],[(0,[z1,z2,z65,z8,z4,z5]),(0,[z1,z2,z11,z8,z152,z6]),(0,[z1,z2,z8,z220,z5,z6]),(0,[z1,z979,z8,z4,z5,z6]),(0,[z1,z81,z333,z8,z82,z6]),(0,[z461,z1,z2,z11,z8,z6])]],
   [[(0,[z1,z2,z63,z8,z4,z6]),(0,[z1,z980,z8,z4,z5,z6])],[(0,[z1,z2,z8,z4,z981,z6]),(0,[z1,z2,z8,z4,z5,z982]),(0,[z79,z40,z2,z171,z4,z5]),(0,[z71,z2,z8,z4,z707,z6]),(0,[z1,z2,z11,z8,z6,z160]),(0,[z1,z2,z8,z4,z983,z6]),(0,[z1,z8,z4,z775,z123,z6]),(0,[z1,z2,z77,z4,z746,z6])],[(0,[z1,z2,z984,z8,z4,z6]),(0,[z1,z2,z985,z8,z4,z6]),(0,[z1,z2,z986,z4,z5,z6]),(0,[z105,z2,z8,z485,z5,z6]),(0,[z1,z2,z8,z987,z5,z6]),(0,[z988,z2,z8,z4,z5,z6]),(0,[z87,z1,z2,z88,z8,z4])],[(0,[z1,z2,z8,z4,z5,z989]),(0,[z1,z301,z2,z63,z8,z6]),(0,[z23,z2,z8,z4,z5,z154]),(0,[z1,z2,z8,z4,z401,z6]),(0,[z1,z2,z8,z4,z990,z6]),(0,[z1,z991,z2,z4,z5,z6])]],
   [[(0,[z121,z2,z8,z754,z5,z6])],[(0,[z1,z2,z992,z4,z5,z6]),(0,[z1,z164,z426,z2,z8,z5]),(0,[z1,z2,z8,z4,z993,z6]),(0,[z1,z2,z8,z4,z5,z994]),(0,[z1,z2,z8,z4,z995,z6]),(0,[z1,z2,z996,z4,z5,z6]),(0,[z997,z1,z2,z8,z4,z5]),(0,[z1,z2,z8,z4,z998,z6]),(0,[z1,z2,z8,z4,z99,z6]),(0,[z1,z2,z8,z4,z999,z6]),(0,[z1000,z2,z8,z4,z5,z6])],[(0,[z14,z1,z2,z8,z4,z6]),(0,[z105,z2,z8,z106,z5,z6]),(0,[z1,z774,z4,z80,z5,z6]),(0,[z1,z2,z8,z5,z6,z1001]),(1,[z1,z2,z8,z834,z5])],[(0,[z2,z841,z8,z4,z5,z6]),(0,[z1,z2,z1002,z8,z4,z6]),(0,[z1,z1003,z2,z8,z4,z5]),(0,[z1,z2,z8,z1004,z5,z6]),(0,[z1,z2,z8,z4,z1005,z6]),(0,[z1,z2,z1006,z4,z5,z6])]],
   [[(1,[z841,z8,z4,z5,z6]),(0,[z1,z1007,z2,z8,z4,z5]),(0,[z1,z2,z171,z4,z5,z209]),(0,[z1,z1008,z2,z8,z4,z5]),(0,[z1,z2,z8,z1009,z5,z6]),(0,[z9,z1,z91,z8,z401,z6])],[(0,[z1,z1010,z2,z4,z5,z6]),(0,[z79,z288,z2,z8,z4,z5]),(0,[z162,z2,z8,z4,z5,z107]),(0,[z1,z18,z774,z4,z5,z6]),(0,[z43,z1,z8,z4,z216,z6])],[(0,[z1,z2,z1011,z8,z5,z6]),(0,[z1,z1012,z8,z4,z5,z6]),(0,[z79,z2,z38,z8,z4,z5]),(0,[z1,z2,z38,z4,z5,z36]),(0,[z9,z1,z91,z8,z99,z6])],[(0,[z1,z2,z8,z4,z1013,z6]),(0,[z1,z16,z2,z8,z4,z5]),(0,[z1,z2,z8,z1014,z5,z6]),(0,[z1,z2,z1015,z8,z5,z6]),(0,[z79,z2,z8,z4,z5,z107]),(0,[z1,z2,z8,z4,z5,z1016]),(0,[z1,z2,z8,z4,z775,z6]),(0,[z1,z2,z8,z4,z1017,z6])]],
   [[(0,[z1,z2,z8,z4,z5,z1018])],[(0,[z1,z2,z1019,z4,z5,z6]),(0,[z1,z2,z1020,z8,z5,z6])],[(0,[z1,z1021,z8,z4,z5,z6]),(0,[z79,z2,z4,z49,z5,z107]),(0,[z1,z2,z11,z8,z19,z6]),(0,[z1,z8,z4,z5,z723,z92])],[(0,[z1,z2,z8,z4,z5,z1022]),(0,[z1,z2,z8,z4,z1023,z5]),(0,[z1,z2,z8,z44,z19,z6]),(0,[z1,z2,z740,z8,z4,z13])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 4 128 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 555) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 555).take 439) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 994)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [555, 439] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 92).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 92).take 36).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 128)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [92, 36] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 4) (nb2 := 128) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_92205

theorem PEqualNP.Outside.L_meta_92205 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372928 * 2 ^ 32 + 3970476032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372928 * 2 ^ 32 + 3970476032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92205.solve