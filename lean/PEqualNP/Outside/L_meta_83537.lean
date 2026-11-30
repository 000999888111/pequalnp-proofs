import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83537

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
  Nat.testBit (3938511040 * 2 ^ 32 + 3904940160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x920af81bc06f06da#64 ++ 0x12415f03780de0db#64 ++ 0x3f9ff83fc0ff1ffd#64 ++ 0x67f3ff07f81fe3ff#64 : BitVec 256),
   (0x01260ac55b157169#64 ++ 0x0024c158ab62ae2d#64 ++ 0xdbe61fc7ff1ff1ff#64 ++ 0xbb7cc3f8ffe3fe3f#64 : BitVec 256),
   (0x00d81568ada2ba30#64 ++ 0x801b02ad15b45746#64 ++ 0xeff81ff8ffe3fe3f#64 ++ 0xfdff03ff1ffc7fc7#64 : BitVec 256),
   (0x49f561f607d81d80#64 ++ 0x493eac3ec0fb03b0#64 ++ 0x7fffe1ff07fc1fc1#64 ++ 0xcffffc3fe0ff83f8#64 : BitVec 256),
   (0xc67fbe0006ffc000#64 ++ 0x38cff7c000dff800#64 ++ 0x737ffe0007ffe006#64 ++ 0x0e6fffc000fffc00#64 : BitVec 256),
   (0x3effdfbff0000000#64 ++ 0x07dffbf7fe000000#64 ++ 0x82fffffff8000007#64 ++ 0xf05fffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [13, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0000004009003020 0x0000000801200604 0xcbe01fc0ff03f03f 0xb97c03f81fe07e07

def z1 : W := mkw 0x00d81568ada2ba30 0x801b02ad15b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z2 : W := mkw 0x01fe1fedffb7fb79 0x803fc3fdbff6ff6f 0xfffe1fffffffffff 0xffffc3ffffffffff

def z3 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0x82fffffff8000007 0xf05fffffff000000

def z4 : W := mkw 0x49f561f607d81d80 0x493eac3ec0fb03b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z5 : W := mkw 0x920af81bc06f06da 0x12415f03780de0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z6 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z7 : W := mkw 0x0008100880220210 0x0001020110044042 0x2418003800e00e00 0x44830007001c01c0

def z8 : W := mkw 0x01260ac55b157169 0x0024c158ab62ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z9 : W := mkw 0x0000601200480480 0x00000c0240090090 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z10 : W := mkw 0x4925609602580580 0x4924ac12c04b00b0 0x1007e007001c01c0 0x0200fc00e0038038

def z11 : W := mkw 0x010000c559003169 0x00200018ab20062d 0x888001c7f80011f9 0xb1100038ff00023f

def z12 : W := mkw 0x4075200006d80000 0x080ea40000db0000 0x737fe00007fc0000 0x0e6ffc0000ff8000

def z13 : W := mkw 0xbeffffbff06f06da 0x17dffff7fe0de0db 0xbffffffff8ff1fff 0xf7ffffffff1fe3ff

def z14 : W := mkw 0xc000200006ffc000 0x3800040000dff800 0x7100000007ffe000 0x0e20000000fffc00

def z15 : W := mkw 0x0000000000000000 0x0000000000000000 0x2f98003800e01e01 0x45f30007001c03c0

def z16 : W := mkw 0x01f60fe57f95f969 0x803ec1fcaff2bf2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z17 : W := mkw 0x00020a0158056069 0x000041402b00ac0d 0x80001e00f803e03e 0x300003c01f007c07

def z18 : W := mkw 0x920a9809c027025a 0x124153013804e04b 0x00001800c003003c 0x2000030018006007

def z19 : W := mkw 0x00d8757aadeabeb0 0x801b0eaf55bd57d6 0xffffffffffffffff 0xffffffffffffffff

def z20 : W := mkw 0x38f541bff0000000 0x071ea837fe000000 0x82ffe1fff8000001 0xf05ffc3fff000000

def z21 : W := mkw 0x098061f601481d80 0x41300c3ec02903b0 0x3f9fe1ff00fc1fc1 0xc7f3fc3fe01f83f8

def z22 : W := mkw 0x3fffdfbff2154149 0x07fffbf7fe42a829 0x92fffffff81c01c7 0xf25fffffff038038

def z23 : W := mkw 0x49fd75feaffabfb0 0xc93faebfd5ff57f6 0xffffffffffffffff 0xffffffffffffffff

def z24 : W := mkw 0x7fffffffffdd7de9 0x4ffffffffffbafbd 0xffffffffffffffff 0xffffffffffffffff

def z25 : W := mkw 0x48f5613206d80c80 0x491eac2640db0190 0x777fe03807fc0e00 0x4eeffc0700ff81c0

def z26 : W := mkw 0x7ffffffff7d81d80 0x4ffffffffefb03b0 0xfffffffffffc1fc7 0xffffffffffff83f8

def z27 : W := mkw 0x00d81568ada2ba30 0x801b02ad15b45746 0xc0601fc0ff03e03e 0xb80c03f81fe07c07

def z28 : W := mkw 0xc77fbec41ffff121 0x38eff7d883fffe24 0xf37fffc03fffe006 0x9e6ffff807fffc00

def z29 : W := mkw 0x00d005602d80b820 0x801a00ac05b01704 0xcbe01fc0ff03f03f 0xb97c03f81fe07e07

def z30 : W := mkw 0xcffffff607ffdd80 0x79fffffec0fffbb0 0x7fffffff07ffffc7 0xcfffffffe0fffff8

def z31 : W := mkw 0x00d0012000000000 0x001a002400000000 0x02f801f800000001 0xc05f003f00000000

def z32 : W := mkw 0x000000400d80b820 0x8000000801b01704 0x400000000700e000 0x0800000000e01c00

def z33 : W := mkw 0x00800168a9003a30 0x8010002d15200746 0x8c8001f8f8001e39 0xf190003f1f0003c7

def z34 : W := mkw 0x1000401bc00006da 0x02000803780000db 0x0c80003fc0001ff9 0x61900007f80003ff

def z35 : W := mkw 0xc77fbec55ffff169 0x38eff7d8abfffe2d 0xfbffffc7fffff1ff 0xbf7ffff8fffffe3f

def z36 : W := mkw 0x417520c407d81100 0x082ea41880fb0220 0x7bffe1c707fc11c1 0x8f7ffc38e0ff8238

def z37 : W := mkw 0x0000200000480480 0x0000040000090090 0x3d00000000fc1fc0 0x07a00000001f83f8

def z38 : W := mkw 0x41772ac55fdd7169 0x082ee558abfbae2d 0xfbffffc7fffff1ff 0xbf7ffff8fffffe3f

def z39 : W := mkw 0x4df567f607d8dd80 0x69beacfec0fb1bb0 0x7fffe7ff07fcffc3 0xcffffcffe0ff9ff8

def z40 : W := mkw 0x122eda9fd0000000 0x0245db53fa000000 0x82fffffff8000007 0xf05fffffff000000

def z41 : W := mkw 0x067f9e0004a28000 0x00cff3c000945000 0x637ffe0007e3e006 0x0c6fffc000fc7c00

def z42 : W := mkw 0x3effdffffda2ba30 0x87dffbffffb45746 0xefffffffffe3fe3f 0xfdfffffffffc7fc7

def z43 : W := mkw 0x3ea7cbbff0000000 0x07d4f977fe000000 0x8087e1fff8000001 0xf010fc3fff000000

def z44 : W := mkw 0x06ff9f28a0000000 0x00dff3e514000000 0x82fffff8f8000007 0xf05fffff1f000000

def z45 : W := mkw 0x00260a0002154000 0x0004c1400042a800 0x53661e00071fe006 0x0a6cc3c000e3fc00

def z46 : W := mkw 0x80002000006f06da 0x10000400000de0db 0x3d00000000ff1ff8 0x07a00000001fe3ff

def z47 : W := mkw 0x3effdfbff4a28a10 0x87dffbf7fe945142 0xa6fffffff8e00e07 0xf4dfffffff1c01c0

def z48 : W := mkw 0x3e27ca9750000000 0x07c4f952ea000000 0x82e7ffc7f8000007 0xb05cfff8ff000000

def z49 : W := mkw 0x098041fea9003fb0 0xc130083fd52007f6 0x8c8001fff8001ff9 0xf190003fff0003ff

def z50 : W := mkw 0x92d8f53aa4ea8e92 0x925b1ea7549d51d2 0x2419e03800e00e00 0x44833c07001c01c0

def z51 : W := mkw 0x92dafd7bedefbefa 0x925b5faf7dbdf7df 0xffffffffffffffff 0xffffffffffffffff

def z52 : W := mkw 0xc627aa00025d4000 0x38c4f540004ba800 0x1007e000001c0000 0x0200fc0000038000

def z53 : W := mkw 0x09d041f605801d80 0x413a083ec0b003b0 0x6ff801ff07e01fc1 0xcdff003fe0fc03f8

def z54 : W := mkw 0x00260a8550000000 0x0004c150aa000000 0x82e61fc7f8000007 0xb05cc3f8ff000000

def z55 : W := mkw 0x067f9e0000000000 0x00cff3c000000000 0x027ffe0000000006 0x004fffc000000000

def z56 : W := mkw 0x920af85bcdefbefa 0x92415f0b79bdf7df 0x7f9ff83fc7fffffd 0x6ff3ff07f8ffffff

def z57 : W := mkw 0x825abc0004ef8000 0x104b5780009df000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z58 : W := mkw 0x80002000006a0692 0x10000400000d40d2 0x2400000000e00e00 0x04800000001c01c0

def z59 : W := mkw 0x49276a97525d45c9 0x4924ed52ea4ba8b9 0x1007e007001c01c0 0x0200fc00e0038038

def z60 : W := mkw 0x932efadfdb7f77fb 0x1265df5bfb6feeff 0xffffffffffffffff 0xffffffffffffffff

def z61 : W := mkw 0x012400c55b103169 0x00248018ab62062d 0xdbe601c7ff1c11f9 0xbb7cc038ffe3823f

def z62 : W := mkw 0x920a9a09d827627b 0x124153413b04ec4f 0x80001e00f803e03e 0x300003c01f007c07

def z63 : W := mkw 0x077f9ec55b157169 0x00eff3d8ab62ae2d 0xdbffffc7ff1ff1ff 0xbb7ffff8ffe3fe3f

def z64 : W := mkw 0x820ab800006f0000 0x10415700000de000 0x331ff80000ff0004 0x0663ff00001fe000

def z65 : W := mkw 0x000000400da2ba30 0x8000000801b45746 0xefe01fc0ffe3fe3f 0xbdfc03f81ffc7fc7

def z66 : W := mkw 0x410020400fdd7de9 0x4820040801fbafbd 0x7d00000007fffff8 0x0fa0000000ffffff

def z67 : W := mkw 0x49f76bf75fdd7de9 0x493eed7eebfbafbd 0xffffffffffffffff 0xffffffffffffffff

def z68 : W := mkw 0x00d81528a4a28a10 0x801b02a514945142 0x2418003800e00e00 0x44830007001c01c0

def z69 : W := mkw 0x9208f01a806a0692 0x12411e03500d40d2 0x2419e03800e00e00 0x44833c07001c01c0

def z70 : W := mkw 0x3e27ca9750000000 0x07c4f952ea000000 0x0007e00700000000 0x0000fc00e0000000

def z71 : W := mkw 0xfeffffbff6ffc000 0x3fdffff7fedff800 0xf3ffffffffffe007 0xfe7ffffffffffc00

def z72 : W := mkw 0x41d83568affabfb0 0xc83b06ad15ff57f6 0xfff81ff8ffffffff 0xffff03ff1fffffff

def z73 : W := mkw 0x1000401bc0000000 0x0200080378000000 0x0080003fc0000001 0x60100007f8000000

def z74 : W := mkw 0x3effdfbff00006da 0x07dffbf7fe0000db 0x8efffffff8001fff 0xf1dfffffff0003ff

def z75 : W := mkw 0x00081408a822a230 0x8001028115045446 0x80001e00f803e03e 0x300003c01f007c07

def z76 : W := mkw 0xd67ffe1bc6ffc6da 0x3acfffc378dff8db 0x7ffffe3fc7ffffff 0x6fffffc7f8ffffff

def z77 : W := mkw 0x398041fff9003169 0x0730083fff20062d 0x888001fff80011f9 0xf110003fff00023f

def z78 : W := mkw 0x010000400b157169 0x002000080162ae2d 0x59000000071ff1f8 0x0b20000000e3fe3f

def z79 : W := mkw 0x120ad81bc0000000 0x02415b0378000000 0x029ff83fc0000005 0x6053ff07f8000000

def z80 : W := mkw 0x012402c41b107121 0x0024805883620e24 0xc06007c03f00e002 0x980c00f807e01c00

def z81 : W := mkw 0x00d81528a4a28000 0x001b02a514945000 0xe3f81ff8ffe3e007 0xfc7f03ff1ffc7c00

def z82 : W := mkw 0x1000601bc04806da 0x02000c03780900db 0x3f9fe03fc0fc1ff9 0x67f3fc07f81f83ff

def z83 : W := mkw 0x860a9e000027c000 0x30c153c00004f800 0x00001e000003e006 0x000003c000007c00

def z84 : W := mkw 0x01260ac553155149 0x0024c158aa62aa29 0x5be601c7071c11c1 0x8b7cc038e0e38238

def z85 : W := mkw 0x49f561f607d81d80 0x493eac3ec0fb03b0 0x6479e1f807e00e00 0xcc8f3c3f00fc01c0

def z86 : W := mkw 0x4100605207d81d80 0x48200c0a40fb03b0 0x7f9fe03f07fc1fc1 0x4ff3fc07e0ff83f8

def z87 : W := mkw 0x040006000000c000 0x208000c000001800 0x000006000000e002 0x000000c000001c00

def z88 : W := mkw 0x01260ac55b157169 0x0024c158ab62ae2d 0x59060007071ff1f8 0x0b20c000e0e3fe3f

def z89 : W := mkw 0x00800128a0000000 0x0010002514000000 0x808001f8f8000001 0xf010003f1f000000

def z90 : W := mkw 0xdbfffdffefffbffa 0xdb7fffbffdfff7ff 0xffffffffffffffff 0xffffffffffffffff

def z91 : W := mkw 0x0008100880220210 0x0001020110044042 0x00001800c003003c 0x2000030018006007

def z92 : W := mkw 0x00020a0150000000 0x000041402a000000 0x80001e00f8000006 0x300003c01f000000

def z93 : W := mkw 0x4100204007d81d80 0x4820040800fb03b0 0x7d00000007fc1fc0 0x0fa0000000ff83f8

def z94 : W := mkw 0x0000000000050048 0x000000000000a009 0x19000000001f11f8 0x032000000003e23f

def z95 : W := mkw 0x0002080140050048 0x000041002800a009 0x1b861807c01f11fd 0x2370c300f803e23f

def z96 : W := mkw 0x0000200000480000 0x0000040000090000 0x331fe00000fc0000 0x0663fc00001f8000

def z97 : W := mkw 0x2eff9fa430000000 0x05dff3f486000000 0x827fffc038000006 0x904ffff807000000

def z98 : W := mkw 0x0000000000000000 0x0000000000000000 0x0b801800c003103d 0x2170030018006207

def z99 : W := mkw 0x0008100880220210 0x0001020110044042 0x2f981838c0e31e3d 0x65f30307181c63c7

def z100 : W := mkw 0xc659b40006ffc000 0x38cb368000dff800 0x7119e00007ffe000 0x0e233c0000fffc00

def z101 : W := mkw 0x0100004003101100 0x0020000800620220 0x59000000071c11c0 0x0b20000000e38238

def z102 : W := mkw 0x4df507e40790d900 0x69bea0fc80f21b20 0x406007c00700e002 0x880c00f800e01c00

def z103 : W := mkw 0x00d0052020000000 0x001a00a404000000 0x806007c038000002 0x900c00f807000000

def z104 : W := mkw 0x822eba00027f4000 0x1045d740004fe800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z105 : W := mkw 0x000000400da2ba30 0x8000000801b45746 0x6d00000007e3fe38 0x0da0000000fc7fc7

def z106 : W := mkw 0x08fd55bea0000000 0x011faab7d4000000 0x82fffffff8000007 0xf05fffffff000000

def z107 : W := mkw 0xc67fbe0886ffc210 0x38cff7c110dff842 0x7ffffe38c7fffe3f 0x6fffffc718ffffc7

def z108 : W := mkw 0x49f501e407901900 0x493ea03c80f20320 0x6ff801f807e01e01 0xcdff003f00fc03c0

def z109 : W := mkw 0x0058140004a28000 0x000b028000945000 0x63781e0007e3e006 0x0c6f03c000fc7c00

def z110 : W := mkw 0xdbf7e9f747dd1dca 0x5b7efd3ee8fba3b9 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z111 : W := mkw 0xc6ffbf68affffa30 0xb8dff7ed15ffff46 0xfffffff8fffffe3f 0xffffffff1fffffc7

def z112 : W := mkw 0xdbfdf1fe87fa1f92 0x5b7fbe3fd0ff43f2 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z113 : W := mkw 0x80002000004d04ca 0x100004000009a099 0x10000000001c01c0 0x0200000000038038

def z114 : W := mkw 0x0008701a806a0690 0x00010e03500d40d2 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z115 : W := mkw 0x08d1413200000000 0x011a282640000000 0x0019e03800000000 0x40033c0700000000

def z116 : W := mkw 0x86da9f68ada7fa30 0xb0db53ed15b4ff46 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z117 : W := mkw 0xc77fbe8556ffc149 0x38eff7d0aadff829 0x737ffe0707ffe1c6 0x0e6fffc0e0fffc38

def z118 : W := mkw 0x388041fff9003a30 0x8710083fff200746 0x8c8001fff8001e39 0xf190003fff0003c7

def z119 : W := mkw 0x4425020002104000 0x2884a04000420800 0x0000000000000000 0x0000000000000000

def z120 : W := mkw 0x2cd1052020000000 0x059a20a404000000 0x0000000000000000 0x0000000000000000

def z121 : W := mkw 0x00d81568ada2ba30 0x801b02ad15b45746 0xac9801f8f8e01e39 0xf593003f1f1c03c7

def z122 : W := mkw 0x930af8dfd96f37fb 0x12615f1bfb2de6ff 0xbf9ff9fff8ff1ffd 0xf7f3ff3fff1fe3ff

def z123 : W := mkw 0x0100000002154149 0x002000000042a829 0x10000000001c01c0 0x0200000000038038

def z124 : W := mkw 0x3f27ca9752154149 0x07e4f952ea42a829 0x1007e007001c01c0 0x0200fc00e0038038

def z125 : W := mkw 0xbedbfd3be06f06da 0x17db7fa77c0de0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z126 : W := mkw 0x3effdfbff2154000 0x07dffbf7fe42a800 0xd3ffffffff1fe007 0xfa7fffffffe3fc00

def z127 : W := mkw 0x388041bff0000000 0x07100837fe000000 0x808001fff8000001 0xf010003fff000000

def z128 : W := mkw 0x49f561b602580580 0x493eac36c04b00b0 0x12ffe1ff001c01c1 0xc25ffc3fe0038038

def z129 : W := mkw 0x48f561b604c80c80 0x491eac36c0990190 0x26ffe1ff00e00e01 0xc4dffc3fe01c01c0

def z130 : W := mkw 0x0000000158002069 0x000000002b00040d 0x80000000f8000038 0x300000001f000007

def z131 : W := mkw 0xc27fb80006ff0000 0x184ff70000dfe000 0x737ff80007ff0004 0x0e6fff0000ffe000

def z132 : W := mkw 0x098041f601001d80 0x4130083ec02003b0 0x0c8001ff00001fc1 0xc190003fe00003f8

def z133 : W := mkw 0x09d855feada2bfb0 0xc13b0abfd5b457f6 0xeff81fffffe3ffff 0xfdff03fffffc7fff

def z134 : W := mkw 0x3effdffff5801800 0x07dffbfffeb00300 0xefffffffffe01e07 0xfdfffffffffc03c0

def z135 : W := mkw 0x3ef7cbb750000000 0x07def976ea000000 0x02ffe1ff00000001 0xc05ffc3fe0000000

def z136 : W := mkw 0x00800168a9003a30 0x8010002d15200746 0xcfe01ff8ff03fe3f 0xf9fc03ff1fe07fc7

def z137 : W := mkw 0x4ffffff607d81d80 0x49fffffec0fb03b0 0x7fffffff07fc1fc7 0xcfffffffe0ff83f8

def z138 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z139 : W := mkw 0x01f401e407901900 0x003e803c80f20320 0x7ffe01ff07fc1fc1 0xcfffc03fe0ff83f8

def z140 : W := mkw 0x9200e01200480482 0x12401c0240090090 0x0001e00000000000 0x00003c0000000000

def z141 : W := mkw 0x49f769f747dd1dc8 0x493eed3ee8fba3b9 0x7ffff9ffc7ff1ffd 0xefffff3ff8ffe3ff

def z142 : W := mkw 0xd77ffedfdffff7fb 0x3aefffdbfbfffeff 0xffffffffffffffff 0xffffffffffffffff

def z143 : W := mkw 0x08f541b600000000 0x011ea836c0000000 0x02ffe1ff00000001 0xc05ffc3fe0000000

def z144 : W := mkw 0x060a9e0000000000 0x00c153c000000000 0x00001e0000000006 0x000003c000000000

def z145 : W := mkw 0x00d8156005a29800 0x001b02ac00b45300 0x6ff81ff807e3fe07 0xcdff03ff00fc7fc0

def z146 : W := mkw 0x1002481bc00506da 0x020049037800a0db 0x1f86183fc01f1ffd 0x63f0c307f803e3ff

def z147 : W := mkw 0x920af85bc96f36fa 0x12415f0b792de6df 0xffffffffffffffff 0xffffffffffffffff

def z148 : W := mkw 0x49f561f60ffabfb0 0xc93eac3ec1ff57f6 0x7fffe1ff07fffff9 0xcffffc3fe0ffffff

def z149 : W := mkw 0x0080016001001800 0x0010002c00200300 0x0c8001f800001e01 0xc190003f000003c0

def z150 : W := mkw 0x49f501e407901900 0x493ea03c80f20320 0x5be601c7071c11c1 0x8b7cc038e0e38238

def z151 : W := mkw 0x498061f607d81d80 0x49300c3ec0fb03b0 0x7d8001ff07fc1fc1 0xcfb0003fe0ff83f8

def z152 : W := mkw 0xc67ffe1206ffc480 0x38cfffc240dff890 0x7ffffe3f07ffffc7 0x4fffffc7e0fffff8

def z153 : W := mkw 0x447506000690c000 0x288ea0c000d21800 0x406006000700e002 0x080c00c000e01c00

def z154 : W := mkw 0xc601a00000480000 0x38c0340000090000 0x0001e00000000000 0x00003c0000000000

def z155 : W := mkw 0xc00020400ffffa30 0xb800040801ffff46 0x7d00000007fffe38 0x0fa0000000ffffc7

def z156 : W := mkw 0x2cf507a430000000 0x059ea0f486000000 0x806007c038000002 0x900c00f807000000

def z157 : W := mkw 0xcfffbfe407ffd900 0x79fff7fc80fffb20 0x737fffc007ffe006 0x8e6ffff800fffc00

def z158 : W := mkw 0x820ab808806f0210 0x10415701100de042 0x3f9ff838c0ff1e3d 0x67f3ff07181fe3c7

def z159 : W := mkw 0x2cf547b630000000 0x059ea8f6c6000000 0x82ffe7ff38000003 0xd05ffcffe7000000

def z160 : W := mkw 0x00260a400b157020 0x0004c1480162ae04 0xdbe61fc0ff1ff03f 0xbb7cc3f81fe3fe07

def z161 : W := mkw 0x09f74bf75b157169 0x013ee97eeb62ae2d 0xdbffffffff1ff1ff 0xfb7fffffffe3fe3f

def z162 : W := mkw 0x00260a8552154000 0x0004c150aa42a800 0xd3e61fc7ff1fe007 0xba7cc3f8ffe3fc00

def z163 : W := mkw 0x92d8f57aadeabeb2 0x925b1eaf55bd57d6 0xeff9fff8ffe3fe3f 0xfdff3fff1ffc7fc7

def z164 : W := mkw 0x2df70fe57b157169 0x05bee1fcaf62ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z165 : W := mkw 0x49f70be55f957969 0x493ee17cabf2af2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z166 : W := mkw 0x4475260006d8c000 0x288ea4c000db1800 0x737fe60007fce002 0x0e6ffcc000ff9c00

def z167 : W := mkw 0x01260a8552154149 0x0024c150aa42a829 0x10060007001c01c0 0x0200c000e0038038

def z168 : W := mkw 0x48d1613204c80c80 0x491a2c2640990190 0x2419e03800e00e00 0x44833c07001c01c0

def z169 : W := mkw 0x48d9757aadeabeb0 0xc91b2eaf55bd57d6 0xeff9fff8ffe3fe3f 0xfdff3fff1ffc7fc7

def z170 : W := mkw 0x3ed9d53aa4a28a10 0x87db3aa754945142 0x2419e03800e00e00 0x44833c07001c01c0

def z171 : W := mkw 0xc67fbe400ffff020 0x38cff7c801fffe04 0xfbffffc0fffff03f 0xbf7ffff81ffffe07

def z172 : W := mkw 0x018001edf9003b79 0x8030003dbf20076f 0x8c8001fff8001ff9 0xf190003fff0003ff

def z173 : W := mkw 0x49f505e42f90b920 0xc93ea0bc85f21724 0xc06007c03f00e002 0x980c00f807e01c00

def z174 : W := mkw 0x098041f759003de9 0x4130083eeb2007bd 0x8c8001fff8001ff9 0xf190003fff0003ff

def z175 : W := mkw 0x3effffbff0480480 0x07dffff7fe090090 0xbffffffff8fc1fc7 0xf7ffffffff1f83f8

def z176 : W := mkw 0x49f561f60fd83da0 0x493eac3ec1fb07b4 0xffffffffffffffff 0xffffffffffffffff

def z177 : W := mkw 0x932e9acddb37737b 0x1265d359bb66ee6f 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z178 : W := mkw 0x3ed9d53aa0000000 0x07db3aa754000000 0x0019e03800000000 0x40033c0700000000

def z179 : W := mkw 0x00260a0000000000 0x0004c14000000000 0x02661e0000000006 0x004cc3c000000000

def z180 : W := mkw 0xfe27ea97525d4000 0x3fc4fd52ea4ba800 0x1007e007001c0000 0x0200fc00e0038000

def z181 : W := mkw 0x49f501e407901900 0x493ea03c80f20320 0x406001c007000000 0x880c003800e00000

def z182 : W := mkw 0xc659b40004ea8000 0x38cb3680009d5000 0x6379fe0007e3e006 0x0c6f3fc000fc7c00

def z183 : W := mkw 0xc10020400ffff169 0x3820040801fffe2d 0x7900000007fff1f8 0x0f20000000fffe3f

def z184 : W := mkw 0x01260ac553101100 0x0024c158aa620220 0xdbe61fc7ff1c11c7 0xbb7cc3f8ffe38238

def z185 : W := mkw 0x0000000008002020 0x0000000001000404 0x80001e00f803e03e 0x300003c01f007c07

def z186 : W := mkw 0x00d81528a0000000 0x001b02a514000000 0x82f81ff8f8000007 0xf05f03ff1f000000

def z187 : W := mkw 0xceffff3206ffcc80 0x79dfffe640dff990 0x777ffe3807ffee06 0x4eefffc700fffdc0

def z188 : W := mkw 0x0000000004a28a10 0x8000000000945142 0x2400000000e00e00 0x04800000001c01c0

def z189 : W := mkw 0x00260ac559003020 0x0004c158ab200604 0xcbe61fc7ff03f03f 0xb97cc3f8ffe07e07

def z190 : W := mkw 0x920af813406f04ca 0x12415f02680de099 0x331ff80700ff01c4 0x0663ff00e01fe038

def z191 : W := mkw 0x00fe1fedfda2ba30 0x801fc3fdbfb45746 0xeffe1fffffe3fe3f 0xfdffc3fffffc7fc7

def z192 : W := mkw 0x01fc15ecafb2bb30 0x803f82bd95f65766 0xfffe1fffffffffff 0xffffc3ffffffffff

def z193 : W := mkw 0x44fd1768afb2fa30 0xa89fa2ed15f65f46 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z194 : W := mkw 0x44f507602f90f820 0xa89ea0ec05f21f04 0xc06007c03f00e002 0x980c00f807e01c00

def z195 : W := mkw 0x3effdffff9003a30 0x87dffbffff200746 0x8efffffff8001e3f 0xf1dfffffff0003c7

def z196 : W := mkw 0x467fbe0006d80000 0x08cff7c000db0000 0x737ffe0007fc0006 0x0e6fffc000ff8000

def z197 : W := mkw 0x820ab800006f06da 0x10415700000de0db 0x3f1ff80000ff1ffc 0x07e3ff00001fe3ff

def z198 : W := mkw 0x960afe1bc06fc6da 0x32c15fc3780df8db 0x3f9ffe3fc0ffffff 0x67f3ffc7f81fffff

def z199 : W := mkw 0x41d0216007d81d80 0x483a042c00fb03b0 0x7ff801f807fc1fc1 0xcfff003f00ff83f8

def z200 : W := mkw 0x3effdfbff0220210 0x07dffbf7fe044042 0xaffffffff8e31e3f 0xf5ffffffff1c63c7

def z201 : W := mkw 0xc475260006ffc000 0x388ea4c000dff800 0x7160060007ffe002 0x0e2c00c000fffc00

def z202 : W := mkw 0x01266ad75b5d75e9 0x0024cd5aeb6baebd 0xffffffffffffffff 0xffffffffffffffff

def z203 : W := mkw 0x3eff9fadf0000000 0x07dff3f5be000000 0x80601fc0f8000006 0xb00c03f81f000000

def z204 : W := mkw 0x3ef7cfb770000000 0x07def9f6ee000000 0x8067e7c738000002 0x900cfcf8e7000000

def z205 : W := mkw 0x0075000000000000 0x000ea00000000000 0x027fe00000000000 0x004ffc0000000000

def z206 : W := mkw 0x800000000027025a 0x100000000004e04b 0x0000000000030038 0x0000000000006007

def z207 : W := mkw 0xc67f9e0006b7c000 0x38cff3c000d6f800 0x40601e000703e006 0x080c03c000e07c00

def z208 : W := mkw 0xc100204007ffdd80 0x7820040800fffbb0 0x7d00000007ffffc0 0x0fa0000000fffff8

def z209 : W := mkw 0x0000000000000000 0x0000000000000000 0x82e01fc0f8000007 0xb05c03f81f000000

def z210 : W := mkw 0x01260a8552154149 0x0024c150aa42a829 0x92e61fc7f81c01c7 0xb25cc3f8ff038038

def z211 : W := mkw 0x012400c403101100 0x0024801880620220 0x5be601c7071c11c1 0x8b7cc038e0e38238

def z212 : W := mkw 0x3efdd7beb0000000 0x07dfbaf7d6000000 0x8079e7f838000002 0xd00f3cff07000000

def z213 : W := mkw 0x400000000690c000 0x2800000000d21800 0x400000000700e000 0x0800000000e01c00

def z214 : W := mkw 0x8208b000006a0000 0x10411600000d4000 0x2019e00000e00000 0x04033c00001c0000

def z215 : W := mkw 0x00581408aca2a230 0x800b028115945446 0xe3781e00ffe3e03e 0x3c6f03c01ffc7c07

def z216 : W := mkw 0x120a9809c0000000 0x0241530138000000 0x00001800c0000004 0x2000030018000000

def z217 : W := mkw 0x00260a0142154048 0x0004c1402842a809 0x5be61e07c71ff1ff 0x2b7cc3c0f8e3fe3f

def z218 : W := mkw 0x0058140004a28000 0x000b028000945000 0x2018000000e00000 0x04030000001c0000

def z219 : W := mkw 0x0002084149053068 0x000041082920a60d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z220 : W := mkw 0x0000401200000000 0x0000080240000000 0x029fe03f00000001 0x4053fc07e0000000

def z221 : W := mkw 0xc659b40004ea8000 0x38cb3680009d5000 0x2019e00000e00000 0x04033c00001c0000

def z222 : W := mkw 0x80006012006f06da 0x10000c02400de0db 0x3f9fe03f00ff1ff9 0x47f3fc07e01fe3ff

def z223 : W := mkw 0xdfffffffc7ffdfda 0x7bfffffff8fffbfb 0x7fffffffc7ffffff 0xeffffffff8ffffff

def z224 : W := mkw 0x3ed9d5bff0000000 0x07db3ab7fe000000 0x8099e1fff8000001 0xf0133c3fff000000

def z225 : W := mkw 0x467f9e000690c000 0x28cff3c000d21800 0x427ffe000700e006 0x084fffc000e01c00

def z226 : W := mkw 0xc1262ac55ffff169 0x3824c558abfffe2d 0xfbe61fc7fffff1ff 0xbf7cc3f8fffffe3f

def z227 : W := mkw 0x49f76bf757dd5dc9 0x493eed7eeafbabb9 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z228 : W := mkw 0x1080417be9003efa 0x8210082f7d2007df 0x8c8001fff8001ff9 0xf190003fff0003ff

def z229 : W := mkw 0x810020400b7f77fb 0x10200408016feeff 0x7d00000007fffff8 0x0fa0000000ffffff

def z230 : W := mkw 0x9b8af9ffc16f1fda 0x53715f3ff82de3fb 0x3f9ff9ffc0ff1ffd 0xe7f3ff3ff81fe3ff

def z231 : W := mkw 0x00800128a0000a10 0x8010002514000142 0x0400003800000e00 0x40800007000001c0

def z232 : W := mkw 0x3fffdffffb157169 0x07fffbffff62ae2d 0xdbffffffff1ff1ff 0xfb7fffffffe3fe3f

def z233 : W := mkw 0x0050000004800000 0x000a000000900000 0x6378000007e00000 0x0c6f000000fc0000

def z234 : W := mkw 0x00d0617205c81c80 0x001a0c2e40b90390 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z235 : W := mkw 0x08f74bb750000000 0x011ee976ea000000 0x82fffffff8000007 0xf05fffffff000000

def z236 : W := mkw 0x09a441f603101d80 0x4134883ec06203b0 0x5fe601ff071c1fc1 0xcbfcc03fe0e383f8

def z237 : W := mkw 0x360a9e09f0000000 0x06c153c13e000000 0x80001e00f8000006 0x300003c01f000000

def z238 : W := mkw 0x010208c559053169 0x00204118ab20a62d 0x9b8619c7f81f11fd 0xb370c338ff03e23f

def z239 : W := mkw 0x0000601200480480 0x00000c0240090090 0x2419e03800e00e00 0x44833c07001c01c0

def z240 : W := mkw 0xc627aa00025d4000 0x38c4f540004ba800 0x5367fe00071fe006 0x0a6cffc000e3fc00

def z241 : W := mkw 0x81262ac55b7f77fb 0x1024c558ab6feeff 0xffe61fc7ffffffff 0xbffcc3f8ffffffff

def z242 : W := mkw 0xced9f53204ea8c80 0x79db3ea6409d5190 0x2419e03800e00e00 0x44833c07001c01c0

def z243 : W := mkw 0x49f561b606d80d80 0x493eac36c0db01b0 0x341fe03f00fc0fc0 0x4683fc07e01f81f8

def z244 : W := mkw 0x920af81bc06a0692 0x12415f03780d40d2 0x269ff83fc0e00e05 0x64d3ff07f81c01c0

def z245 : W := mkw 0x872e9ec55b37f169 0x30e5d3d8ab66fe2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z246 : W := mkw 0x1202c81340000000 0x0240590268000000 0x0007e00700000000 0x0000fc00e0000000

def z247 : W := mkw 0x860a9e015827e069 0x30c153c02b04fc0d 0x80001e00f803e03e 0x300003c01f007c07

def z248 : W := mkw 0xc6ffbf28a6ffca10 0xb8dff7e514dff942 0x777ffe3807ffee06 0x4eefffc700fffdc0

def z249 : W := mkw 0xc67fbe0006ffc6da 0x38cff7c000dff8db 0x7f7ffe0007fffffe 0x0fefffc000ffffff

def z250 : W := mkw 0x00d005602d80b820 0x801a00ac05b01704 0xc06007c03f00e002 0x980c00f807e01c00

def z251 : W := mkw 0x00d81528a0000000 0x001b02a514000000 0x0018003800000000 0x4003000700000000

def z252 : W := mkw 0x06278a0000000000 0x00c4f14000000000 0x0007e00000000000 0x0000fc0000000000

def z253 : W := mkw 0xfeffffbff4ea8000 0x3fdffff7fe9d5000 0xa2fffffff8e00007 0xf45fffffff1c0000

def z254 : W := mkw 0x00d8116885a21a10 0x001b022d10b44342 0x6ff819f8c7e31e3d 0xedff033f18fc63c7

def z255 : W := mkw 0x098001e401001900 0x4130003c80200320 0x000001c000000000 0x8000003800000000

def z256 : W := mkw 0x012460d603581580 0x00248c1ac06b02b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z257 : W := mkw 0x010000c55b157169 0x00200018ab62ae2d 0xd98001c7ff1ff1f9 0xbb300038ffe3fe3f

def z258 : W := mkw 0x48d1617205c81c80 0x491a2c2e40b90390 0x6ff9e1f807e01e01 0xcdff3c3f00fc03c0

def z259 : W := mkw 0x49f563f61fd87da1 0x493eac7ec3fb0fb4 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z260 : W := mkw 0x00000000000006da 0x00000000000000db 0x0c00000000001ff8 0x01800000000003ff

def z261 : W := mkw 0x00d81568a9003a30 0x801b02ad15200746 0x8ef81ff8f8001e3f 0xf1df03ff1f0003c7

def z262 : W := mkw 0x012608c543151148 0x0024c118a862a229 0x5be619c7c71f11fd 0xab7cc338f8e3e23f

def z263 : W := mkw 0x4975609606d80580 0x492eac12c0db00b0 0x737fe00707fc01c0 0x0e6ffc00e0ff8038

def z264 : W := mkw 0x067f9e8550000000 0x00cff3d0aa000000 0x82ffffc7f8000007 0xb05ffff8ff000000

def z265 : W := mkw 0x388041bff00006da 0x07100837fe0000db 0x8c8001fff8001ff9 0xf190003fff0003ff

def z266 : W := mkw 0x0000000000000000 0x0000000000000000 0x1b860007001c11c1 0x0370c000e0038238

def z267 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0x001fe03f00000000 0x4003fc07e0000000

def z268 : W := mkw 0x920a9c09e827a27a 0x924153813d04f44f 0x80001e00f803e03e 0x300003c01f007c07

def z269 : W := mkw 0x010208414b157169 0x002041082962ae2d 0x5b861807c71ff1fd 0x2b70c300f8e3fe3f

def z270 : W := mkw 0x920af81a806f0692 0x12415f03500de0d2 0x371ff83800ff0e04 0x46e3ff07001fe1c0

def z271 : W := mkw 0x00081448ada2ba30 0x8001028915b45746 0xed001e00ffe3fe3e 0x3da003c01ffc7fc7

def z272 : W := mkw 0x00d81528a0220210 0x001b02a514044042 0xaff81ff8f8e31e3f 0xf5ff03ff1f1c63c7

def z273 : W := mkw 0x3fffdffffb107121 0x07fffbffff620e24 0xc2ffffffff00e007 0xf85fffffffe01c00

def z274 : W := mkw 0x01d815edfda2bb79 0x803b02bdbfb4576f 0xeff81fffffe3ffff 0xfdff03fffffc7fff

def z275 : W := mkw 0xbed9f53aa06a0692 0x17db3ea7540d40d2 0x2419e03800e00e00 0x44833c07001c01c0

def z276 : W := mkw 0x12dadd3be0000000 0x025b5ba77c000000 0x82fffffff8000007 0xf05fffffff000000

def z277 : W := mkw 0x920af81bc06f06da 0x12415f03780de0db 0x2419f838c0e30e3c 0x64833f07181c61c7

def z278 : W := mkw 0x9afff9bfc06f06da 0x135fff37f80de0db 0x3ffff9ffc0ff1ffd 0xe7ffff3ff81fe3ff

def z279 : W := mkw 0xeeffbfa436ffc000 0x3ddff7f486dff800 0xf37fffc03fffe006 0x9e6ffff807fffc00

def z280 : W := mkw 0x0000000002154000 0x000000000042a800 0x51000000071fe000 0x0a20000000e3fc00

def z281 : W := mkw 0xfeffffbff6ffc6da 0x3fdffff7fedff8db 0xffffffffffffffff 0xffffffffffffffff

def z282 : W := mkw 0x92dafd3be06f06da 0x125b5fa77c0de0db 0xbffffffff8ff1fff 0xf7ffffffff1fe3ff

def z283 : W := mkw 0x01020a415b157169 0x002041482b62ae2d 0xd9001e00ff1ff1fe 0x3b2003c01fe3fe3f

def z284 : W := mkw 0x0000004005801800 0x0000000800b00300 0x6d00000007e01e00 0x0da0000000fc03c0

def z285 : W := mkw 0x48f561b606d80000 0x091eac36c0db0000 0x73ffe1ff07fc0001 0xce7ffc3fe0ff8000

def z286 : W := mkw 0x92da9d69eda7ba7a 0x925b53ad3db4f74f 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z287 : W := mkw 0x3e8adfbff0000000 0x07d15bf7fe000000 0x80801ffff8000007 0xf01003ffff000000

def z288 : W := mkw 0xc6ffbf602ffff820 0xb8dff7ec05ffff04 0xf37fffc03fffe006 0x9e6ffff807fffc00

def z289 : W := mkw 0xc6d9b528a4ea8a10 0xb8db36a5149d5142 0x2419e03800e00e00 0x44833c07001c01c0

def z290 : W := mkw 0x00d81568ad80b820 0x801b02ad15b01704 0xc2f81ff8ff00e007 0xf85f03ff1fe01c00

def z291 : W := mkw 0x0002080140050048 0x000041002800a009 0x10060007001c01c0 0x0200c000e0038038

def z292 : W := mkw 0xb60a9e09f027025a 0x16c153c13e04e04b 0x80001e00f803003e 0x300003c01f006007

def z293 : W := mkw 0xd67fbe09c6ffc25a 0x3acff7c138dff84b 0x737ffe00c7ffe03e 0x2e6fffc018fffc07

def z294 : W := mkw 0x00d0016005801800 0x001a002c00b00300 0x406001c007000000 0x880c003800e00000

def z295 : W := mkw 0x0002080140000000 0x0000410028000000 0x02861807c0000005 0x2050c300f8000000

def z296 : W := mkw 0x00da1d69eda7ba78 0x801b43ad3db4f74f 0xfffe1fffffffffff 0xffffc3ffffffffff

def z297 : W := mkw 0x01fe1fedfb157169 0x003fc3fdbf62ae2d 0xdbfe1fffff1ff1ff 0xfb7fc3ffffe3fe3f

def z298 : W := mkw 0xc6ffbf28a6ffc000 0x38dff7e514dff800 0xf3fffff8ffffe007 0xfe7fffff1ffffc00

def z299 : W := mkw 0xbffffffffb7f77fb 0x17ffffffff6feeff 0xffffffffffffffff 0xffffffffffffffff

def z300 : W := mkw 0xfffffffffffff169 0x3ffffffffffffe2d 0xfbfffffffffff1ff 0xff7ffffffffffe3f

def z301 : W := mkw 0x00081448a922b230 0x8001028915245646 0xcbe01fc0ff03f03f 0xb97c03f81fe07e07

def z302 : W := mkw 0x4451040004808000 0x288a208000901000 0x0000000000000000 0x0000000000000000

def z303 : W := mkw 0x960a9e09c027c25a 0x32c153c13804f84b 0x00001e00c003e03e 0x200003c018007c07

def z304 : W := mkw 0x3e01c01200000000 0x07c0380240000000 0x0001e00000000000 0x00003c0000000000

def z305 : W := mkw 0x120ad81bc0220210 0x02415b0378044042 0x2f9ff83fc0e31e3d 0x65f3ff07f81c63c7

def z306 : W := mkw 0x00020a4159057069 0x000041482b20ae0d 0xcbe01fc0ff03f03f 0xb97c03f81fe07e07

def z307 : W := mkw 0xc0262a0006ffc000 0x3804c54000dff800 0x73661e0007ffe006 0x0e6cc3c000fffc00

def z308 : W := mkw 0xc60abe0006ffc000 0x38c157c000dff800 0x71001e0007ffe006 0x0e2003c000fffc00

def z309 : W := mkw 0x4025200002580000 0x0804a400004b0000 0x1007e000001c0000 0x0200fc0000038000

def z310 : W := mkw 0xc77fbec407ffd100 0x38eff7d880fffa20 0x7bffffc707fff1c7 0x8f7ffff8e0fffe38

def z311 : W := mkw 0xc67fbe0146ffc048 0x38cff7c028dff809 0x7bfffe07c7fff1ff 0x2f7fffc0f8fffe3f

def z312 : W := mkw 0x00d81528a4a28a10 0x801b02a514945142 0x2f981838c0e31e3d 0x65f30307181c63c7

def z313 : W := mkw 0x410020400ffabfb0 0xc820040801ff57f6 0x7d00000007fffff8 0x0fa0000000ffffff

def z314 : W := mkw 0x412420c407d81d80 0x4824841880fb03b0 0x7fe601c707fc1fc1 0x8ffcc038e0ff83f8

def z315 : W := mkw 0x3effdfbff0050048 0x07dffbf7fe00a009 0x9bfffffff81f11ff 0xf37fffffff03e23f

def z316 : W := mkw 0x3ed9d57aada2ba30 0x87db3aaf55b45746 0xeff9fff8ffe3fe3f 0xfdff3fff1ffc7fc7

def z317 : W := mkw 0x00d001600d803820 0x001a002c01b00704 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z318 : W := mkw 0x862e9e000237c000 0x30c5d3c00046f800 0x53661e00071fe006 0x0a6cc3c000e3fc00

def z319 : W := mkw 0xc727aa85525d4149 0x38e4f550aa4ba829 0x1007e007001c01c0 0x0200fc00e0038038

def z320 : W := mkw 0x00d0016005801800 0x001a002c00b00300 0x6ff801f807e01e01 0xcdff003f00fc03c0

def z321 : W := mkw 0x3effdffffd80b820 0x87dffbffffb01704 0xc2ffffffff00e007 0xf85fffffffe01c00

def z322 : W := mkw 0x2cf70fa570000000 0x059ee1f4ae000000 0x82e61fc7f8000007 0xb05cc3f8ff000000

def z323 : W := mkw 0x4075601206d80480 0x080eac0240db0090 0x7fffe03f07fc1fc1 0x4ffffc07e0ff83f8

def z324 : W := mkw 0x59f561ffc7d81fda 0x4b3eac3ff8fb03fb 0x7fffe1ffc7fc1ff9 0xeffffc3ff8ff83ff

def z325 : W := mkw 0xc627aa0006ffc000 0x38c4f54000dff800 0x7107e00007ffe000 0x0e20fc0000fffc00

def z326 : W := mkw 0x0900409600000580 0x41200812c00000b0 0x00000007000001c0 0x00000000e0000038

def z327 : W := mkw 0x3effdfbff4a28000 0x07dffbf7fe945000 0xe3ffffffffe3e007 0xfc7ffffffffc7c00

def z328 : W := mkw 0x6df567f637d81d80 0x4dbeacfec6fb03b0 0xffffe7ff3ffc1fc3 0xdffffcffe7ff83f8

def z329 : W := mkw 0xcf27ea96025d4580 0x79e4fd52c04ba8b0 0x1007e007001c01c0 0x0200fc00e0038038

def z330 : W := mkw 0x0008100880000000 0x0001020110000000 0x02981838c0000005 0x6053030718000000

def z331 : W := mkw 0xc0002000025d4000 0x38000400004ba800 0x10000000001c0000 0x0200000000038000

def z332 : W := mkw 0x800000000027c000 0x300000000004f800 0x000000000003e000 0x0000000000007c00

def z333 : W := mkw 0xc9f561f607ff1fda 0x593eac3ec0ffe3fb 0x7fffe1ff07ff1ff9 0xcffffc3fe0ffe3ff

def z334 : W := mkw 0xba8af9bff06f06da 0x17515f37fe0de0db 0xbf9ff9fff8ff1ffd 0xf7f3ff3fff1fe3ff

def z335 : W := mkw 0xbeffdfbff027025a 0x17dffbf7fe04e04b 0x82fffffff803003f 0xf05fffffff006007

def z336 : W := mkw 0x0058140000000000 0x000b028000000000 0x02781e0000000006 0x004f03c000000000

def z337 : W := mkw 0x00fe1f68afb7fa30 0x801fc3ed15f6ff46 0xfffe1ff8fffffe3f 0xffffc3ff1fffffc7

def z338 : W := mkw 0x020a980000000000 0x0041530000000000 0x021ff80000000004 0x0043ff0000000000

def z339 : W := mkw 0x820a980000270000 0x104153000004e000 0x0000180000030004 0x0000030000006000

def z340 : W := mkw 0x01f407e43f90f921 0x803e80fc87f21f24 0xc06007c03f00e002 0x980c00f807e01c00

def z341 : W := mkw 0xdb2ff89fc27f07da 0x5b65ff13f84fe0fb 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z342 : W := mkw 0xbeffdfbff027c000 0x37dffbf7fe04f800 0x82fffffff803e007 0xf05fffffff007c00

def z343 : W := mkw 0xc67fbe0004ea8000 0x38cff7c0009d5000 0x227ffe0000e00006 0x044fffc0001c0000

def z344 : W := mkw 0x00d00168ad803a30 0x801a002d15b00746 0xeff801f8ffe01e39 0xfdff003f1ffc03c7

def z345 : W := mkw 0x9202e813404d04ca 0x12405d026809a099 0x1007e007001c01c0 0x0200fc00e0038038

def z346 : W := mkw 0x067f9e0002154000 0x00cff3c00042a800 0x537ffe00071fe006 0x0a6fffc000e3fc00

def z347 : W := mkw 0x9208f01bc06a06da 0x12411e03780d40db 0x2c99e03fc0e01ff9 0x65933c07f81c03ff

def z348 : W := mkw 0x3ed9d53aa0000000 0x07db3aa754000000 0x82f9fff8f8000007 0xf05f3fff1f000000

def z349 : W := mkw 0x48d9753aa4ea8e90 0xc91b2ea7549d51d2 0x2419e03800e00e00 0x44833c07001c01c0

def z350 : W := mkw 0xb60afe1bf06f06da 0x16c15fc37e0de0db 0xbf9ffe3ff8ff1fff 0x77f3ffc7ff1fe3ff

def z351 : W := mkw 0x820af812006f0480 0x10415f02400de090 0x3f9ff83f00ff1fc5 0x47f3ff07e01fe3f8

def z352 : W := mkw 0x08f541f605801800 0x011ea83ec0b00300 0x6fffe1ff07e01e01 0xcdfffc3fe0fc03c0

def z353 : W := mkw 0xd6ffff7beffffefa 0xbadfffef7dffffdf 0xffffffffffffffff 0xffffffffffffffff

def z354 : W := mkw 0x36da9f69fda2ba30 0x86db53ed3fb45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z355 : W := mkw 0xdbfff9ffc7ff1fda 0x5b7fff3ff8ffe3fb 0x7ffff9ffc7ff1ffd 0xefffff3ff8ffe3ff

def z356 : W := mkw 0x860abe00006fc000 0x30c157c0000df800 0x331ffe0000ffe006 0x0663ffc0001ffc00

def z357 : W := mkw 0x01260ac55fb7fb79 0x8024c158abf6ff6f 0xffe61fc7ffffffff 0xbffcc3f8ffffffff

def z358 : W := mkw 0x80083008806f06da 0x10010601100de0db 0x3f981838c0ff1ffd 0x67f30307181fe3ff

def z359 : W := mkw 0xc6ffbf6007ffd800 0x38dff7ec00fffb00 0x7ffffff807fffe07 0xcfffffff00ffffc0

def z360 : W := mkw 0x367f9e09f0000000 0x06cff3c13e000000 0x827ffe00f8000006 0x304fffc01f000000

def z361 : W := mkw 0x00d0052024808800 0x801a00a404901100 0x0000000000000000 0x0000000000000000

def z362 : W := mkw 0x00081408a0000000 0x0001028114000000 0x80001e00f8000006 0x300003c01f000000

def z363 : W := mkw 0x360a9e09f8056069 0x06c153c13f00ac0d 0x80001e00f803e03e 0x300003c01f007c07

def z364 : W := mkw 0xc9f561f607ffdd80 0x793eac3ec0fffbb0 0x7fffe1ff07ffffc1 0xcffffc3fe0fffff8

def z365 : W := mkw 0x447d160006b2c000 0x288fa2c000d65800 0x63781e0007e3e006 0x0c6f03c000fc7c00

def z366 : W := mkw 0x012402c41b107121 0x0024805883620e24 0xdbe607c73f1cf1c3 0x9b7cc0f8e7e39e38

def z367 : W := mkw 0x7effdfbff690c000 0x2fdffbf7fed21800 0xc2ffffffff00e007 0xf85fffffffe01c00

def z368 : W := mkw 0x0024028410000000 0x0004805082000000 0x806007c038000002 0x900c00f807000000

def z369 : W := mkw 0x80002000006f0000 0x10000400000de000 0x3100000000ff0000 0x06200000001fe000

def z370 : W := mkw 0x79f561fff7d81d80 0x4f3eac3ffefb03b0 0xffffe1fffffc1fc1 0xfffffc3fffff83f8

def z371 : W := mkw 0x7fffdffff7901900 0x4ffffbfffef20320 0xc2ffffffff000007 0xf85fffffffe00000

def z372 : W := mkw 0x000a1e09f827e279 0x800143c13f04fc4f 0x80001e00f803e03e 0x300003c01f007c07

def z373 : W := mkw 0x49fd71fe87fa1f90 0x493fae3fd0ff43f2 0x7ffff9ffc7ff1ffd 0xefffff3ff8ffe3ff

def z374 : W := mkw 0x9208f01a806a0692 0x12411e03500d40d2 0x2f99f838c0e31e3d 0x65f33f07181c63c7

def z375 : W := mkw 0x9208f01a806f06da 0x12411e03500de0db 0x3d19e03800ff1ff8 0x47a33c07001fe3ff

def z376 : W := mkw 0x492560d603581580 0x4924ac1ac06b02b0 0x5be7e1c7071c11c1 0x8b7cfc38e0e38238

def z377 : W := mkw 0x49276ad75b5d75e9 0x4924ed5aeb6baebd 0xdbe7ffc7ff1ff1ff 0xbb7cfff8ffe3fe3f

def z378 : W := mkw 0x012400c403101100 0x0024801880620220 0x406001c007000000 0x880c003800e00000

def z379 : W := mkw 0x0000401200000480 0x0000080240000090 0x0c80003f00001fc1 0x41900007e00003f8

def z380 : W := mkw 0xfefffffffffffa30 0xbfdfffffffffff46 0xfffffffffffffe3f 0xffffffffffffffc7

def z381 : W := mkw 0x00d81528aca2aa30 0x801b02a515945546 0xa4181e38f8e3ee3e 0x748303c71f1c7dc7

def z382 : W := mkw 0x3effdfbff8056069 0x07dffbf7ff00ac0d 0x82fffffff803e03f 0xf05fffffff007c07

def z383 : W := mkw 0xc67db60006fac000 0x38cfb6c000df5800 0x6079e60007e0e002 0x0c0f3cc000fc1c00

def z384 : W := mkw 0x44770e000695c000 0x288ee1c000d2b800 0x53661e00071fe006 0x0a6cc3c000e3fc00

def z385 : W := mkw 0x012400c40b103120 0x0024801881620624 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z386 : W := mkw 0x36da9f29f0000000 0x06db53e53e000000 0x82f81ff8f8000007 0xf05f03ff1f000000

def z387 : W := mkw 0x01260ac55b157169 0x0024c158ab62ae2d 0x988601c7f81c11f9 0xb310c038ff03823f

def z388 : W := mkw 0xd62ffa1bc27f46da 0x3ac5ff43784fe8db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z389 : W := mkw 0x120ad81bc0050048 0x02415b037800a009 0x1b9ff83fc01f11fd 0x6373ff07f803e23f

def z390 : W := mkw 0x010000400b107121 0x0020000801620e24 0x400000000700e000 0x0800000000e01c00

def z391 : W := mkw 0xfffffffff7ff1fda 0x5ffffffffeffe3fb 0xffffffffffff1fff 0xffffffffffffe3ff

def z392 : W := mkw 0x3fffdfffffb7fb79 0x87fffbfffff6ff6f 0xffffffffffffffff 0xffffffffffffffff

def z393 : W := mkw 0x3f27cad75b157169 0x07e4f95aeb62ae2d 0xdbe7ffc7ff1ff1ff 0xbb7cfff8ffe3fe3f

def z394 : W := mkw 0x3e2fda9fd0000000 0x07c5fb53fa000000 0x029ff83fc0000005 0x6053ff07f8000000

def z395 : W := mkw 0x920a9809c027025a 0x124153013804e04b 0x1b861807c01f11fd 0x2370c300f803e23f

def z396 : W := mkw 0x360a9e09f822a230 0x86c153c13f045446 0x80001e00f803e03e 0x300003c01f007c07

def z397 : W := mkw 0x0825409600000000 0x0104a812c0000000 0x0007e00700000000 0x0000fc00e0000000

def z398 : W := mkw 0xc677aa0006dd4000 0x38cef54000dba800 0x737fe00007fc0000 0x0e6ffc0000ff8000

def z399 : W := mkw 0xbeffffbff04d04ca 0x17dffff7fe09a099 0x92fffffff81c01c7 0xf25fffffff038038

def z400 : W := mkw 0xdbfffbffdfff7ffb 0x5b7fff7ffbffefff 0xffffffffffffffff 0xffffffffffffffff

def z401 : W := mkw 0x0008104889223230 0x0001020911244646 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z402 : W := mkw 0x10000009c000025a 0x020000013800004b 0x00000000c0000038 0x2000000018000007

def z403 : W := mkw 0x3effdfbff822a230 0x87dffbf7ff045446 0x82fffffff803e03f 0xf05fffffff007c07

def z404 : W := mkw 0xc6d9b568adeaba30 0xb8db36ad15bd5746 0xeff9fff8ffe3fe3f 0xfdff3fff1ffc7fc7

def z405 : W := mkw 0xcffdf5f607fa9d80 0x79ffbebec0ff53b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z406 : W := mkw 0xc20ab80006ffc000 0x3841570000dff800 0x731ff80007ffe004 0x0e63ff0000fffc00

def z407 : W := mkw 0x08fd55feada2ba30 0x811faabfd5b45746 0xefffffffffe3fe3f 0xfdfffffffffc7fc7

def z408 : W := mkw 0x80d83568adefbefa 0x901b06ad15bdf7df 0xfff81ff8ffffffff 0xffff03ff1fffffff

def z409 : W := mkw 0x93fefffffffffffb 0x927fdfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z410 : W := mkw 0xd65bfc1bc4ef86da 0x3acb7f83789df0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z411 : W := mkw 0x00020a0158056069 0x000041402b00ac0d 0x9b861e07f81ff1ff 0x3370c3c0ff03fe3f

def z412 : W := mkw 0xc075200006ffc000 0x380ea40000dff800 0x737fe00007ffe000 0x0e6ffc0000fffc00

def z413 : W := mkw 0x000000000822a230 0x8000000001045446 0x000000000003e038 0x0000000000007c07

def z414 : W := mkw 0x9326ea97525d45cb 0x1264dd52ea4ba8b9 0x1007e007001c01c0 0x0200fc00e0038038

def z415 : W := mkw 0x01260ac55b157169 0x0024c158ab62ae2d 0xd06607c73f1ce1c2 0x9a0cc0f8e7e39c38

def z416 : W := mkw 0x01a60bedfb157b79 0x8034c17dbf62af6f 0xdfe61fffff1fffff 0xfbfcc3ffffe3ffff

def z417 : W := mkw 0x00026813404d04c8 0x00004d026809a099 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z418 : W := mkw 0x01fc17ecbfb2fb31 0x803f82fd97f65f66 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z419 : W := mkw 0x1000401a80000692 0x02000803500000d2 0x0400003800000e00 0x40800007000001c0

def z420 : W := mkw 0x920afc1be86fa6fa 0x92415f837d0df4df 0xbf9ffe3ff8ffffff 0x77f3ffc7ff1fffff

def z421 : W := mkw 0x49fd75f607fa9d80 0x493faebec0ff53b0 0x7fffffff07ffffc7 0xcfffffffe0fffff8

def z422 : W := mkw 0x00d81528a4a28a10 0x801b02a514945142 0x67781e3807e3ee06 0x4cef03c700fc7dc0

def z423 : W := mkw 0xd67ffe1a86ffc692 0x3acfffc350dff8d2 0x777ffe3807ffee06 0x4eefffc700fffdc0

def z424 : W := mkw 0xfffffffff7ffdd80 0x7ffffffffefffbb0 0xffffffffffffffc7 0xfffffffffffffff8

def z425 : W := mkw 0x3effdffff9003020 0x07dffbffff200604 0xcbffffffff03f03f 0xf97fffffffe07e07

def z426 : W := mkw 0xc727aac55b5d7169 0x38e4f558ab6bae2d 0xdbe7ffc7ff1ff1ff 0xbb7cfff8ffe3fe3f

def z427 : W := mkw 0x2df507e43b107121 0x05bea0fc87620e24 0xc06007c03f00e002 0x980c00f807e01c00

def z428 : W := mkw 0x7effffbff6d80000 0x0fdffff7fedb0000 0xf3fffffffffc0007 0xfe7fffffffff8000

def z429 : W := mkw 0xbefffffffdefbefa 0x97dfffffffbdf7df 0xffffffffffffffff 0xffffffffffffffff

def z430 : W := mkw 0x920af81bc06f06da 0x12415f03780de0db 0x341fe03f00fc0fc0 0x4683fc07e01f81f8

def z431 : W := mkw 0x007e1e0006b7c000 0x000fc3c000d6f800 0x737e1e0007ffe006 0x0e6fc3c000fffc00

def z432 : W := mkw 0x2cf507e43d80b820 0x859ea0fc87b01704 0xc06007c03f00e002 0x980c00f807e01c00

def z433 : W := mkw 0x0080016029003820 0x8010002c05200704 0x800001c038000000 0x9000003807000000

def z434 : W := mkw 0x48d1012004800800 0x491a202400900100 0x0000000000000000 0x0000000000000000

def z435 : W := mkw 0x00260a0002154000 0x0004c1400042a800 0x10060000001c0000 0x0200c00000038000

def z436 : W := mkw 0x928af97be96f3efa 0x92515f2f7d2de7df 0xbf9ff9fff8ff1ffd 0xf7f3ff3fff1fe3ff

def z437 : W := mkw 0xc67db40006fa8000 0x38cfb68000df5000 0x737fe00007fc0000 0x0e6ffc0000ff8000

def z438 : W := mkw 0x3cf547bff0000000 0x079ea8f7fe000000 0x80e007fff8000003 0xf01c00ffff000000

def z439 : W := mkw 0x11264adfdb1577fb 0x0224c95bfb62aeff 0xdfe61fffff1fffff 0xfbfcc3ffffe3ffff

def z440 : W := mkw 0x000a1809c0270258 0x000143013804e04b 0x3f9e183fc0ff1ffd 0x67f3c307f81fe3ff

def z441 : W := mkw 0x00020a0000054000 0x000041400000a800 0x00001e000003e006 0x000003c000007c00

def z442 : W := mkw 0x00d00568ad80ba30 0x801a00ad15b01746 0xcce007f8ff00fe3b 0xf99c00ff1fe01fc7

def z443 : W := mkw 0x09f541f603101100 0x013ea83ec0620220 0x5bffe1ff071c11c1 0xcb7ffc3fe0e38238

def z444 : W := mkw 0x40772a0006dd4000 0x080ee54000dba800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z445 : W := mkw 0x01260ac55b107121 0x0024c158ab620e24 0xc2e61fc7ff00e007 0xb85cc3f8ffe01c00

def z446 : W := mkw 0xb60a9e09f027c000 0x36c153c13e04f800 0x80001e00f803e006 0x300003c01f007c00

def z447 : W := mkw 0xc77fbe400ffff169 0x38eff7c801fffe2d 0x7b7ffe0007fff1fe 0x0f6fffc000fffe3f

def z448 : W := mkw 0xdadbf93bc4ef0eda 0x5b5b7f27789de1db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z449 : W := mkw 0x36089408a0000000 0x06c1128114000000 0x0000000000000000 0x0000000000000000

def z450 : W := mkw 0x457506c41f90f121 0x28aea0d883f21e24 0xc06007c03f00e002 0x980c00f807e01c00

def z451 : W := mkw 0x01260a8552154149 0x0024c150aa42a829 0x1b861807c01f11fd 0x2370c300f803e23f

def z452 : W := mkw 0x49a561f603581d80 0x4934ac3ec06b03b0 0x1c87e1ff001c1fc1 0xc390fc3fe00383f8

def z453 : W := mkw 0x49d1617207d81d80 0x493a2c2e40fb03b0 0x7d19e03807fc1fc0 0x4fa33c0700ff83f8

def z454 : W := mkw 0x360ade1bf0000000 0x06c15bc37e000000 0x829ffe3ff8000007 0x7053ffc7ff000000

def z455 : W := mkw 0x010000400fb7fb79 0x8020000801f6ff6f 0x7d00000007fffff8 0x0fa0000000ffffff

def z456 : W := mkw 0xf67fbe09f6ffc000 0x3ecff7c13edff800 0xf37ffe00ffffe006 0x3e6fffc01ffffc00

def z457 : W := mkw 0x5bfff9ffc7d81d80 0x4b7fff3ff8fb03b0 0x7ffff9ffc7fc1fc5 0xefffff3ff8ff83f8

def z458 : W := mkw 0x0008100000220000 0x0001020000044000 0x2318180000e30004 0x04630300001c6000

def z459 : W := mkw 0x920af81bc04d04ca 0x12415f037809a099 0x129ff83fc01c01c5 0x6253ff07f8038038

def z460 : W := mkw 0xcbfff9f607ff1d80 0x597fff3ec0ffe3b0 0x7ffff9ff07ff1fc5 0xcfffff3fe0ffe3f8

def z461 : W := mkw 0x49fd75fea7fa9f90 0xc93faebfd4ff53f2 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z462 : W := mkw 0x00260a8550000000 0x0004c150aa000000 0x0006000700000000 0x0000c000e0000000

def z463 : W := mkw 0x49f565f62fd8bda0 0xc93eacbec5fb17b4 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z464 : W := mkw 0xd659f41a84ea8692 0x3acb3e83509d50d2 0x2419e03800e00e00 0x44833c07001c01c0

def z465 : W := mkw 0x0058140884a28210 0x000b028110945042 0x6ff81e38c7e3fe3f 0x6dff03c718fc7fc7

def z466 : W := mkw 0x7f27ea9752580580 0x4fe4fd52ea4b00b0 0x1007e007001c01c0 0x0200fc00e0038038

def z467 : W := mkw 0x0000000880000210 0x0000000110000042 0x0c800038c0001e39 0x61900007180003c7

def z468 : W := mkw 0x49f561feafd83fb0 0xc93eac3fd5fb07f6 0xffffe1fffffc1ff9 0xfffffc3fffff83ff

def z469 : W := mkw 0x30000009f0000000 0x060000013e000000 0x80000000f8000000 0x300000001f000000

def z470 : W := mkw 0x920288014005004a 0x124051002800a009 0x0000000000000000 0x0000000000000000

def z471 : W := mkw 0x132edadfdb157169 0x0265db5bfb62ae2d 0xdbffffffff1ff1ff 0xfb7fffffffe3fe3f

def z472 : W := mkw 0x3a8ad9bff0000000 0x07515b37fe000000 0x829ff9fff8000005 0xf053ff3fff000000

def z473 : W := mkw 0x01260a8552154149 0x0024c150aa42a829 0x53661e07071fe1c6 0x0a6cc3c0e0e3fc38

def z474 : W := mkw 0x48d1613204c80c80 0x491a2c2640990190 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z475 : W := mkw 0x372e9ecdfb157169 0x06e5d3d9bf62ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z476 : W := mkw 0x01260ac41b157121 0x0024c1588362ae24 0xd3661fc03f1fe006 0x9a6cc3f807e3fc00

def z477 : W := mkw 0xc67fbe8556ffc000 0x38cff7d0aadff800 0xf3ffffc7ffffe007 0xbe7ffff8fffffc00

def z478 : W := mkw 0x00da1f69fda7fa79 0x801b43ed3fb4ff4f 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z479 : W := mkw 0xceffffb606ffc000 0x39dffff6c0dff800 0x73ffffff07ffe007 0xce7fffffe0fffc00

def z480 : W := mkw 0x0000008550000000 0x00000010aa000000 0x808001c7f8000001 0xb0100038ff000000

def z481 : W := mkw 0x0475060000000000 0x008ea0c000000000 0x0060060000000002 0x000c00c000000000

def z482 : W := mkw 0x967ffe1bc06f06da 0x12cfffc3780de0db 0x3ffffe3fc0ff1fff 0x67ffffc7f81fe3ff

def z483 : W := mkw 0x0effdfb600000000 0x01dffbf6c0000000 0x02ffffff00000007 0xc05fffffe0000000

def z484 : W := mkw 0x9202e813404d04ca 0x12405d026809a099 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z485 : W := mkw 0xc677ae0006ddc000 0x38cef5c000dbb800 0x5067e600071ce002 0x0a0cfcc000e39c00

def z486 : W := mkw 0x925afc1bc4ef86da 0x124b5f83789df0db 0x7ffffe3fc7ffffff 0x6fffffc7f8ffffff

def z487 : W := mkw 0xd30af85bc7ff1fda 0x5a615f0b78ffe3fb 0x7f9ff83fc7ff1ffd 0x6ff3ff07f8ffe3ff

def z488 : W := mkw 0x9208900880220212 0x1241120110044042 0x0000000000000000 0x0000000000000000

def z489 : W := mkw 0x932efa9fd27f47db 0x1265df53fa4fe8fb 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z490 : W := mkw 0x2cfd17ecbda2ba30 0x859fa2fd97b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z491 : W := mkw 0x920af81bc06f06da 0x12415f03780de0db 0x1007f807c01f01fc 0x2200ff00f803e03f

def z492 : W := mkw 0xbeffffbff06f0000 0x17dffff7fe0de000 0xb3fffffff8ff0007 0xf67fffffff1fe000

def z493 : W := mkw 0x0000004009003020 0x0000000801200604 0x490000000703f038 0x0920000000e07e07

def z494 : W := mkw 0x867f9e000027c000 0x30cff3c00004f800 0x027ffe000003e006 0x004fffc000007c00

def z495 : W := mkw 0x10004013400004ca 0x0200080268000099 0x00000007000001c0 0x00000000e0000038

def z496 : W := mkw 0x3880413aa0000000 0x0710082754000000 0x0000003800000000 0x4000000700000000

def z497 : W := mkw 0x08f501a400000000 0x011ea03480000000 0x006001c000000000 0x800c003800000000

def z498 : W := mkw 0x41262ac55fdd7de9 0x4824c558abfbafbd 0xffe61fc7ffffffff 0xbffcc3f8ffffffff

def z499 : W := mkw 0x49d161f605c81d80 0x493a2c3ec0b903b0 0x2c99e1ff00e01fc1 0xc5933c3fe01c03f8

def z500 : W := mkw 0xd67ffe1346ffc4ca 0x3acfffc268dff899 0x737ffe0707ffe1c6 0x0e6fffc0e0fffc38

def z501 : W := mkw 0x0050040004808000 0x000a008000901000 0x406006000700e002 0x080c00c000e01c00

def z502 : W := mkw 0x922efa1bc27f46da 0x1245df43784fe8db 0x7ffffe3fc7ffffff 0x6fffffc7f8ffffff

def z503 : W := mkw 0x10d8557beda2befa 0x821b0aaf7db457df 0xeff81fffffe3ffff 0xfdff03fffffc7fff

def z504 : W := mkw 0x0000004001001000 0x0000000800200200 0x4be001c007001001 0x897c003800e00200

def z505 : W := mkw 0x92daf97bc5ef1eda 0x125b5f2f78bde3db 0x7ffff9ffc7ff1ffd 0xefffff3ff8ffe3ff

def z506 : W := mkw 0x80022801406f06da 0x10004500280de0db 0x3f861807c0ff1ffd 0x27f0c300f81fe3ff

def z507 : W := mkw 0xcffffffeafffffb0 0xf9ffffffd5fffff6 0xffffffffffffffff 0xffffffffffffffff

def z508 : W := mkw 0x407d340006fa8000 0x080fa68000df5000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z509 : W := mkw 0x9208f01a806a0692 0x12411e03500d40d2 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z510 : W := mkw 0xbe2ffa9fd06f06da 0x17c5ff53fa0de0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z511 : W := mkw 0x920ad81bc027025a 0x12415b037804e04b 0x029ff83fc003003d 0x6053ff07f8006007

def z512 : W := mkw 0x01260ac55b157169 0x0024c158ab62ae2d 0xc0601fc0ff03e03e 0xb80c03f81fe07c07

def z513 : W := mkw 0x00260a8558056069 0x0004c150ab00ac0d 0x82e61fc7f803e03f 0xb05cc3f8ff007c07

def z514 : W := mkw 0x01260ac403155100 0x0024c1588062aa20 0x5be61fc7071ff1c7 0x8b7cc3f8e0e3fe38

def z515 : W := mkw 0x832ebac55b7f7169 0x1065d758ab6fee2d 0xfbffffc7fffff1ff 0xbf7ffff8fffffe3f

def z516 : W := mkw 0x9202e813406f06da 0x12405d02680de0db 0x3d07e00700ff1ff8 0x07a0fc00e01fe3ff

def z517 : W := mkw 0xcff7ebf607dd5d80 0x79fefd7ec0fbabb0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z518 : W := mkw 0x0000000140000048 0x0000000028000009 0x08800007c00011f9 0x21100000f800023f

def z519 : W := mkw 0x0002080140050048 0x000041002800a009 0x00001800c003003c 0x2000030018006007

def z520 : W := mkw 0x36028a0150000000 0x06c051402a000000 0x0000000000000000 0x0000000000000000

def z521 : W := mkw 0x010000c419003121 0x0020001883200624 0x800001c038000000 0x9000003807000000

def z522 : W := mkw 0x00d001600da2ba30 0x801a002c01b45746 0x6ff801f807e3fe39 0xcdff003f00fc7fc7

def z523 : W := mkw 0x39a64bfffb157169 0x0734c97fff62ae2d 0xdbe61fffff1ff1ff 0xfb7cc3ffffe3fe3f

def z524 : W := mkw 0x49fd75fea7d81d80 0x493faebfd4fb03b0 0xfffffffffffc1fc7 0xffffffffffff83f8

def z525 : W := mkw 0xfe7ffe9756ffc000 0x3fcfffd2eadff800 0x737ffe0707ffe006 0x0e6fffc0e0fffc00

def z526 : W := mkw 0x7ffffffffffabfb0 0xcfffffffffff57f6 0xffffffffffffffff 0xffffffffffffffff

def z527 : W := mkw 0x867fbe00006f0000 0x10cff7c0000de000 0x337ffe0000ff0006 0x066fffc0001fe000

def z528 : W := mkw 0x0024008400000000 0x0004801080000000 0x02e601c700000001 0x805cc038e0000000

def z529 : W := mkw 0x110040dfd90037fb 0x0220081bfb2006ff 0x8c8001fff8001ff9 0xf190003fff0003ff

def z530 : W := mkw 0x398041fff1001d80 0x4730083ffe2003b0 0x8c8001fff8001fc1 0xf190003fff0003f8

def z531 : W := mkw 0x00260a015a156069 0x0004c1402b42ac0d 0xd3661e00ff1fe03e 0x3a6cc3c01fe3fc07

def z532 : W := mkw 0x3edbdf3bf0000000 0x07db7be77e000000 0x8019fe38f8000006 0x70033fc71f000000

def z533 : W := mkw 0x120ad81bc00006da 0x02415b03780000db 0x0e9ff83fc0001ffd 0x61d3ff07f80003ff

def z534 : W := mkw 0xc65bbc0004ef8000 0x38cb7780009df000 0x331ff80000ff0004 0x0663ff00001fe000

def z535 : W := mkw 0x49f76bf607dd5d80 0x493eed7ec0fbabb0 0x7fffffff07ffffc7 0xcfffffffe0fffff8

def z536 : W := mkw 0xc77fbe4007ffdd80 0x78eff7c800fffbb0 0x7f7ffe0007ffffc6 0x0fefffc000fffff8

def z537 : W := mkw 0x40fd3568affaba30 0x881fa6ad15ff5746 0xfffffff8fffffe3f 0xffffffff1fffffc7

def z538 : W := mkw 0x4051200004c80000 0x080a240000990000 0x2019e00000e00000 0x04033c00001c0000

def z539 : W := mkw 0x9202e813404d04ca 0x12405d026809a099 0x1b87f807c01f11fd 0x2370ff00f803e23f

def z540 : W := mkw 0xc058340006ffc000 0x380b068000dff800 0x73781e0007ffe006 0x0e6f03c000fffc00

def z541 : W := mkw 0x49f76bf757d81d80 0x493eed7eeafb03b0 0xfffffffffffc1fc7 0xffffffffffff83f8

def z542 : W := mkw 0x00800168ada2ba30 0x8010002d15b45746 0xed8001f8ffe3fe39 0xfdb0003f1ffc7fc7

def z543 : W := mkw 0xc0d83568affffa30 0xb81b06ad15ffff46 0xfff81ff8fffffe3f 0xffff03ff1fffffc7

def z544 : W := mkw 0x0000601200480480 0x00000c0240090090 0x1007e007001c01c0 0x0200fc00e0038038

def z545 : W := mkw 0x3edbdd3be0000000 0x07db7ba77c000000 0x029ff83fc0000005 0x6053ff07f8000000

def z546 : W := mkw 0x492560d607d81d80 0x4924ac1ac0fb03b0 0x7d07e00707fc1fc0 0x0fa0fc00e0ff83f8

def z547 : W := mkw 0xfeffff3aa6ffc000 0x3fdfffe754dff800 0x737ffe3807ffe006 0x4e6fffc700fffc00

def z548 : W := mkw 0x00881168a9223a30 0x8011022d15244746 0xaf9819f8f8e31e3d 0xf5f3033f1f1c63c7

def z549 : W := mkw 0x1008501bc02206da 0x02010a03780440db 0x2f98183fc0e31ffd 0x65f30307f81c63ff

def z550 : W := mkw 0x00081408a0228210 0x8001028114045042 0x0000000000000000 0x0000000000000000

def z551 : W := mkw 0x0124008402100100 0x0024801080420020 0x10060007001c01c0 0x0200c000e0038038

def z552 : W := mkw 0x012e1acddb377379 0x0025c359bb66ee6f 0xfffe1fffffffffff 0xffffc3ffffffffff

def z553 : W := mkw 0x49f503e41f907921 0x493ea07c83f20f24 0xc06007c03f00e002 0x980c00f807e01c00

def z554 : W := mkw 0xc62fba00027f4000 0x38c5f740004fe800 0x331ff80000ff0004 0x0663ff00001fe000

def z555 : W := mkw 0x0024020002104000 0x0004804000420800 0x406006000700e002 0x080c00c000e01c00

def z556 : W := mkw 0x0000004009003020 0x0000000801200604 0xc06007c03f00e002 0x980c00f807e01c00

def z557 : W := mkw 0x00020a0150054049 0x000041402a00a809 0x0000000000000000 0x0000000000000000

def z558 : W := mkw 0x00d81528a4a28a10 0x801b02a514945142 0xa6f81ff8f8e00e07 0xf4df03ff1f1c01c0

def z559 : W := mkw 0x3effdf3aa0000000 0x07dffbe754000000 0x027ffe3800000006 0x404fffc700000000

def z560 : W := mkw 0xd20af81bc6ffc6da 0x3a415f0378dff8db 0x7f9ff83fc7fffffd 0x6ff3ff07f8ffffff

def z561 : W := mkw 0x00d0012004800800 0x001a002400900100 0x2418003800e00e00 0x44830007001c01c0

def z562 : W := mkw 0x00081408a822a230 0x8001028115045446 0xaf981e38f8e3fe3f 0x75f303c71f1c7fc7

def z563 : W := mkw 0x012e1ecdfb37f379 0x8025c3d9bf66fe6f 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z564 : W := mkw 0x088041b600000000 0x01100836c0000000 0x008001ff00000001 0xc010003fe0000000

def z565 : W := mkw 0xd27ff81bc6ff06da 0x1a4fff0378dfe0db 0x7ffff83fc7ff1ffd 0x6fffff07f8ffe3ff

def z566 : W := mkw 0x0000000000220210 0x0000000000044042 0x2d00000000e31e38 0x05a00000001c63c7

def z567 : W := mkw 0x00d81528a822a230 0x801b02a515045446 0x82f81ff8f803e03f 0xf05f03ff1f007c07

def z568 : W := mkw 0x010000400b157169 0x002000080162ae2d 0xdbe01fc0ff1ff1ff 0xbb7c03f81fe3fe3f

def z569 : W := mkw 0x0002080000050000 0x000041000000a000 0x13061800001f0004 0x0260c3000003e000

def z570 : W := mkw 0x4175204007d81d80 0x482ea40800fb03b0 0x7f7fe00007fc1fc0 0x0feffc0000ff83f8

def z571 : W := mkw 0x00d815602da2b820 0x801b02ac05b45704 0xe3781fc03fe3e006 0x9c6f03f807fc7c00

def z572 : W := mkw 0x4925609602580580 0x4924ac12c04b00b0 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z573 : W := mkw 0x49f561f60fdd7de9 0x493eac3ec1fbafbd 0x7fffe1ff07fffff9 0xcffffc3fe0ffffff

def z574 : W := mkw 0x08f561b600480480 0x011eac36c0090090 0x3fffe1ff00fc1fc1 0xc7fffc3fe01f83f8

def z575 : W := mkw 0x820ab801406f0048 0x10415700280de009 0x3b9ff807c0ff11fd 0x2773ff00f81fe23f

def z576 : W := mkw 0xfed9f53aa4ea8000 0x3fdb3ea7549d5000 0x2019e03800e00000 0x44033c07001c0000

def z577 : W := mkw 0x49f561f75fd83de9 0x493eac3eebfb07bd 0xffffe1fffffc1ff9 0xfffffc3fffff83ff

def z578 : W := mkw 0x012402c55b107169 0x00248058ab620e2d 0xc8e007c7ff00f1fb 0xb91c00f8ffe01e3f

def z579 : W := mkw 0x860a9e08a827e230 0xb0c153c11504fc46 0x80001e00f803e03e 0x300003c01f007c07

def z580 : W := mkw 0x362e9e8df0000000 0x06c5d3d1be000000 0x82e61fc7f8000007 0xb05cc3f8ff000000

def z581 : W := mkw 0x1208d01a80000000 0x02411a0350000000 0x0019e03800000000 0x40033c0700000000

def z582 : W := mkw 0x012400c40b157169 0x002480188162ae2d 0x5be601c7071ff1f9 0x8b7cc038e0e3fe3f

def z583 : W := mkw 0x0000000004a28000 0x0000000000945000 0x6100000007e3e000 0x0c20000000fc7c00

def z584 : W := mkw 0x40f5216007d81800 0x081ea42c00fb0300 0x7fffe1f807fc1e01 0xcffffc3f00ff83c0

def z585 : W := mkw 0x8608940000228000 0x30c1128000045000 0x0000000000000000 0x0000000000000000

def z586 : W := mkw 0x000004002800a020 0x8000008005001404 0x800006003800e002 0x100000c007001c00

def z587 : W := mkw 0xcffffff75ffffde9 0x79fffffeebffffbd 0xffffffffffffffff 0xffffffffffffffff

def z588 : W := mkw 0x0880413200000c80 0x4110082640000190 0x0400003800000e00 0x40800007000001c0

def z589 : W := mkw 0x0000000008056069 0x000000000100ac0d 0x000000000003e038 0x0000000000007c07

def z590 : W := mkw 0xdb27e897425d05ca 0x5b64fd12e84ba0b9 0x1007e007001c01c0 0x0200fc00e0038038

def z591 : W := mkw 0x4801601200480480 0x49002c0240090090 0x0001e00000000000 0x00003c0000000000

def z592 : W := mkw 0x012402c41b157169 0x002480588362ae2d 0xd96007c03f1ff1fa 0x9b2c00f807e3fe3f

def z593 : W := mkw 0x198041ffc1001fda 0x4330083ff82003fb 0x0c8001ffc0001ff9 0xe190003ff80003ff

def z594 : W := mkw 0xc67fbe00025d4000 0x38cff7c0004ba800 0x127ffe00001c0006 0x024fffc000038000

def z595 : W := mkw 0x8202a800004d0000 0x104055000009a000 0x1007e000001c0000 0x0200fc0000038000

def z596 : W := mkw 0x010000c559003169 0x00200018ab20062d 0xcbe01fc7ff03f1ff 0xb97c03f8ffe07e3f

def z597 : W := mkw 0x920ad81bc02706da 0x12415b037804e0db 0x0c80183fc0031ffd 0x61900307f80063ff

def z598 : W := mkw 0x005814400da2b020 0x000b028801b45604 0xebf81fc0ffe3f03f 0xbd7f03f81ffc7e07

def z599 : W := mkw 0x00881568a922ba30 0x801102ad15245746 0x8c801ff8f803fe3f 0xf19003ff1f007fc7

def z600 : W := mkw 0x3800409750000000 0x07000812ea000000 0x0000000700000000 0x00000000e0000000

def z601 : W := mkw 0x932ef8dfc37f17da 0x1265df1bf86fe2fb 0x7ffff9ffc7ff1ffd 0xefffff3ff8ffe3ff

def z602 : W := mkw 0x7effffbff4c80c80 0x4fdffff7fe990190 0xa6fffffff8e00e07 0xf4dfffffff1c01c0

def z603 : W := mkw 0x01260a400b157169 0x0024c1480162ae2d 0x5b661e00071ff1fe 0x0b6cc3c000e3fe3f

def z604 : W := mkw 0x0000004009003020 0x0000000801200604 0x888001c0f8001039 0xb11000381f000207

def z605 : W := mkw 0x7fffffbff2580580 0x4ffffff7fe4b00b0 0x92fffffff81c01c7 0xf25fffffff038038

def z606 : W := mkw 0x922efa9fd06f06da 0x1245df53fa0de0db 0xbffffffff8ff1fff 0xf7ffffffff1fe3ff

def z607 : W := mkw 0x920ab809c06f06da 0x12415701380de0db 0x3d001800c0ff1ffc 0x27a00300181fe3ff

def z608 : W := mkw 0x7ffdf5fea7d81d80 0x4fffbebfd4fb03b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z609 : W := mkw 0x09a64bf75b157de9 0x4134c97eeb62afbd 0xdfe61fffff1fffff 0xfbfcc3ffffe3ffff

def z610 : W := mkw 0x2c25028410000000 0x0584a05082000000 0x0000000000000000 0x0000000000000000

def z611 : W := mkw 0xcf7ffe9606ffc580 0x79efffd2c0dff8b0 0x737ffe0707ffe1c6 0x0e6fffc0e0fffc38

def z612 : W := mkw 0x49f561f607d81d80 0x493eac3ec0fb03b0 0x5067e1c7071c01c0 0x8a0cfc38e0e38038

def z613 : W := mkw 0x9326ead75b5d75eb 0x1264dd5aeb6baebd 0xdbe7ffc7ff1ff1ff 0xbb7cfff8ffe3fe3f

def z614 : W := mkw 0x7ed9f53aa4c80c80 0x4fdb3ea754990190 0x2419e03800e00e00 0x44833c07001c01c0

def z615 : W := mkw 0x38d855fffda2ba30 0x871b0abfffb45746 0xeff81fffffe3fe3f 0xfdff03fffffc7fc7

def z616 : W := mkw 0x3fffdffff3101100 0x07fffbfffe620220 0xdbffffffff1c11c7 0xfb7fffffffe38238

def z617 : W := mkw 0x00d81568a5801800 0x001b02ad14b00300 0xeff81ff8ffe01e07 0xfdff03ff1ffc03c0

def z618 : W := mkw 0xc62fbe00027fc000 0x38c5f7c0004ff800 0x1007fe00001fe006 0x0200ffc00003fc00

def z619 : W := mkw 0x3fffdffff9003169 0x07fffbffff20062d 0x8afffffff80011ff 0xf15fffffff00023f

def z620 : W := mkw 0x38a64bbff0000000 0x0714c977fe000000 0x82e61ffff8000007 0xf05cc3ffff000000

def z621 : W := mkw 0x00d81568ada2ba30 0x801b02ad15b45746 0x6d18003807e3fe38 0x4da3000700fc7fc7

def z622 : W := mkw 0x920af81bc06f0000 0x12415f03780de000 0x339ff83fc0ff0005 0x6673ff07f81fe000

def z623 : W := mkw 0xd627ea13425d44ca 0x3ac4fd42684ba899 0x1007e007001c01c0 0x0200fc00e0038038

def z624 : W := mkw 0x012402c41b107121 0x0024805883620e24 0xcbe01fc0ff03f03f 0xb97c03f81fe07e07

def z625 : W := mkw 0xfeffffbff25d4000 0x3fdffff7fe4ba800 0x92fffffff81c0007 0xf25fffffff038000

def z626 : W := mkw 0x9000601bc06f06da 0x12000c03780de0db 0x3d80003fc0ff1ff9 0x67b00007f81fe3ff

def z627 : W := mkw 0x920a9809c027025a 0x124153013804e04b 0x2f981838c0e31e3d 0x65f30307181c63c7

def z628 : W := mkw 0x7ff7ebf757d81d80 0x4ffefd7eeafb03b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z629 : W := mkw 0xdad9f13a84ea0e92 0x5b5b3e27509d41d2 0x2419e03800e00e00 0x44833c07001c01c0

def z630 : W := mkw 0xc7ffbfedfffffb79 0xb8fff7fdbfffff6f 0xffffffffffffffff 0xffffffffffffffff

def z631 : W := mkw 0x00d81568a9003020 0x001b02ad15200604 0xcbf81ff8ff03f03f 0xf97f03ff1fe07e07

def z632 : W := mkw 0x930af85bcb7f77fb 0x12615f0b796feeff 0x7f9ff83fc7fffffd 0x6ff3ff07f8ffffff

def z633 : W := mkw 0x800020400defbefa 0x9000040801bdf7df 0x7d00000007fffff8 0x0fa0000000ffffff

def z634 : W := mkw 0x38d855bff0000000 0x071b0ab7fe000000 0x82f81ffff8000007 0xf05f03ffff000000

def z635 : W := mkw 0x00d81568a5a29a10 0x801b02ad14b45342 0x6ff801f807e01e01 0xcdff003f00fc03c0

def z636 : W := mkw 0x920afa1bd86f66fb 0x12415f437b0decdf 0xbf9ffe3ff8ffffff 0x77f3ffc7ff1fffff

def z637 : W := mkw 0xc67fbe400ffffa30 0xb8cff7c801ffff46 0x7f7ffe0007fffe3e 0x0fefffc000ffffc7

def z638 : W := mkw 0x120af81bc0480480 0x02415f0378090090 0x3f9ff83fc0fc1fc5 0x67f3ff07f81f83f8

def z639 : W := mkw 0x4100004007901900 0x4820000800f20320 0x4000000007000000 0x0800000000e00000

def z640 : W := mkw 0x4925008402100100 0x4924a01080420020 0x0000000000000000 0x0000000000000000

def z641 : W := mkw 0x2cfd17acb0000000 0x059fa2f596000000 0x82f81ff8f8000007 0xf05f03ff1f000000

def z642 : W := mkw 0x49fd15ecafb2bb30 0xc93fa2bd95f65766 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z643 : W := mkw 0x0100008550000149 0x00200010aa000029 0x00000007000001c0 0x00000000e0000038

def z644 : W := mkw 0xbe27ea97504d04ca 0x17c4fd52ea09a099 0x1007e007001c01c0 0x0200fc00e0038038

def z645 : W := mkw 0x00260a8550050048 0x0004c150aa00a009 0x9be61fc7f81f11ff 0xb37cc3f8ff03e23f

def z646 : W := mkw 0x3fffdffff1001d80 0x47fffbfffe2003b0 0x8efffffff8001fc7 0xf1dfffffff0003f8

def z647 : W := mkw 0x167fde1bc0000000 0x02cffbc378000000 0x02fffe3fc0000007 0x605fffc7f8000000

def z648 : W := mkw 0x0100004009003169 0x002000080120062d 0x08000000000011f8 0x010000000000023f

def z649 : W := mkw 0xc67fbe015effe069 0x38cff7c02bdffc0d 0xf37ffe00ffffe03e 0x3e6fffc01ffffc07

def z650 : W := mkw 0x920ab809c06f025a 0x12415701380de04b 0x331ff800c0ff003c 0x2663ff00181fe007

def z651 : W := mkw 0xc000200004ea8000 0x38000400009d5000 0x2000000000e00000 0x04000000001c0000

def z652 : W := mkw 0x82dabd68adefba30 0x905b57ad15bdf746 0xfffffff8fffffe3f 0xffffffff1fffffc7

def z653 : W := mkw 0x49f521e407d81d80 0x493ea43c80fb03b0 0x7d6001c007fc1fc0 0x8fac003800ff83f8

def z654 : W := mkw 0x01260a855a156169 0x0024c150ab42ac2d 0x90061e07f81fe1fe 0x3200c3c0ff03fc3f

def z655 : W := mkw 0x4000200006d80000 0x0800040000db0000 0x7100000007fc0000 0x0e20000000ff8000

def z656 : W := mkw 0x09f541f601001d80 0x413ea83ec02003b0 0x0effe1ff00001fc1 0xc1dffc3fe00003f8

def z657 : W := mkw 0x0008140000228000 0x0001028000045000 0x00001e000003e006 0x000003c000007c00

def z658 : W := mkw 0x00000008a8002230 0x8000000115000446 0x80000000f8000038 0x300000001f000007

def z659 : W := mkw 0x3e7fde9750000000 0x07cffbd2ea000000 0x027ffe0700000006 0x004fffc0e0000000

def z660 : W := mkw 0x01d81568afb7fb79 0x803b02ad15f6ff6f 0xfff81ff8ffffffff 0xffff03ff1fffffff

def z661 : W := mkw 0x2400060030000000 0x048000c006000000 0x8000060038000002 0x100000c007000000

def z662 : W := mkw 0x1affd9bfc0000000 0x035ffb37f8000000 0x02fff9ffc0000005 0xe05fff3ff8000000

def z663 : W := mkw 0xd67ffe1bc6ffc000 0x3acfffc378dff800 0x73fffe3fc7ffe007 0x6e7fffc7f8fffc00

def z664 : W := mkw 0x01020ac559057169 0x00204158ab20ae2d 0x88801fc7f803f1ff 0xb11003f8ff007e3f

def z665 : W := mkw 0x49f541f607901d80 0x493ea83ec0f203b0 0x4ce001ff07001fc1 0xc99c003fe0e003f8

def z666 : W := mkw 0xc000200006ffc6da 0x3800040000dff8db 0x7d00000007fffff8 0x0fa0000000ffffff

def z667 : W := mkw 0x45770ec55f95f169 0x28aee1d8abf2be2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z668 : W := mkw 0x0024000002100000 0x0004800000420000 0x53660000071c0000 0x0a6cc00000e38000

def z669 : W := mkw 0xbeffffbff06a0692 0x17dffff7fe0d40d2 0xa6fffffff8e00e07 0xf4dfffffff1c01c0

def z670 : W := mkw 0x0000000000000000 0x0000000000000000 0x43601e000703e006 0x086c03c000e07c00

def z671 : W := mkw 0x0124028412104101 0x0024805082420820 0x0000000000000000 0x0000000000000000

def z672 : W := mkw 0x865a9e0004a7c000 0x30cb53c00094f800 0x63781e0007e3e006 0x0c6f03c000fc7c00

def z673 : W := mkw 0xc65bbe0004efc000 0x38cb77c0009df800 0x2019fe0000e3e006 0x04033fc0001c7c00

def z674 : W := mkw 0x00d005602da2ba30 0x801a00ac05b45746 0xed6007c03fe3fe3a 0x9dac00f807fc7fc7

def z675 : W := mkw 0x0100004001001d80 0x40200008002003b0 0x0c00000000001fc0 0x01800000000003f8

def z676 : W := mkw 0x0000020018006021 0x0000004003000c04 0x800006003800e002 0x100000c007001c00

def z677 : W := mkw 0x6df507e437901900 0x4dbea0fc86f20320 0xc06007c03f000002 0x980c00f807e00000

def z678 : W := mkw 0x00d005602d80b820 0x801a00ac05b01704 0xeff807f83fe0fe03 0xddff00ff07fc1fc0

def z679 : W := mkw 0x000810488da2ba30 0x8001020911b45746 0x6f981838c7e3fe3d 0x6df3030718fc7fc7

def z680 : W := mkw 0x288001a430000000 0x0510003486000000 0x800001c038000000 0x9000003807000000

def z681 : W := mkw 0x92dafd3be4ef8eda 0x925b5fa77c9df1db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z682 : W := mkw 0x00d81568ada2ba30 0x801b02ad15b45746 0xe47807f83fe0ee02 0xdc8f00ff07fc1dc0

def z683 : W := mkw 0x010000c401001100 0x0020001880200220 0x088001c7000011c1 0x81100038e0000238

def z684 : W := mkw 0x005814400da2ba30 0x800b028801b45746 0x6f781e0007e3fe3e 0x0def03c000fc7fc7

def z685 : W := mkw 0x0000004009003a30 0x8000000801200746 0x0c00000000001e38 0x01800000000003c7

def z686 : W := mkw 0x4100200002580580 0x48200400004b00b0 0x10000000001c01c0 0x0200000000038038

def z687 : W := mkw 0x4000200004c80c80 0x4800040000990190 0x2400000000e00e00 0x04800000001c01c0

def z688 : W := mkw 0x6cf507a43690c000 0x2d9ea0f486d21800 0xc06007c03f00e002 0x980c00f807e01c00

def z689 : W := mkw 0x49f521e407d81900 0x493ea43c80fb0320 0x737fe1c007fc0000 0x8e6ffc3800ff8000

def z690 : W := mkw 0x01f60be55f957969 0x003ec17cabf2af2d 0xfffe1fffffffffff 0xffffc3ffffffffff

def z691 : W := mkw 0x3efdd5bea0000000 0x07dfbab7d4000000 0x02ffe1ff00000001 0xc05ffc3fe0000000

def z692 : W := mkw 0x12dadd7beda2ba30 0x825b5baf7db45746 0xefffffffffe3fe3f 0xfdfffffffffc7fc7

def z693 : W := mkw 0xc100204007ff1fda 0x5820040800ffe3fb 0x7d00000007ff1ff8 0x0fa0000000ffe3ff

def z694 : W := mkw 0x49ff7ffffffffff9 0xc93fefffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z695 : W := mkw 0x86028a0000054000 0x30c051400000a800 0x0000000000000000 0x0000000000000000

def z696 : W := mkw 0xc67fbe08aeffe230 0xb8cff7c115dffc46 0xf37ffe00ffffe03e 0x3e6fffc01ffffc07

def z697 : W := mkw 0x017e1ec55fb7f169 0x002fc3d8abf6fe2d 0xfbfe1fc7fffff1ff 0xbf7fc3f8fffffe3f

def z698 : W := mkw 0x01260ac559003169 0x0024c158ab20062d 0x8ae61fc7f80011ff 0xb15cc3f8ff00023f

def z699 : W := mkw 0x00fe1fadf0000000 0x001fc3f5be000000 0x82fe1ffff8000007 0xf05fc3ffff000000

def z700 : W := mkw 0x06ff9f68ada2ba30 0x80dff3ed15b45746 0xeffffff8ffe3fe3f 0xfdffffff1ffc7fc7

def z701 : W := mkw 0x49f541f607901900 0x493ea83ec0f20320 0x42ffe1ff07000001 0xc85ffc3fe0e00000

def z702 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0x301fe00000fc0000 0x0603fc00001f8000

def z703 : W := mkw 0x9202e81bc04d06da 0x12405d037809a0db 0x1c87e03fc01c1ff9 0x6390fc07f80383ff

def z704 : W := mkw 0x4075000006900000 0x080ea00000d20000 0x4060000007000000 0x080c000000e00000

def z705 : W := mkw 0x3e2fde9ff0000000 0x07c5fbd3fe000000 0x8007fe07f8000006 0x3000ffc0ff000000

def z706 : W := mkw 0x0659940000000000 0x00cb328000000000 0x0019e00000000000 0x00033c0000000000

def z707 : W := mkw 0x49f561b606d80d80 0x493eac36c0db01b0 0x36ffe1ff00fc0fc1 0xc6dffc3fe01f81f8

def z708 : W := mkw 0x4df507e42f90f920 0xe9bea0fc85f21f24 0xc06007c03f00e002 0x980c00f807e01c00

def z709 : W := mkw 0xc10020400ffffde9 0x7820040801ffffbd 0x7d00000007fffff8 0x0fa0000000ffffff

def z710 : W := mkw 0x400020400deabeb0 0xc800040801bd57d6 0x6d00000007e3fe38 0x0da0000000fc7fc7

def z711 : W := mkw 0x49f563f607d85d80 0x493eac7ec0fb0bb0 0x7fffe7ff07fcffc3 0xcffffcffe0ff9ff8

def z712 : W := mkw 0x3a88d1bff0000000 0x07511a37fe000000 0x8099e1fff8000001 0xf0133c3fff000000

def z713 : W := mkw 0xc67fbe0156ffc049 0x38cff7c02adff809 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z714 : W := mkw 0x417560d607d81580 0x082eac1ac0fb02b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z715 : W := mkw 0x01260ac55b157169 0x0024c158ab62ae2d 0xfffe1fffffffffff 0xffffc3ffffffffff

def z716 : W := mkw 0x492d749eaa7aa7b0 0xc925ae93d54f54f6 0x9007fe07f81fe1fe 0x3200ffc0ff03fc3f

def z717 : W := mkw 0xc0772a0006ffc000 0x380ee54000dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z718 : W := mkw 0xc67fbe08a6ffc000 0x38cff7c114dff800 0xf37ffe00ffffe006 0x3e6fffc01ffffc00

def z719 : W := mkw 0x3fd9d57aab157169 0x07fb3aaf5562ae2d 0x5919e038071ff1f8 0x4b233c0700e3fe3f

def z720 : W := mkw 0x4000601204c80c80 0x48000c0240990190 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z721 : W := mkw 0xc67fbe0006ffc480 0x38cff7c000dff890 0x7f7ffe0007ffffc6 0x0fefffc000fffff8

def z722 : W := mkw 0x000a781bc06f06d8 0x00014f03780de0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z723 : W := mkw 0x867f9e0004a7c000 0x30cff3c00094f800 0x637ffe0007e3e006 0x0c6fffc000fc7c00

def z724 : W := mkw 0x110040dfd9003169 0x0220081bfb20062d 0x888001fff80011f9 0xf110003fff00023f

def z725 : W := mkw 0x7ed9f53aa4ea8e90 0xcfdb3ea7549d51d2 0x2419e03800e00e00 0x44833c07001c01c0

def z726 : W := mkw 0x49f565f607d89d80 0x493eacbec0fb13b0 0x7fffe7ff07fcffc3 0xcffffcffe0ff9ff8

def z727 : W := mkw 0x118041fff9003ffb 0x8230083fff2007ff 0x8c8001fff8001ff9 0xf190003fff0003ff

def z728 : W := mkw 0x388041fff9003820 0x8710083fff200704 0x808001fff8000001 0xf010003fff000000

def z729 : W := mkw 0x3edbdfbff0000000 0x07db7bf7fe000000 0x8099fffff8000007 0xf0133fffff000000

def z730 : W := mkw 0x167fde9fd0000000 0x02cffbd3fa000000 0x82fffffff8000007 0xf05fffffff000000

def z731 : W := mkw 0x025a9c0004a28000 0x004b538000945000 0x637ffe0007e3e006 0x0c6fffc000fc7c00

def z732 : W := mkw 0x098041fff9003ff9 0xc130083fff2007ff 0x8c8001fff8001ff9 0xf190003fff0003ff

def z733 : W := mkw 0xd67fbe09c6ffc25a 0x3acff7c138dff84b 0x7bfffe07c7fff1ff 0x2f7fffc0f8fffe3f

def z734 : W := mkw 0x1affddbfe0000000 0x035ffbb7fc000000 0x82fffffff8000007 0xf05fffffff000000

def z735 : W := mkw 0xfe27ea97525d44ca 0x3fc4fd52ea4ba899 0x1007e007001c01c0 0x0200fc00e0038038

def z736 : W := mkw 0xc67fbe0006ffc25a 0x38cff7c000dff84b 0x737ffe0007ffe03e 0x0e6fffc000fffc07

def z737 : W := mkw 0xd67fbe09c6ffc000 0x3acff7c138dff800 0x737ffe00c7ffe006 0x2e6fffc018fffc00

def z738 : W := mkw 0x01260ac55b103120 0x0024c158ab620624 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z739 : W := mkw 0x412460d607d81d80 0x48248c1ac0fb03b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z740 : W := mkw 0x960afe1bc06f06da 0x12c15fc3780de0db 0x3f9ffe3fc0ff1fff 0x67f3ffc7f81fe3ff

def z741 : W := mkw 0x0080417aa9003eb0 0x8010082f552007d6 0x8c8001fff8001ff9 0xf190003fff0003ff

def z742 : W := mkw 0x010020400b5d75e9 0x00200408016baebd 0x7d00000007fffff8 0x0fa0000000ffffff

def z743 : W := mkw 0x8f8adff60127dd80 0x71f15bfec024fbb0 0x0c801fff0003ffc7 0xc19003ffe0007ff8

def z744 : W := mkw 0x00d065722dc8bca0 0x801a0cae45b91794 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z745 : W := mkw 0xb60a9e09f027c25a 0x36c153c13e04f84b 0x80001e00f803e03e 0x300003c01f007c07

def z746 : W := mkw 0x920a9e09f827e27b 0x924153c13f04fc4f 0x80001e00f803e03e 0x300003c01f007c07

def z747 : W := mkw 0x2cd91568ada2ba30 0x859b22ad15b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z748 : W := mkw 0x49f565f627d81d80 0x493eacbec4fb03b0 0xffffe7ff3ffc1fc3 0xdffffcffe7ff83f8

def z749 : W := mkw 0x770abe49f7d81d80 0x4ee157c93efb03b0 0xfd001e00fffc1fc6 0x3fa003c01fff83f8

def z750 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0x8067ffc7f8000006 0xb00cfff8ff000000

def z751 : W := mkw 0x820af812006f06da 0x10415f02400de0db 0x3f9ff83f00ff1ffd 0x47f3ff07e01fe3ff

def z752 : W := mkw 0x6df567f63fd8bda0 0xcdbeacfec7fb17b4 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z753 : W := mkw 0xc67fbe0886ffc210 0x38cff7c110dff842 0x737ffe00c7ffe03e 0x2e6fffc018fffc07

def z754 : W := mkw 0x120ad89fd0000000 0x02415b13fa000000 0x829ff9fff8000005 0xf053ff3fff000000

def z755 : W := mkw 0x80002040096f36fa 0x10000408012de6df 0x7d00000007fffff8 0x0fa0000000ffffff

def z756 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0x6079fe0007e3e006 0x0c0f3fc000fc7c00

def z757 : W := mkw 0x920af81bc06f06da 0x12415f03780de0db 0x3d1fe03f00ff1ff8 0x47a3fc07e01fe3ff

def z758 : W := mkw 0x09f541f607901900 0x013ea83ec0f20320 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z759 : W := mkw 0xc67fbe0006ffca10 0xb8cff7c000dff942 0x777ffe0007ffee06 0x0eefffc000fffdc0

def z760 : W := mkw 0x48d36b335ccd6ce9 0x491a6d666b99ad9d 0xa419fe38f8e3ee3e 0x74833fc71f1c7dc7

def z761 : W := mkw 0x398041fff9003fb0 0xc730083fff2007f6 0x8c8001fff8001ff9 0xf190003fff0003ff

def z762 : W := mkw 0xfeffdfbff6b7c000 0x3fdffbf7fed6f800 0xc2ffffffff03e007 0xf85fffffffe07c00

def z763 : W := mkw 0x3880417aa9003a30 0x8710082f55200746 0x8c8001f8f8001e39 0xf190003f1f0003c7

def z764 : W := mkw 0xc6ffbf28a6ffc210 0x38dff7e514dff842 0xfffffff8fffffe3f 0xffffffff1fffffc7

def z765 : W := mkw 0x022e9a8550000000 0x0045d350aa000000 0x82ffffc7f8000007 0xb05ffff8ff000000

def z766 : W := mkw 0x3effdfbff0000048 0x07dffbf7fe000009 0x8afffffff80011ff 0xf15fffffff00023f

def z767 : W := mkw 0x0000601200480480 0x00000c0240090090 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z768 : W := mkw 0xc10020400fffbffa 0xd820040801fff7ff 0x7d00000007fffff8 0x0fa0000000ffffff

def z769 : W := mkw 0xc00020400deaba30 0xb800040801bd5746 0x6d00000007e3fe38 0x0da0000000fc7fc7

def z770 : W := mkw 0xb60afc1be06f06da 0x16c15f837c0de0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z771 : W := mkw 0x9208f01a806f06da 0x12411e03500de0db 0x3f9fe03f00ff1ff9 0x47f3fc07e01fe3ff

def z772 : W := mkw 0x80d83528a06f06da 0x101b06a5140de0db 0xbff81ff8f8ff1fff 0xf7ff03ff1f1fe3ff

def z773 : W := mkw 0x1080417be9003a30 0x8210082f7d200746 0x8c8001fff8001e39 0xf190003fff0003c7

def z774 : W := mkw 0xbeffdfbff027c25a 0x37dffbf7fe04f84b 0x82fffffff803e03f 0xf05fffffff007c07

def z775 : W := mkw 0xc77fbe8556ffc149 0x38eff7d0aadff829 0xf3ffffc7ffffe1c7 0xbe7ffff8fffffc38

def z776 : W := mkw 0x2eff9facb0000000 0x05dff3f596000000 0x82fffff8f8000007 0xf05fffff1f000000

def z777 : W := mkw 0xacf527a4306f06da 0x159ea4f4860de0db 0xbd6007c038ff1ffa 0x97ac00f8071fe3ff

def z778 : W := mkw 0x00d8753aa4ea8e90 0x801b0ea7549d51d2 0x2419e03800e00e00 0x44833c07001c01c0

def z779 : W := mkw 0x00fd1528a0000000 0x001fa2a514000000 0x82fffff8f8000007 0xf05fffff1f000000

def z780 : W := mkw 0x920af81bc06f06da 0x12415f03780de0db 0x7ffffe3fc7ffffff 0x6fffffc7f8ffffff

def z781 : W := mkw 0x0880613200480c80 0x41100c2640090190 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z782 : W := mkw 0x3e27cad75da2ba30 0x87c4f95aebb45746 0x6d07e00707e3fe38 0x0da0fc00e0fc7fc7

def z783 : W := mkw 0x08d9553aa0000000 0x011b2aa754000000 0x82f9fff8f8000007 0xf05f3fff1f000000

def z784 : W := mkw 0x920a9809c027c25a 0x324153013804f84b 0x00001800c003e03c 0x2000030018007c07

def z785 : W := mkw 0xc000200006ffc000 0x3800040000dff800 0x731fe00007ffe000 0x0e63fc0000fffc00

def z786 : W := mkw 0x400020400ffaba30 0x8800040801ff5746 0x7d00000007fffe38 0x0fa0000000ffffc7

def z787 : W := mkw 0xf88061bff6ffc000 0x3f100c37fedff800 0xf18001ffffffe001 0xfe30003ffffffc00

def z788 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0x9bfffffff81c11c7 0xf37fffffff038238

def z789 : W := mkw 0xc10020400fff7ffb 0x5820040801ffefff 0x7d00000007fffff8 0x0fa0000000ffffff

def z790 : W := mkw 0x2cf547b630000000 0x059ea8f6c6000000 0x8067e7c738000002 0x900cfcf8e7000000

def z791 : W := mkw 0x3fffdfbff2154149 0x07fffbf7fe42a829 0x9bfffffff81f11ff 0xf37fffffff03e23f

def z792 : W := mkw 0x06ff9fadf0000000 0x00dff3f5be000000 0x82fffffff8000007 0xf05fffffff000000

def z793 : W := mkw 0x4075220006d84000 0x080ea44000db0800 0x737fe60007fce002 0x0e6ffcc000ff9c00

def z794 : W := mkw 0x00d0613204c80c80 0x001a0c2640990190 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z795 : W := mkw 0xc0d83528a6ffc000 0x381b06a514dff800 0xf3f81ff8ffffe007 0xfe7f03ff1ffffc00

def z796 : W := mkw 0xc77fbe8556ffc149 0x38eff7d0aadff829 0x7bfffe07c7fff1ff 0x2f7fffc0f8fffe3f

def z797 : W := mkw 0x4051601204c80480 0x080a2c0240990090 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z798 : W := mkw 0xb60a9a09d027025a 0x16c153413a04e04b 0x00001800c003003c 0x2000030018006007

def z799 : W := mkw 0x932cf2de9b7a77b3 0x12659e5bd36f4ef6 0xe479e7f83fe0ee02 0xdc8f3cff07fc1dc0

def z800 : W := mkw 0xcf7fbe8406ffc100 0x79eff7d080dff820 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z801 : W := mkw 0x3effdfbff4a28a10 0x87dffbf7fe945142 0xaffffffff8e31e3f 0xf5ffffffff1c63c7

def z802 : W := mkw 0xfeffbfadf6ffc000 0x3fdff7f5bedff800 0xf37fffc0ffffe006 0xbe6ffff81ffffc00

def z803 : W := mkw 0x4025601202580480 0x0804ac02404b0090 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z804 : W := mkw 0x3effdfbff0050000 0x07dffbf7fe00a000 0x93fffffff81f0007 0xf27fffffff03e000

def z805 : W := mkw 0x49f563f617d85d81 0x493eac7ec2fb0bb0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z806 : W := mkw 0x01260ac55b157169 0x0024c158ab62ae2d 0xd0661fc7ff1fe1fe 0xba0cc3f8ffe3fc3f

def z807 : W := mkw 0x38a64bbff2154000 0x0714c977fe42a800 0xd3e61fffff1fe007 0xfa7cc3ffffe3fc00

def z808 : W := mkw 0x00d8553aa0000000 0x001b0aa754000000 0x82fffffff8000007 0xf05fffffff000000

def z809 : W := mkw 0x467f9e0006b2c000 0x28cff3c000d65800 0x637ffe0007e3e006 0x0c6fffc000fc7c00

def z810 : W := mkw 0x0659940004a28000 0x00cb328000945000 0x6379fe0007e3e006 0x0c6f3fc000fc7c00

def z811 : W := mkw 0xc67db60006fac000 0x38cfb6c000df5800 0x737fe60007fce002 0x0e6ffcc000ff9c00

def z812 : W := mkw 0x3effdfbff0270258 0x07dffbf7fe04e04b 0xbffffffff8ff1fff 0xf7ffffffff1fe3ff

def z813 : W := mkw 0x3e27ca9750000000 0x07c4f952ea000000 0x8087e1c7f8000001 0xb010fc38ff000000

def z814 : W := mkw 0x4075240006d88000 0x080ea48000db1000 0x737fe60007fce002 0x0e6ffcc000ff9c00

def z815 : W := mkw 0x960a9e09d827e27b 0x32c153c13b04fc4f 0x80001e00f803e03e 0x300003c01f007c07

def z816 : W := mkw 0x7effdfbff2104000 0x2fdffbf7fe420800 0x82fffffff8000007 0xf05fffffff000000

def z817 : W := mkw 0x067f9e0000000000 0x00cff3c000000000 0x437ffe000703e006 0x086fffc000e07c00

def z818 : W := mkw 0xc659b40004ea8000 0x38cb3680009d5000 0x6119e00007e3e000 0x0c233c0000fc7c00

def z819 : W := mkw 0x46778e000690c000 0x28cef1c000d21800 0x4067e6000700e002 0x080cfcc000e01c00

def z820 : W := mkw 0x820af813406f04c8 0x10415f02680de099 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z821 : W := mkw 0x01260ac40b157120 0x0024c1588162ae24 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z822 : W := mkw 0x120af81bc04d04c8 0x02415f037809a099 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z823 : W := mkw 0xc6ffbf2006ffc000 0x38dff7e400dff800 0x73fffff807ffe007 0xce7fffff00fffc00

def z824 : W := mkw 0x398041fff90037fb 0x0730083fff2006ff 0x8c8001fff8001ff9 0xf190003fff0003ff

def z825 : W := mkw 0x49d161f605c81d80 0x493a2c3ec0b903b0 0x3f9fe1ff00fc1fc1 0xc7f3fc3fe01f83f8

def z826 : W := mkw 0x388041bff0000000 0x07100837fe000000 0x829fe1fff8000001 0xf053fc3fff000000

def z827 : W := mkw 0x3effdfbff4a28210 0x07dffbf7fe945042 0xefffffffffe3fe3f 0xfdfffffffffc7fc7

def z828 : W := mkw 0x3effdfbff0000692 0x07dffbf7fe0000d2 0x86fffffff8000e07 0xf0dfffffff0001c0

def z829 : W := mkw 0x49a561f603581d80 0x4934ac3ec06b03b0 0x3f9fe1ff00fc1fc1 0xc7f3fc3fe01f83f8

def z830 : W := mkw 0x000020400deabeb0 0x8000040801bd57d6 0x7d00000007fffff8 0x0fa0000000ffffff

def z831 : W := mkw 0xdbff99edc7b71b5a 0x5b7ff33db8f6e36b 0x406019c0c703003c 0xa80c033818e06007

def z832 : W := mkw 0x9208f01bc06a06da 0x12411e03780d40db 0x3f9fe03fc0fc1ff9 0x67f3fc07f81f83ff

def z833 : W := mkw 0xc6a7ab68ab5d7a30 0xb8d4f56d156baf46 0x9c87e1f8f81c1e39 0xf390fc3f1f0383c7

def z834 : W := mkw 0x08f543b610000000 0x011ea876c2000000 0x82ffe7ff38000003 0xd05ffcffe7000000

def z835 : W := mkw 0xb88061bff06f06da 0x17100c37fe0de0db 0xbd8001fff8ff1ff9 0xf7b0003fff1fe3ff

def z836 : W := mkw 0x41d0617207d81d80 0x483a0c2e40fb03b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z837 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0xaffffffff8e01e07 0xf5ffffffff1c03c0

def z838 : W := mkw 0x44772e0006ddc000 0x288ee5c000dbb800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z839 : W := mkw 0x960afa1bc06f46da 0x32c15f43780de8db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z840 : W := mkw 0xf67fbe09f6ffc25a 0x3ecff7c13edff84b 0xf37ffe00ffffe03e 0x3e6fffc01ffffc07

def z841 : W := mkw 0x012402c41b107121 0x0024805883620e24 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z842 : W := mkw 0x098041f609003de9 0x4130083ec12007bd 0x0c8001ff00001ff9 0xc190003fe00003ff

def z843 : W := mkw 0x69f561f637d81d80 0x4d3eac3ec6fb03b0 0xffffe1ff3ffc1fc1 0xdffffc3fe7ff83f8

def z844 : W := mkw 0xc601a00006ffc000 0x38c0340000dff800 0x7101e00007ffe000 0x0e203c0000fffc00

def z845 : W := mkw 0x960a9c09c027825a 0x32c153813804f04b 0x00001800c003003c 0x2000030018006007

def z846 : W := mkw 0x7effdfbff6900000 0x0fdffbf7fed20000 0xc2ffffffff000007 0xf85fffffffe00000

def z847 : W := mkw 0x120af81bc04806da 0x02415f03780900db 0x3f9ff83fc0fc1ffd 0x67f3ff07f81f83ff

def z848 : W := mkw 0xc65bbe0004efc000 0x38cb77c0009df800 0x6379fe0007e3e006 0x0c6f3fc000fc7c00

def z849 : W := mkw 0x3ef7cfb770000000 0x07def9f6ee000000 0x82e7ffc7f8000007 0xb05cfff8ff000000

def z850 : W := mkw 0x3effdfbff0000210 0x07dffbf7fe000042 0x8efffffff8001e3f 0xf1dfffffff0003c7

def z851 : W := mkw 0x00260ac559053068 0x0004c158ab20a60d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z852 : W := mkw 0x4475260006d8c000 0x288ea4c000db1800 0x5067e600071ce002 0x0a0cfcc000e39c00

def z853 : W := mkw 0x2d270ac55b157169 0x05a4e158ab62ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z854 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0xf3ffffc0ffffe007 0xbe7ffff81ffffc00

def z855 : W := mkw 0x012608c54b153168 0x0024c118a962a62d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z856 : W := mkw 0xbf27ea97525d45cb 0x17e4fd52ea4ba8b9 0x1007e007001c01c0 0x0200fc00e0038038

def z857 : W := mkw 0x3eff9fadf0000000 0x07dff3f5be000000 0x827fffc0f8000006 0xb04ffff81f000000

def z858 : W := mkw 0x010040d7590035e9 0x0020081aeb2006bd 0x8c8001fff8001ff9 0xf190003fff0003ff

def z859 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0x5067fe00071fe006 0x0a0cffc000e3fc00

def z860 : W := mkw 0xc6d9b568adeaba30 0xb8db36ad15bd5746 0xac99e1f8f8e01e39 0xf5933c3f1f1c03c7

def z861 : W := mkw 0x492560d607d81d80 0x4924ac1ac0fb03b0 0x7f9fe03f07fc1fc1 0x4ff3fc07e0ff83f8

def z862 : W := mkw 0x92d2ed736dcdbcea 0x925a5dae6db9b79d 0xd067e7c73f1ce1c2 0x9a0cfcf8e7e39c38

def z863 : W := mkw 0x4df563f607d85d80 0x69beac7ec0fb0bb0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z864 : W := mkw 0x000810488da2ba30 0x8001020911b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z865 : W := mkw 0x49d1617207d81d80 0x493a2c2e40fb03b0 0x7f9fe03f07fc1fc1 0x4ff3fc07e0ff83f8

def z866 : W := mkw 0x920a9809c827227a 0x124153013904e44f 0x80001e00f803e03e 0x300003c01f007c07

def z867 : W := mkw 0xd67f9e09c6b7c25a 0x3acff3c138d6f84b 0x40601e00c703e03e 0x280c03c018e07c07

def z868 : W := mkw 0x3efdd7beb0000000 0x07dfbaf7d6000000 0x82ffe7ff38000003 0xd05ffcffe7000000

def z869 : W := mkw 0x5475461bc690c6da 0x2a8ea8c378d218db 0x4ce0063fc700fffb 0x699c00c7f8e01fff

def z870 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0x7bfffe00c7fff03f 0x2f7fffc018fffe07

def z871 : W := mkw 0x3effdfbff0050048 0x07dffbf7fe00a009 0x82fffffff803003f 0xf05fffffff006007

def z872 : W := mkw 0x3cf547bff0000000 0x079ea8f7fe000000 0x82ffe7fff8000003 0xf05ffcffff000000

def z873 : W := mkw 0xbeff9fadf027025a 0x17dff3f5be04e04b 0x80601fc0f803003e 0xb00c03f81f006007

def z874 : W := mkw 0x00d81568a9223230 0x001b02ad15244646 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z875 : W := mkw 0x920a9809c027025a 0x124153013804e04b 0x0b801800c003103d 0x2170030018006207

def z876 : W := mkw 0xc27fb80006ffc000 0x384ff70000dff800 0x737ff80007ffe004 0x0e6fff0000fffc00

def z877 : W := mkw 0xb60a9e09f827a27a 0x96c153c13f04f44f 0x80001e00f803e03e 0x300003c01f007c07

def z878 : W := mkw 0x4925609602580580 0x4924ac12c04b00b0 0x341fe03f00fc0fc0 0x4683fc07e01f81f8

def z879 : W := mkw 0x830ab8c5596f3169 0x10615718ab2de62d 0xbb9ff9c7f8ff11fd 0xb773ff38ff1fe23f

def z880 : W := mkw 0x2cfd57beb0000000 0x059faaf7d6000000 0x82fffffff8000007 0xf05fffffff000000

def z881 : W := mkw 0xc202a80006ffc000 0x3840550000dff800 0x7107e00007ffe000 0x0e20fc0000fffc00

def z882 : W := mkw 0x4df565f607d89d80 0x69beacbec0fb13b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z883 : W := mkw 0x007d140004a28000 0x000fa28000945000 0x637ffe0007e3e006 0x0c6fffc000fc7c00

def z884 : W := mkw 0x820ab800006f0000 0x10415700000de000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z885 : W := mkw 0xc65bbe0006ffc000 0x38cb77c000dff800 0x7119fe0007ffe006 0x0e233fc000fffc00

def z886 : W := mkw 0xc00020400ffff820 0xb800040801ffff04 0x7100000007ffe000 0x0e20000000fffc00

def z887 : W := mkw 0xc67f9e0006b7c000 0x38cff3c000d6f800 0x427ffe000703e006 0x084fffc000e07c00

def z888 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0x807fe7ff38000002 0xd00ffcffe7000000

def z889 : W := mkw 0x120ad81bc0000000 0x02415b0378000000 0x82fffffff8000007 0xf05fffffff000000

def z890 : W := mkw 0x360a9e09f827e279 0x86c153c13f04fc4f 0x80001e00f803e03e 0x300003c01f007c07

def z891 : W := mkw 0x01266a97525d45c9 0x0024cd52ea4ba8b9 0x1007e007001c01c0 0x0200fc00e0038038

def z892 : W := mkw 0x3ef5c7b630000000 0x07deb8f6c6000000 0x8061e7c038000002 0x900c3cf807000000

def z893 : W := mkw 0x00006012006a0690 0x00000c02400d40d2 0x3f9fe03f00ff1ff9 0x47f3fc07e01fe3ff

def z894 : W := mkw 0x6df565f627d81d80 0x4dbeacbec4fb03b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z895 : W := mkw 0x467d96000690c000 0x28cfb2c000d21800 0x4079e6000700e002 0x080f3cc000e01c00

def z896 : W := mkw 0xc759b4c55deab169 0x38eb3698abbd562d 0xa899e1c7f8e011f9 0xb5133c38ff1c023f

def z897 : W := mkw 0xb60a9e09f827627b 0x16c153c13f04ec4f 0x80001e00f803e03e 0x300003c01f007c07

def z898 : W := mkw 0x198041ffd9003ffb 0x4330083ffb2007ff 0x8c8001fff8001ff9 0xf190003fff0003ff

def z899 : W := mkw 0x960a9e09c027025a 0x12c153c13804e04b 0x00001e00c003003e 0x200003c018006007

def z900 : W := mkw 0x098041f609003fb0 0xc130083ec12007f6 0x0c8001ff00001ff9 0xc190003fe00003ff

def z901 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0x7ffffe3807fffe07 0x4fffffc700ffffc0

def z902 : W := mkw 0x80026813406f06da 0x10004d02680de0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z903 : W := mkw 0xd67fbe09c6ffc6da 0x3acff7c138dff8db 0x7f7ffe00c7fffffe 0x2fefffc018ffffff

def z904 : W := mkw 0x2cf567b630480480 0x059eacf6c6090090 0xbfffe7ff38fc1fc3 0xd7fffcffe71f83f8

def z905 : W := mkw 0x3effdfbff000025a 0x07dffbf7fe00004b 0x82fffffff800003f 0xf05fffffff000007

def z906 : W := mkw 0x49f565f627d89d80 0xc93eacbec4fb13b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z907 : W := mkw 0x7cf547bff690c000 0x2f9ea8f7fed21800 0xc0e007ffff00e003 0xf81c00ffffe01c00

def z908 : W := mkw 0x3edbdf3bf0000000 0x07db7be77e000000 0x82f9fff8f8000007 0xf05f3fff1f000000

def z909 : W := mkw 0xbeffdfbff005004a 0x17dffbf7fe00a009 0x82fffffff8000007 0xf05fffffff000000

def z910 : W := mkw 0x0100605203581580 0x00200c0a406b02b0 0x7f9fe03f07fc1fc1 0x4ff3fc07e0ff83f8

def z911 : W := mkw 0x00770a0002154000 0x000ee1400042a800 0x537ffe00071fe006 0x0a6fffc000e3fc00

def z912 : W := mkw 0x067f9e0004808000 0x00cff3c000901000 0x427ffe000700e006 0x084fffc000e01c00

def z913 : W := mkw 0x49f501e40f907921 0x493ea03c81f20f24 0x406001c00700e000 0x880c003800e01c00

def z914 : W := mkw 0xc67fbe8406ffc000 0x38cff7d080dff800 0x73ffffc707ffe007 0x8e7ffff8e0fffc00

def z915 : W := mkw 0xc65bbc0006ffc000 0x38cb778000dff800 0x731ff80007ffe004 0x0e63ff0000fffc00

def z916 : W := mkw 0xeeffbf2026ffc000 0x3ddff7e404dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z917 : W := mkw 0xc659b40006fac000 0x38cb368000df5800 0x6019e00007e0e000 0x0c033c0000fc1c00

def z918 : W := mkw 0xc27fbc0006ff8000 0x184ff78000dff000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z919 : W := mkw 0x12fedfbff0000000 0x025fdbf7fe000000 0x82fffffff8000007 0xf05fffffff000000

def z920 : W := mkw 0x3effdfbff02206da 0x07dffbf7fe0440db 0xaffffffff8e31fff 0xf5ffffffff1c63ff

def z921 : W := mkw 0x7effdfbff695c000 0x2fdffbf7fed2b800 0xd3ffffffff1fe007 0xfa7fffffffe3fc00

def z922 : W := mkw 0x067f9e0002104000 0x00cff3c000420800 0x427ffe000700e006 0x084fffc000e01c00

def z923 : W := mkw 0xc00020400ffffefa 0xb800040801ffffdf 0x7d00000007fffff8 0x0fa0000000ffffff

def z924 : W := mkw 0x410020400fd87da1 0x4820040801fb0fb4 0x7d00000007fcffc0 0x0fa0000000ff9ff8

def z925 : W := mkw 0x0058340004ea8000 0x000b0680009d5000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z926 : W := mkw 0x0024601202580480 0x00048c02404b0090 0x7fffe03f07fc1fc1 0x4ffffc07e0ff83f8

def z927 : W := mkw 0x098041f609003da0 0x4130083ec12007b4 0x8c8001fff8001ff9 0xf190003fff0003ff

def z928 : W := mkw 0x38fd55bff0000000 0x071faab7fe000000 0x82fffffff8000007 0xf05fffffff000000

def z929 : W := mkw 0xf6ffbf29f6ffc000 0x3edff7e53edff800 0xf3fffff8ffffe007 0xfe7fffff1ffffc00

def z930 : W := mkw 0x862ebe00027fc000 0x30c5d7c0004ff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z931 : W := mkw 0x9000601bc06f06da 0x12000c03780de0db 0x3f9fe03fc0ff1ff9 0x67f3fc07f81fe3ff

def z932 : W := mkw 0x0075601200480480 0x000eac0240090090 0x3fffe03f00fc1fc1 0x47fffc07e01f83f8

def z933 : W := mkw 0x92da9d69eda7ba7a 0x925b53ad3db4f74f 0xc0601fc0ff03e03e 0xb80c03f81fe07c07

def z934 : W := mkw 0x0100605201481d80 0x40200c0a402903b0 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z935 : W := mkw 0x00006052094834a0 0x00000c0a41290694 0xffffffffffffffff 0xffffffffffffffff

def z936 : W := mkw 0x00262a00025d4000 0x0004c540004ba800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z937 : W := mkw 0x920a9809c827a27a 0x924153013904f44f 0x00001800c003e03c 0x2000030018007c07

def z938 : W := mkw 0x16ffdf3be0000000 0x02dffbe77c000000 0x82fffffff8000007 0xf05fffffff000000

def z939 : W := mkw 0xb60a9c09e027025a 0x16c153813c04e04b 0x00001800c003003c 0x2000030018006007

def z940 : W := mkw 0xc475260006ffc000 0x388ea4c000dff800 0x737fe60007ffe002 0x0e6ffcc000fffc00

def z941 : W := mkw 0x44d91568ada2ba30 0xa89b22ad15b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z942 : W := mkw 0x130ad85bcb157169 0x02615b0b7962ae2d 0x5b9ff83fc71ff1fd 0x6b73ff07f8e3fe3f

def z943 : W := mkw 0x447d360006fac000 0x288fa6c000df5800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z944 : W := mkw 0x410020400fd8bda0 0xc820040801fb17b4 0x7d00000007fcffc0 0x0fa0000000ff9ff8

def z945 : W := mkw 0xc27fba0006ff4000 0x184ff74000dfe800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z946 : W := mkw 0x920a9849c927327a 0x124153093924e64f 0xcbe01fc0ff03f03f 0xb97c03f81fe07e07

def z947 : W := mkw 0xc67fbe0006ffc4ca 0x38cff7c000dff899 0x737ffe0007ffe1c6 0x0e6fffc000fffc38

def z948 : W := mkw 0x120ad81bc0270258 0x02415b037804e04b 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z949 : W := mkw 0x120ad85bcda2ba30 0x82415b0b79b45746 0x6f9ff83fc7e3fe3d 0x6df3ff07f8fc7fc7

def z950 : W := mkw 0xc77fbe8406ffc100 0x38eff7d080dff820 0x737ffe0707ffe1c6 0x0e6fffc0e0fffc38

def z951 : W := mkw 0x48f561b604c80c80 0x491eac36c0990190 0x3fffe1ff00fc1fc1 0xc7fffc3fe01f83f8

def z952 : W := mkw 0x3ef7cfb770000000 0x07def9f6ee000000 0x82ffe7ff38000003 0xd05ffcffe7000000

def z953 : W := mkw 0xc677ae0006ddc000 0x38cef5c000dbb800 0x737fe60007fce002 0x0e6ffcc000ff9c00

def z954 : W := mkw 0x920a9809e827227a 0x924153013d04e44f 0x80001800f803003c 0x300003001f006007

def z955 : W := mkw 0x49f561f607d81d80 0x493eac3ec0fb03b0 0x7d1fe03f07fc1fc0 0x4fa3fc07e0ff83f8

def z956 : W := mkw 0x3ef7cfbff0000000 0x07def9f7fe000000 0x80e7e7fff8000003 0xf01cfcffff000000

def z957 : W := mkw 0x2effdfb630000000 0x05dffbf6c6000000 0x82ffffff38000007 0xd05fffffe7000000

def z958 : W := mkw 0x49f561f607d81d80 0x493eac3ec0fb03b0 0x3c9fe1ff00fc1fc1 0xc793fc3fe01f83f8

def z959 : W := mkw 0xc051200006ffc000 0x380a240000dff800 0x7119e00007ffe000 0x0e233c0000fffc00

def z960 : W := mkw 0x920a9809d827227b 0x124153013b04e44f 0x80001800f803003c 0x300003001f006007

def z961 : W := mkw 0x3fffdfbff2104101 0x07fffbf7fe420820 0x82fffffff8000007 0xf05fffffff000000

def z962 : W := mkw 0x820ab800027f4000 0x10415700004fe800 0x731ff80007ffe004 0x0e63ff0000fffc00

def z963 : W := mkw 0xc10020400fffffb0 0xf820040801fffff6 0x7d00000007fffff8 0x0fa0000000ffffff

def z964 : W := mkw 0x1058541bc4a286da 0x020b0a83789450db 0x6ff81e3fc7e3ffff 0x6dff03c7f8fc7fff

def z965 : W := mkw 0x08f545b620000000 0x011ea8b6c4000000 0x82ffe7ff38000003 0xd05ffcffe7000000

def z966 : W := mkw 0x920a9809c027025a 0x124153013804e04b 0x0000000000000000 0x0000000000000000

def z967 : W := mkw 0xc6ffbf2006ffc800 0x38dff7e400dff900 0x777ffe3807ffee06 0x4eefffc700fffdc0

def z968 : W := mkw 0x0000004009003020 0x0000000801200604 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z969 : W := mkw 0x3effdfbff6b7c000 0x07dffbf7fed6f800 0xf3ffffffffffe007 0xfe7ffffffffffc00

def z970 : W := mkw 0x7fffdfbff2100100 0x4ffffbf7fe420020 0x82fffffff8000007 0xf05fffffff000000

def z971 : W := mkw 0xc627aa00025d4000 0x38c4f540004ba800 0x5107e000071fe000 0x0a20fc0000e3fc00

def z972 : W := mkw 0x920a9a09c027425a 0x124153413804e84b 0x00001e00c003e03e 0x200003c018007c07

def z973 : W := mkw 0xc67fbe8416ffc000 0x38cff7d082dff800 0xf37fffc03fffe006 0x9e6ffff807fffc00

def z974 : W := mkw 0x0000605205c81c80 0x00000c0a40b90390 0x7f9fe03f07fc1fc1 0x4ff3fc07e0ff83f8

def z975 : W := mkw 0x3a82c9bff0000000 0x07505937fe000000 0x8087e1fff8000001 0xf010fc3fff000000

def z976 : W := mkw 0x3efdd7beb0000000 0x07dfbaf7d6000000 0x82f9fff8f8000007 0xf05f3fff1f000000

def z977 : W := mkw 0xdad9f53aa4ea8e92 0xdb5b3ea7549d51d2 0x2419e03800e00e00 0x44833c07001c01c0

def z978 : W := mkw 0xd67fbe0146ffc04a 0x3acff7c028dff809 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z979 : W := mkw 0x1000405bc9003efa 0x8200080b792007df 0x0c80003fc0001ff9 0x61900007f80003ff

def z980 : W := mkw 0x49f561f607d81d80 0x493eac3ec0fb03b0 0xfffffffffffc1fc7 0xffffffffffff83f8

def z981 : W := mkw 0x820ab809c06f0258 0x10415701380de04b 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z982 : W := mkw 0x00d81568ad803820 0x001b02ad15b00704 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z983 : W := mkw 0xc77fbe0006ffc149 0x38eff7c000dff829 0x737ffe0007ffe1c6 0x0e6fffc000fffc38

def z984 : W := mkw 0x920a9c09c027825a 0x124153813804f04b 0x00001e00c003e03e 0x200003c018007c07

def z985 : W := mkw 0xdb27ea97525d45cb 0x5b64fd52ea4ba8b9 0x1007e007001c01c0 0x0200fc00e0038038

def z986 : W := mkw 0x48f5613206d80c80 0x491eac2640db0190 0x7fffe03f07fc1fc1 0x4ffffc07e0ff83f8

def z987 : W := mkw 0x3effdfbff4800800 0x07dffbf7fe900100 0xa6fffffff8e00e07 0xf4dfffffff1c01c0

def z988 : W := mkw 0x3fffdfbff2100100 0x07fffbf7fe420020 0x92fffffff81c01c7 0xf25fffffff038038

def z989 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0x7bfffe0707fff1c7 0x0f7fffc0e0fffe38

def z990 : W := mkw 0x00d81568ada2ba30 0x801b02ad15b45746 0xe4781ff8ffe3ee3e 0xfc8f03ff1ffc7dc7

def z991 : W := mkw 0x06278a0002154000 0x00c4f1400042a800 0x5367fe00071fe006 0x0a6cffc000e3fc00

def z992 : W := mkw 0x960a9a09c027425a 0x32c153413804e84b 0x00001800c003003c 0x2000030018006007

def z993 : W := mkw 0x3effdfbff2154000 0x07dffbf7fe42a800 0x92fffffff81c0007 0xf25fffffff038000

def z994 : W := mkw 0xbeffdfbff027025a 0x17dffbf7fe04e04b 0xaffffffff8e31e3f 0xf5ffffffff1c63c7

def z995 : W := mkw 0x410020400fd83da0 0x4820040801fb07b4 0x7d00000007fffff8 0x0fa0000000ffffff

def z996 : W := mkw 0x8258b40004ea8000 0x104b1680009d5000 0x6379fe0007e3e006 0x0c6f3fc000fc7c00

def z997 : W := mkw 0x3eafdfbff0000000 0x07d5fbf7fe000000 0x8087fffff8000007 0xf010ffffff000000

def z998 : W := mkw 0xc208b00006ffc000 0x3841160000dff800 0x7119e00007ffe000 0x0e233c0000fffc00

def z999 : W := mkw 0x09f561f601481d80 0x413eac3ec02903b0 0x3fffe1ff00fc1fc1 0xc7fffc3fe01f83f8

def z1000 : W := mkw 0x49f507e43f90f921 0xc93ea0fc87f21f24 0xc06007c03f00e002 0x980c00f807e01c00

def z1001 : W := mkw 0x920a9c09e027025a 0x124153813c04e04b 0x80001e00f803003e 0x300003c01f006007

def z1002 : W := mkw 0xbeffdfbff4a7c000 0x37dffbf7fe94f800 0xe3ffffffffe3e007 0xfc7ffffffffc7c00

def z1003 : W := mkw 0xceffbf2006ffc800 0x79dff7e400dff900 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1004 : W := mkw 0x4475661206d8c480 0x288eacc240db1890 0x7fffe63f07fcffc3 0x4ffffcc7e0ff9ff8

def z1005 : W := mkw 0x3ea7cbbff0000000 0x07d4f977fe000000 0x82e7fffff8000007 0xf05cffffff000000

def z1006 : W := mkw 0x3fffdfbff0000580 0x47fffbf7fe0000b0 0x82fffffff80001c7 0xf05fffffff000038

def z1007 : W := mkw 0x088061b600480480 0x01100c36c0090090 0x3f9fe1ff00fc1fc1 0xc7f3fc3fe01f83f8

def z1008 : W := mkw 0x3effdf3aa0000000 0x07dffbe754000000 0x82fffff8f8000007 0xf05fffff1f000000

def z1009 : W := mkw 0x06278a8550000000 0x00c4f150aa000000 0x82e7ffc7f8000007 0xb05cfff8ff000000

def z1010 : W := mkw 0x49f561f60fd87da1 0x493eac3ec1fb0fb4 0x7fffe1ff07fcffc1 0xcffffc3fe0ff9ff8

def z1011 : W := mkw 0xf67fbe8df6ffc000 0x3ecff7d1bedff800 0xf3ffffc7ffffe007 0xbe7ffff8fffffc00

def z1012 : W := mkw 0x00006012004806da 0x00000c02400900db 0x3f9fe03f00fc1ff9 0x47f3fc07e01f83ff

def z1013 : W := mkw 0x067f9e0000000000 0x00cff3c000000000 0x82ffffc0f8000007 0xb05ffff81f000000

def z1014 : W := mkw 0x828ab968a96f3a30 0x9051572d152de746 0xbf9ff9f8f8ff1e3d 0xf7f3ff3f1f1fe3c7

def z1015 : W := mkw 0x49f563f617d81d80 0x493eac7ec2fb03b0 0xffffe7ff3ffc1fc3 0xdffffcffe7ff83f8

def z1016 : W := mkw 0xc6ffbf2026ffc800 0xb8dff7e404dff900 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1017 : W := mkw 0xc659b40006ffc000 0x38cb368000dff800 0x7379fe0007ffe006 0x0e6f3fc000fffc00

def z1018 : W := mkw 0x36ff9f29f0000000 0x06dff3e53e000000 0x82fffff8f8000007 0xf05fffff1f000000

def z1019 : W := mkw 0x4801601200480480 0x49002c0240090090 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z1020 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0x8bfffffff803103f 0xf17fffffff006207

def z1021 : W := mkw 0x08ff5fbff0000000 0x011febf7fe000000 0x82fffffff8000007 0xf05fffffff000000

def z1022 : W := mkw 0x3fffdfbff2154149 0x07fffbf7fe42a829 0xd3ffffffff1fe1c7 0xfa7fffffffe3fc38

def z1023 : W := mkw 0x80262a85506f06da 0x1004c550aa0de0db 0xbfe61fc7f8ff1fff 0xb7fcc3f8ff1fe3ff

def z1024 : W := mkw 0x920af81bc06f06da 0x12415f03780de0db 0x3c9fe03fc0fc1ff9 0x6793fc07f81f83ff

def z1025 : W := mkw 0x867f9e000237c000 0x30cff3c00046f800 0x537ffe00071fe006 0x0a6fffc000e3fc00

def z1026 : W := mkw 0x800020400defba30 0x9000040801bdf746 0x7d00000007fffe38 0x0fa0000000ffffc7

def z1027 : W := mkw 0x390040d759003169 0x0720081aeb20062d 0x888001c7f80011f9 0xb1100038ff00023f

def z1028 : W := mkw 0x3effdfbff4a28a10 0x87dffbf7fe945142 0xe7ffffffffe3ee07 0xfcfffffffffc7dc0

def z1029 : W := mkw 0x3e7fde9750000000 0x07cffbd2ea000000 0x82ffffc7f8000007 0xb05ffff8ff000000

def z1030 : W := mkw 0x01fe1fadf6b7cb59 0x803fc3f5bed6f96b 0x341e003f00fc0fc0 0x4683c007e01f81f8

def z1031 : W := mkw 0x492560d603581580 0x4924ac1ac06b02b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1032 : W := mkw 0x40f5617207d81c80 0x081eac2e40fb0390 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1033 : W := mkw 0x81002040096f37fb 0x10200408012de6ff 0x3d00000000ff1ff8 0x07a00000001fe3ff

def z1034 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0x711fe00007ffe000 0x0e23fc0000fffc00

def z1035 : W := mkw 0x827ebe0006ffc000 0x104fd7c000dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1036 : W := mkw 0x3effdfbff2100000 0x07dffbf7fe420000 0xd3ffffffff1c0007 0xfa7fffffffe38000

def z1037 : W := mkw 0x2cf74fb770000000 0x059ee9f6ee000000 0x82fffffff8000007 0xf05fffffff000000

def z1038 : W := mkw 0xc67fbe0006ffc210 0x38cff7c000dff842 0x7f7ffe0007fffe3e 0x0fefffc000ffffc7

def z1039 : W := mkw 0x128ad93be0000000 0x02515b277c000000 0x829ff9fff8000005 0xf053ff3fff000000

def z1040 : W := mkw 0x2df507e43f90f921 0x85bea0fc87f21f24 0xc06007c03f00e002 0x980c00f807e01c00

def z1041 : W := mkw 0x3e81c1bff0000000 0x07d03837fe000000 0x8081e1fff8000001 0xf0103c3fff000000

def z1042 : W := mkw 0x012462d61b5875a1 0x00248c5ac36b0eb4 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z1043 : W := mkw 0x00d81568ada2ba30 0x801b02ad15b45746 0xfffe1fffffffffff 0xffffc3ffffffffff

def z1044 : W := mkw 0xc67fbe0886ffc000 0x38cff7c110dff800 0x73fffe38c7ffe007 0x6e7fffc718fffc00

def z1045 : W := mkw 0x00881168a9223a30 0x8011022d15244746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1046 : W := mkw 0x3ed9d53aa0000000 0x07db3aa754000000 0x8099e1f8f8000001 0xf0133c3f1f000000

def z1047 : W := mkw 0x00d0613200480480 0x001a0c2640090090 0x3fffe1ff00fc1fc1 0xc7fffc3fe01f83f8

def z1048 : W := mkw 0x93268ac55b15716b 0x1264d158ab62ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1049 : W := mkw 0x398041fff9003121 0x0730083fff200624 0x808001fff8000001 0xf010003fff000000

def z1050 : W := mkw 0xc67fbe00025d4000 0x38cff7c0004ba800 0x537ffe00071fe006 0x0a6fffc000e3fc00

def z1051 : W := mkw 0xbed9f53aa4ea8e92 0x97db3ea7549d51d2 0x2419e03800e00e00 0x44833c07001c01c0

def z1052 : W := mkw 0x010208414b157169 0x002041082962ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1053 : W := mkw 0xc25abc0006ffc000 0x384b578000dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1054 : W := mkw 0x398041fff9003b79 0x8730083fff20076f 0x8c8001fff8001ff9 0xf190003fff0003ff

def z1055 : W := mkw 0x920a9a09d027425b 0x124153413a04e84b 0x00001800c003003c 0x2000030018006007

def z1056 : W := mkw 0x3effdfbff0000a10 0x87dffbf7fe000142 0x86fffffff8000e07 0xf0dfffffff0001c0

def z1057 : W := mkw 0x920afc1bc06f86da 0x12415f83780df0db 0x3f9ffe3fc0ffffff 0x67f3ffc7f81fffff

def z1058 : W := mkw 0x3effdfbff0220210 0x07dffbf7fe044042 0xa6fffffff8e00e07 0xf4dfffffff1c01c0

def z1059 : W := mkw 0xc67fbe0146ffc048 0x38cff7c028dff809 0x737ffe00c7ffe03e 0x2e6fffc018fffc07

def z1060 : W := mkw 0x08f541b750000000 0x011ea836ea000000 0x82ffe1fff8000001 0xf05ffc3fff000000

def z1061 : W := mkw 0x4df507e41f90f921 0x69bea0fc83f21f24 0xc06007c03f00e002 0x980c00f807e01c00

def z1062 : W := mkw 0x4df567f607d81d80 0x49beacfec0fb03b0 0x7fffe7ff07fc1fc3 0xcffffcffe0ff83f8

def z1063 : W := mkw 0x49f501e40f903920 0x493ea03c81f20724 0xc06007c03f00e002 0x980c00f807e01c00

def z1064 : W := mkw 0x4059340004ea8000 0x080b2680009d5000 0x6379fe0007e3e006 0x0c6f3fc000fc7c00

def z1065 : W := mkw 0x960a9e09e827e27a 0xb2c153c13d04fc4f 0x80001e00f803e03e 0x300003c01f007c07

def z1066 : W := mkw 0x3effdfbff0228000 0x07dffbf7fe045000 0x82fffffff803e007 0xf05fffffff007c00

def z1067 : W := mkw 0x00d81528a4a28210 0x001b02a514945042 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1068 : W := mkw 0x867fbe00027f4000 0x10cff7c0004fe800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1069 : W := mkw 0x410020400fdd7169 0x0820040801fbae2d 0x7900000007fff1f8 0x0f20000000fffe3f

def z1070 : W := mkw 0xc677aa0006dd4000 0x38cef54000dba800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1071 : W := mkw 0x467fbe0006dd4000 0x08cff7c000dba800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1072 : W := mkw 0x00264a9750000000 0x0004c952ea000000 0x82fffffff8000007 0xf05fffffff000000

def z1073 : W := mkw 0xc62fbe0006ffc000 0x38c5f7c000dff800 0x7107fe0007ffe006 0x0e20ffc000fffc00

def z1074 : W := mkw 0x06ff9f68a9003a30 0x80dff3ed15200746 0x8efffff8f8001e3f 0xf1dfffff1f0003c7

def z1075 : W := mkw 0x38f74bbff0000000 0x071ee977fe000000 0x82fffffff8000007 0xf05fffffff000000

def z1076 : W := mkw 0x2cf547b630000000 0x059ea8f6c6000000 0x8079e7f838000002 0xd00f3cff07000000

def z1077 : W := mkw 0x4000601206d80480 0x08000c0240db0090 0x7f9fe03f07fc1fc1 0x4ff3fc07e0ff83f8

def z1078 : W := mkw 0xc65bbc0004ef8000 0x38cb7780009df000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1079 : W := mkw 0xc659b40004ea8000 0x38cb3680009d5000 0x6079e60007e0e002 0x0c0f3cc000fc1c00

def z1080 : W := mkw 0xbeffdfbff0054000 0x37dffbf7fe00a800 0x82fffffff8000007 0xf05fffffff000000

def z1081 : W := mkw 0x28f541b630000000 0x051ea836c6000000 0x82ffe1ff38000001 0xd05ffc3fe7000000

def z1082 : W := mkw 0x920afa1bd06f06da 0x12415f437a0de0db 0xbf9ffe3ff8ff1fff 0x77f3ffc7ff1fe3ff

def z1083 : W := mkw 0x2eff9fa570000000 0x05dff3f4ae000000 0x82ffffc7f8000007 0xb05ffff8ff000000

def z1084 : W := mkw 0xc67fbe08a6ffc210 0xb8cff7c114dff842 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1085 : W := mkw 0x407f3e0006ffc000 0x080fe7c000dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1086 : W := mkw 0x7effdfbff4808000 0x2fdffbf7fe901000 0x82fffffff8000007 0xf05fffffff000000

def z1087 : W := mkw 0x3e27ca9750000000 0x07c4f952ea000000 0x8067e7c738000002 0x900cfcf8e7000000

def z1088 : W := mkw 0x820af81a806f0690 0x10415f03500de0d2 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1089 : W := mkw 0x9202e81bc04d06da 0x12405d037809a0db 0x3f9fe03fc0fc1ff9 0x67f3fc07f81f83ff

def z1090 : W := mkw 0x7f27ea97525d45c9 0x4fe4fd52ea4ba8b9 0x1007e007001c01c0 0x0200fc00e0038038

def z1091 : W := mkw 0x00d005602d80b820 0x801a00ac05b01704 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1092 : W := mkw 0x120af81bc06a0690 0x02415f03780d40d2 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1093 : W := mkw 0xeeffbfacb6ffc000 0x3ddff7f596dff800 0xf3fffff8ffffe007 0xfe7fffff1ffffc00

def z1094 : W := mkw 0x498061f607d81d80 0x49300c3ec0fb03b0 0x7f9fe1ff07fc1fc1 0xcff3fc3fe0ff83f8

def z1095 : W := mkw 0xd000601bc6ffc6da 0x3a000c0378dff8db 0x7d80003fc7fffff9 0x6fb00007f8ffffff

def z1096 : W := mkw 0x49f561f607d81d80 0x493eac3ec0fb03b0 0x7ffff9ffc7ff1ffd 0xefffff3ff8ffe3ff

def z1097 : W := mkw 0xc677ae0006ffc000 0x38cef5c000dff800 0x7167e60007ffe002 0x0e2cfcc000fffc00

def z1098 : W := mkw 0xd67fbe0886ffc212 0x3acff7c110dff842 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1099 : W := mkw 0x08f541b600000000 0x011ea836c0000000 0x82fffffff8000007 0xf05fffffff000000

def z1100 : W := mkw 0xc67db60006fac000 0x38cfb6c000df5800 0x6379fe0007e3e006 0x0c6f3fc000fc7c00

def z1101 : W := mkw 0x447506000690c000 0x288ea0c000d21800 0x427fe6000700e002 0x084ffcc000e01c00

def z1102 : W := mkw 0x45270ac55b157169 0x28a4e158ab62ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1103 : W := mkw 0x00800168ada2ba30 0x8010002d15b45746 0xefe01ff8ffe3fe3f 0xfdfc03ff1ffc7fc7

def z1104 : W := mkw 0x467fbe0006fa8000 0x08cff7c000df5000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1105 : W := mkw 0x38d141bff0000000 0x071a2837fe000000 0x8099e1fff8000001 0xf0133c3fff000000

def z1106 : W := mkw 0x1000405bc90036fa 0x0200080b792006df 0x8c8001fff8001ff9 0xf190003fff0003ff

def z1107 : W := mkw 0x6df507e43f90b920 0xcdbea0fc87f21724 0xc06007c03f00e002 0x980c00f807e01c00

def z1108 : W := mkw 0x1226ca9750000000 0x0244d952ea000000 0x82e7ffc7f8000007 0xb05cfff8ff000000

def z1109 : W := mkw 0xc67fbe0886ffc210 0x38cff7c110dff842 0x777ffe3807ffee06 0x4eefffc700fffdc0

def z1110 : W := mkw 0x3efdd5bff0000000 0x07dfbab7fe000000 0x82ffe1fff8000001 0xf05ffc3fff000000

def z1111 : W := mkw 0x2efd97a430000000 0x05dfb2f486000000 0x8079e7c038000002 0x900f3cf807000000

def z1112 : W := mkw 0x010000c55b157169 0x00200018ab62ae2d 0xdbe01fc7ff1ff1ff 0xbb7c03f8ffe3fe3f

def z1113 : W := mkw 0x920af81bc06f06da 0x12415f03780de0db 0xbffffffff8ff1fff 0xf7ffffffff1fe3ff

def z1114 : W := mkw 0x87268ac55b157169 0x30e4d158ab62ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1115 : W := mkw 0x0000605201481480 0x00000c0a40290290 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1116 : W := mkw 0x1080417aa9003eb2 0x8210082f552007d6 0x8c8001f8f8001e39 0xf190003f1f0003c7

def z1117 : W := mkw 0x10264a1bc21546da 0x0204c9437842a8db 0x5fe61e3fc71fffff 0x6bfcc3c7f8e3ffff

def z1118 : W := mkw 0x3effdfbff0220000 0x07dffbf7fe044000 0xa3fffffff8e30007 0xf47fffffff1c6000

def z1119 : W := mkw 0xc67db60006ffc000 0x38cfb6c000dff800 0x7179e60007ffe002 0x0e2f3cc000fffc00

def z1120 : W := mkw 0x0880417aa9003eb0 0xc110082f552007d6 0x8c8001f8f8001e39 0xf190003f1f0003c7

def z1121 : W := mkw 0x860a9e09f827e279 0xb0c153c13f04fc4f 0x80001e00f803e03e 0x300003c01f007c07

def z1122 : W := mkw 0x3f27cad75b157169 0x07e4f95aeb62ae2d 0x5907e007071ff1f8 0x0b20fc00e0e3fe3f

def z1123 : W := mkw 0x6df507e43f907921 0x4dbea0fc87f20f24 0xc06007c03f00e002 0x980c00f807e01c00

def z1124 : W := mkw 0x92d89568ada2ba32 0x925b12ad15b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1125 : W := mkw 0x920af81bc06fc6da 0x32415f03780df8db 0x3f9ff83fc0fffffd 0x67f3ff07f81fffff

def z1126 : W := mkw 0x920a9c09e027825a 0x924153813c04f04b 0x00001800c003003c 0x2000030018006007

def z1127 : W := mkw 0x6df563f617d81d80 0x4dbeac7ec2fb03b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1128 : W := mkw 0xc025200006ffc000 0x3804a40000dff800 0x7107e00007ffe000 0x0e20fc0000fffc00

def z1129 : W := mkw 0x810020400b5d75eb 0x10200408016baebd 0x59000000071ff1f8 0x0b20000000e3fe3f

def z1130 : W := mkw 0x00d815600da2b820 0x001b02ac01b45704 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1131 : W := mkw 0x098041f629003da0 0xc130083ec52007b4 0x8c8001ff38001fc1 0xd190003fe70003f8

def z1132 : W := mkw 0x0000004009003020 0x0000000801200604 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1133 : W := mkw 0x3effdfbff0220210 0x07dffbf7fe044042 0x82fffffff803003f 0xf05fffffff006007

def z1134 : W := mkw 0x4475260006d8c000 0x288ea4c000db1800 0x6079e60007e0e002 0x0c0f3cc000fc1c00

def z1135 : W := mkw 0x367f9e8df0000000 0x06cff3d1be000000 0x82ffffc7f8000007 0xb05ffff8ff000000

def z1136 : W := mkw 0x49f561b606d80d80 0x493eac36c0db01b0 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z1137 : W := mkw 0x0124609602580580 0x00248c12c04b00b0 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z1138 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0xc3ffffffff03e007 0xf87fffffffe07c00

def z1139 : W := mkw 0x9202e813406f06da 0x12405d02680de0db 0x3f9fe03f00ff1ff9 0x47f3fc07e01fe3ff

def z1140 : W := mkw 0xc62fba00027f4000 0x38c5f740004fe800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1141 : W := mkw 0x4df567f61fd8fda1 0x69beacfec3fb1fb4 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z1142 : W := mkw 0x3effdfbeb0000000 0x07dffbf7d6000000 0x827ffff838000006 0xd04fffff07000000

def z1143 : W := mkw 0xc10020400ffff7fb 0x3820040801fffeff 0x7d00000007fffff8 0x0fa0000000ffffff

def z1144 : W := mkw 0x467fbe0006d8c000 0x28cff7c000db1800 0x737ffe0007fce006 0x0e6fffc000ff9c00

def z1145 : W := mkw 0xc67db40006ffc000 0x38cfb68000dff800 0x737fe00007ffe000 0x0e6ffc0000fffc00

def z1146 : W := mkw 0x00d00168ad803a30 0x801a002d15b00746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1147 : W := mkw 0x00260a8552154048 0x0004c150aa42a809 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1148 : W := mkw 0x00260a414b157068 0x0004c1482962ae0d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1149 : W := mkw 0x3edbddbff0000000 0x07db7bb7fe000000 0x829ff9fff8000005 0xf053ff3fff000000

def z1150 : W := mkw 0x067f9e8410000000 0x00cff3d082000000 0x827fffc038000006 0x904ffff807000000

def z1151 : W := mkw 0x08f541bea0000000 0x011ea837d4000000 0x82ffe1fff8000001 0xf05ffc3fff000000

def z1152 : W := mkw 0x4075200006d8c000 0x280ea40000db1800 0x737fe00007fce000 0x0e6ffc0000ff9c00

def z1153 : W := mkw 0x02da9d28a0000000 0x005b53a514000000 0x82fffff8f8000007 0xf05fffff1f000000

def z1154 : W := mkw 0xc67fbe0146ffc048 0x38cff7c028dff809 0x737ffe0707ffe1c6 0x0e6fffc0e0fffc38

def z1155 : W := mkw 0x6df567f63fd87da1 0x4dbeacfec7fb0fb4 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z1156 : W := mkw 0x410020400ffffff9 0xc820040801ffffff 0x7d00000007fffff8 0x0fa0000000ffffff

def z1157 : W := mkw 0x49f501e40f90b920 0xc93ea03c81f21724 0x406001c00700e000 0x880c003800e01c00

def z1158 : W := mkw 0xc6ffbf28a6ffca10 0xb8dff7e514dff942 0xf7fffff8ffffee07 0xfeffffff1ffffdc0

def z1159 : W := mkw 0x010208c559053169 0x00204118ab20a62d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1160 : W := mkw 0x0024609600480480 0x00048c12c0090090 0x3fffe1ff00fc1fc1 0xc7fffc3fe01f83f8

def z1161 : W := mkw 0xe67fbe0036ffc000 0x3ccff7c006dff800 0xf37ffe003fffe006 0x1e6fffc007fffc00

def z1162 : W := mkw 0xc6ffbfadf6ffc000 0x38dff7f5bedff800 0xf3ffffffffffe007 0xfe7ffffffffffc00

def z1163 : W := mkw 0xc67fbe0006ffc692 0x38cff7c000dff8d2 0x777ffe0007ffee06 0x0eefffc000fffdc0

def z1164 : W := mkw 0x7effdfbff4800800 0x4fdffbf7fe900100 0x82fffffff8000007 0xf05fffffff000000

def z1165 : W := mkw 0x1008701bc06a06da 0x02010e03780d40db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1166 : W := mkw 0x48d1613204c80c80 0x491a2c2640990190 0x341fe03f00fc0fc0 0x4683fc07e01f81f8

def z1167 : W := mkw 0x3e2fda9fd0000000 0x07c5fb53fa000000 0x82fffffff8000007 0xf05fffffff000000

def z1168 : W := mkw 0x9202e813404d04ca 0x12405d026809a099 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1169 : W := mkw 0x49f567f63fd8fda1 0xc93eacfec7fb1fb4 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z1170 : W := mkw 0xc675a60006d8c000 0x38ceb4c000db1800 0x4061e6000700e002 0x080c3cc000e01c00

def z1171 : W := mkw 0xc677ae0006ddc000 0x38cef5c000dbb800 0x5367fe00071fe006 0x0a6cffc000e3fc00

def z1172 : W := mkw 0x920afa1bd06f46db 0x12415f437a0de8db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1173 : W := mkw 0xc6ffbf2026ffc000 0x38dff7e404dff800 0xf37fffc03fffe006 0x9e6ffff807fffc00

def z1174 : W := mkw 0x0000601a80480690 0x00000c03500900d2 0x3f9fe03fc0fc1ff9 0x67f3fc07f81f83ff

def z1175 : W := mkw 0x467f9e000695c000 0x28cff3c000d2b800 0x537ffe00071fe006 0x0a6fffc000e3fc00

def z1176 : W := mkw 0x4175605207d81d80 0x482eac0a40fb03b0 0x7fffe03f07fc1fc1 0x4ffffc07e0ff83f8

def z1177 : W := mkw 0x3effdfbff2154048 0x07dffbf7fe42a809 0xdbffffffff1ff1ff 0xfb7fffffffe3fe3f

def z1178 : W := mkw 0xc6ffbf28a6ffca10 0xb8dff7e514dff942 0x7ffffe38c7fffe3f 0x6fffffc718ffffc7

def z1179 : W := mkw 0xf67fbe0156ffc000 0x3ecff7c02adff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1180 : W := mkw 0xc67fbe8556ffc048 0x38cff7d0aadff809 0xfbffffc7fffff1ff 0xbf7ffff8fffffe3f

def z1181 : W := mkw 0x388041fff9003efa 0x8710083fff2007df 0x8c8001fff8001ff9 0xf190003fff0003ff

def z1182 : W := mkw 0x3adaddbff0000000 0x075b5bb7fe000000 0x82fffffff8000007 0xf05fffffff000000

def z1183 : W := mkw 0x49f561f607d81d80 0x493eac3ec0fb03b0 0x747fe1ff07fc0fc0 0xce8ffc3fe0ff81f8

def z1184 : W := mkw 0x920afa1bc06f46da 0x12415f43780de8db 0x3f9ffe3fc0ffffff 0x67f3ffc7f81fffff

def z1185 : W := mkw 0x09d061f605c81d80 0x413a0c3ec0b903b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1186 : W := mkw 0xc67fbe0886ffc6da 0x38cff7c110dff8db 0x7ffffe38c7ffffff 0x6fffffc718ffffff

def z1187 : W := mkw 0x49f561f607d81d80 0x493eac3ec0fb03b0 0x7fffffff07ffffc7 0xcfffffffe0fffff8

def z1188 : W := mkw 0x4100601202580580 0x48200c02404b00b0 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z1189 : W := mkw 0x49f501e41f903921 0x493ea03c83f20724 0xc06001c03f000000 0x980c003807e00000

def z1190 : W := mkw 0x3effdfbff0054000 0x07dffbf7fe00a800 0x82fffffff803e007 0xf05fffffff007c00

def z1191 : W := mkw 0xf67fbe08a6ffc000 0x3ecff7c114dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1192 : W := mkw 0xbeffdfbff237c000 0x37dffbf7fe46f800 0xd3ffffffff1fe007 0xfa7fffffffe3fc00

def z1193 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0x8079fff8f8000006 0xf00f3fff1f000000

def z1194 : W := mkw 0x00081448a922b230 0x8001028915245646 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1195 : W := mkw 0xc627aa0006ddc000 0x38c4f54000dbb800 0x5007e000071ce000 0x0a00fc0000e39c00

def z1196 : W := mkw 0x3ed9d5beb0000000 0x07db3ab7d6000000 0x8019e1f838000000 0xd0033c3f07000000

def z1197 : W := mkw 0x3edbdd3be0000000 0x07db7ba77c000000 0x82fffffff8000007 0xf05fffffff000000

def z1198 : W := mkw 0x49f561f60fd83da0 0x493eac3ec1fb07b4 0xffffe1fffffc1ff9 0xfffffc3fffff83ff

def z1199 : W := mkw 0xc727aac55b5d7169 0x38e4f558ab6bae2d 0x9887e1c7f81c11f9 0xb310fc38ff03823f

def z1200 : W := mkw 0xb20af81bf06f06da 0x16415f037e0de0db 0xbf9ff83ff8ff1ffd 0x77f3ff07ff1fe3ff

def z1201 : W := mkw 0x00d811688da23a30 0x001b022d11b44746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1202 : W := mkw 0xbeffdfbff027025a 0x17dffbf7fe04e04b 0x9bfffffff81f11ff 0xf37fffffff03e23f

def z1203 : W := mkw 0x388041fff9003020 0x0710083fff200604 0x888001fff8001039 0xf110003fff000207

def z1204 : W := mkw 0x067f9e0006b7c000 0x00cff3c000d6f800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1205 : W := mkw 0x7effdfbff6b2c000 0x2fdffbf7fed65800 0xe3ffffffffe3e007 0xfc7ffffffffc7c00

def z1206 : W := mkw 0x4075200006d80000 0x080ea40000db0000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1207 : W := mkw 0x49f561f607d8dd80 0x693eac3ec0fb1bb0 0x7fffe1ff07fcffc1 0xcffffc3fe0ff9ff8

def z1208 : W := mkw 0x06d99568ada2ba30 0x80db32ad15b45746 0xeff9fff8ffe3fe3f 0xfdff3fff1ffc7fc7

def z1209 : W := mkw 0xc10020400ffff121 0x3820040801fffe24 0x7100000007ffe000 0x0e20000000fffc00

def z1210 : W := mkw 0xc62fba0006ffc000 0x38c5f74000dff800 0x731ff80007ffe004 0x0e63ff0000fffc00

def z1211 : W := mkw 0x932e9acddb37737b 0x1265d359bb66ee6f 0xc0601fc0ff03e03e 0xb80c03f81fe07c07

def z1212 : W := mkw 0xc10020400b5d7169 0x38200408016bae2d 0x59000000071ff1f8 0x0b20000000e3fe3f

def z1213 : W := mkw 0x3effdfbff4a28000 0x07dffbf7fe945000 0xa2fffffff8e00007 0xf45fffffff1c0000

def z1214 : W := mkw 0x08274a9750000000 0x0104e952ea000000 0x82e7ffc7f8000007 0xb05cfff8ff000000

def z1215 : W := mkw 0x088041fea9003a30 0x8110083fd5200746 0x8c8001fff8001e39 0xf190003fff0003c7

def z1216 : W := mkw 0xc627aa00025d4000 0x38c4f540004ba800 0x5067e600071ce002 0x0a0cfcc000e39c00

def z1217 : W := mkw 0xd67fbe09c6ffc25a 0x3acff7c138dff84b 0x7ffffe38c7fffe3f 0x6fffffc718ffffc7

def z1218 : W := mkw 0x48d91568ada2ba30 0xc91b22ad15b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1219 : W := mkw 0x41f521e407d81900 0x083ea43c80fb0320 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1220 : W := mkw 0x06d99528a0000000 0x00db32a514000000 0x82f9fff8f8000007 0xf05f3fff1f000000

def z1221 : W := mkw 0x4df567f62fd8fda0 0xe9beacfec5fb1fb4 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z1222 : W := mkw 0x3ed9d53aa0000000 0x07db3aa754000000 0x8079e7f838000002 0xd00f3cff07000000

def z1223 : W := mkw 0x00d001600da2ba30 0x801a002c01b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1224 : W := mkw 0x01f461f607d81d80 0x003e8c3ec0fb03b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1225 : W := mkw 0x077f9e400b157169 0x00eff3c80162ae2d 0x5b7ffe00071ff1fe 0x0b6fffc000e3fe3f

def z1226 : W := mkw 0x3ea7cbb770000000 0x07d4f976ee000000 0x8007e1c738000000 0x9000fc38e7000000

def z1227 : W := mkw 0x4075200006fa8000 0x080ea40000df5000 0x737fe00007ffe000 0x0e6ffc0000fffc00

def z1228 : W := mkw 0x3effdfbff4808000 0x07dffbf7fe901000 0xc2ffffffff00e007 0xf85fffffffe01c00

def z1229 : W := mkw 0xc677aa0006ffc000 0x38cef54000dff800 0x737fe00007ffe000 0x0e6ffc0000fffc00

def z1230 : W := mkw 0xc77fbe0006ffc580 0x78eff7c000dff8b0 0x737ffe0007ffe1c6 0x0e6fffc000fffc38

def z1231 : W := mkw 0xc77fbe8416ffc101 0x38eff7d082dff820 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1232 : W := mkw 0x920a9a09d027025a 0x124153413a04e04b 0x80001e00f803003e 0x300003c01f006007

def z1233 : W := mkw 0x098041f619003da1 0x4130083ec32007b4 0x8c8001ff38001fc1 0xd190003fe70003f8

def z1234 : W := mkw 0x820ab80004ef8000 0x10415700009df000 0x731ff80007ffe004 0x0e63ff0000fffc00

def z1235 : W := mkw 0x3ed9d5bff0000000 0x07db3ab7fe000000 0x82f9fffff8000007 0xf05f3fffff000000

def z1236 : W := mkw 0x40272a00025d4000 0x0804e540004ba800 0x5367fe00071fe006 0x0a6cffc000e3fc00

def z1237 : W := mkw 0x410020400fd83de9 0x4820040801fb07bd 0x7d00000007fc1ff8 0x0fa0000000ff83ff

def z1238 : W := mkw 0xc0262a8556ffc000 0x3804c550aadff800 0xf3e61fc7ffffe007 0xbe7cc3f8fffffc00

def z1239 : W := mkw 0xc67fbe0004ea8000 0x38cff7c0009d5000 0x637ffe0007e3e006 0x0c6fffc000fc7c00

def z1240 : W := mkw 0x00770a8550000000 0x000ee150aa000000 0x82ffffc7f8000007 0xb05ffff8ff000000

def z1241 : W := mkw 0x800020400deabeb2 0x9000040801bd57d6 0x6d00000007e3fe38 0x0da0000000fc7fc7

def z1242 : W := mkw 0x08f561f605c81c80 0x011eac3ec0b90390 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1243 : W := mkw 0xc62fbe00027fc000 0x38c5f7c0004ff800 0x5367fe00071fe006 0x0a6cffc000e3fc00

def z1244 : W := mkw 0x3efdd5bea0000000 0x07dfbab7d4000000 0x82fffffff8000007 0xf05fffffff000000

def z1245 : W := mkw 0xc67fbe0006fac000 0x38cff7c000df5800 0x627ffe0007e0e006 0x0c4fffc000fc1c00

def z1246 : W := mkw 0x3effdfbff0000000 0x07dffbf7fe000000 0x809fe1fff8000001 0xf013fc3fff000000

def z1247 : W := mkw 0x3e8adfbff0000000 0x07d15bf7fe000000 0x829ffffff8000007 0xf053ffffff000000

def z1248 : W := mkw 0xb60afe1bf06fc6da 0x36c15fc37e0df8db 0xbf9ffe3ff8ffffff 0x77f3ffc7ff1fffff

def z1249 : W := mkw 0x49f501e42f903920 0xc93ea03c85f20724 0xc06001c03f000000 0x980c003807e00000

def z1250 : W := mkw 0xfed9f53aa4ea8692 0x3fdb3ea7549d50d2 0x2419e03800e00e00 0x44833c07001c01c0

def z1251 : W := mkw 0x3effdfbff000c000 0x27dffbf7fe001800 0x82fffffff800e007 0xf05fffffff001c00

def z1252 : W := mkw 0x3fffdfbff0000149 0x07fffbf7fe000029 0x82fffffff80001c7 0xf05fffffff000038

def z1253 : W := mkw 0x8008701a806f06da 0x10010e03500de0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1254 : W := mkw 0xee7fbe8416ffc000 0x3dcff7d082dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1255 : W := mkw 0x9208f01a806a0692 0x12411e03500d40d2 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1256 : W := mkw 0x3ef7cbbff0000000 0x07def977fe000000 0x82ffe1fff8000001 0xf05ffc3fff000000

def z1257 : W := mkw 0x1100405bc90037fb 0x0220080b792006ff 0x0c80003fc0001ff9 0x61900007f80003ff

def z1258 : W := mkw 0x48f561b606d80480 0x091eac36c0db0090 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1259 : W := mkw 0x4075200006dd4000 0x080ea40000dba800 0x737fe00007ffe000 0x0e6ffc0000fffc00

def z1260 : W := mkw 0x3effdfbff0054049 0x07dffbf7fe00a809 0x82fffffff8000007 0xf05fffffff000000

def z1261 : W := mkw 0x810020400b7f7169 0x10200408016fee2d 0x7900000007fff1f8 0x0f20000000fffe3f

def z1262 : W := mkw 0x3ed9d57aada2ba30 0x87db3aaf55b45746 0x6d19e03807e3fe38 0x4da33c0700fc7fc7

def z1263 : W := mkw 0xc627aa0006ffc000 0x38c4f54000dff800 0x7367fe0007ffe006 0x0e6cffc000fffc00

def z1264 : W := mkw 0xc67fbe0006ffc000 0x38cff7c000dff800 0x707fe60007fce002 0x0e0ffcc000ff9c00

def z1265 : W := mkw 0x3effdfbff0228210 0x87dffbf7fe045042 0x82fffffff8000007 0xf05fffffff000000

def z1266 : W := mkw 0x0080617201481c80 0x00100c2e40290390 0x3f9fe1ff00fc1fc1 0xc7f3fc3fe01f83f8

def z1267 : W := mkw 0x6df567f637d8dd80 0x6dbeacfec6fb1bb0 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z1268 : W := mkw 0x3e2fde9ff0000000 0x07c5fbd3fe000000 0x82e7ffc7f8000007 0xb05cfff8ff000000

def z1269 : W := mkw 0xbeffdfbff0220212 0x17dffbf7fe044042 0x82fffffff8000007 0xf05fffffff000000

def z1270 : W := mkw 0x49f561f60fd83da0 0x493eac3ec1fb07b4 0xffffe7ff3ffcffc3 0xdffffcffe7ff9ff8

def z1271 : W := mkw 0x2cf507a430000000 0x059ea0f486000000 0x827fe7c038000002 0x904ffcf807000000

def z1272 : W := mkw 0xd727ea97525d45cb 0x3ae4fd52ea4ba8b9 0x1007e007001c01c0 0x0200fc00e0038038

def z1273 : W := mkw 0x920afc1be06f06da 0x12415f837c0de0db 0xbf9ffe3ff8ff1fff 0x77f3ffc7ff1fe3ff

def z1274 : W := mkw 0x398041fff9003de9 0x4730083fff2007bd 0x8c8001fff8001ff9 0xf190003fff0003ff

def z1275 : W := mkw 0x012400c55b103169 0x00248018ab62062d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1276 : W := mkw 0x38d855bff4a28000 0x071b0ab7fe945000 0xe3f81fffffe3e007 0xfc7f03fffffc7c00

def z1277 : W := mkw 0x3effdfbff0000c80 0x47dffbf7fe000190 0x86fffffff8000e07 0xf0dfffffff0001c0

def z1278 : W := mkw 0xc60abe0006ffc000 0x38c157c000dff800 0x731ffe0007ffe006 0x0e63ffc000fffc00

def z1279 : W := mkw 0xbeffdfbff0270000 0x17dffbf7fe04e000 0x82fffffff8030007 0xf05fffffff006000

def z1280 : W := mkw 0x3effdfbff0000480 0x07dffbf7fe000090 0x8efffffff8001fc7 0xf1dfffffff0003f8

def z1281 : W := mkw 0x0050601204c80480 0x000a0c0240990090 0x7fffe03f07fc1fc1 0x4ffffc07e0ff83f8

def z1282 : W := mkw 0xc00020400ffff020 0x3800040801fffe04 0x7900000007fff038 0x0f20000000fffe07

def z1283 : W := mkw 0x80002040096f3efa 0x90000408012de7df 0x3d00000000ff1ff8 0x07a00000001fe3ff

def z1284 : W := mkw 0x3effdfbff4808800 0x87dffbf7fe901100 0x82fffffff8000007 0xf05fffffff000000

def z1285 : W := mkw 0xecf527a436ffc000 0x3d9ea4f486dff800 0xf16007c03fffe002 0x9e2c00f807fffc00

def z1286 : W := mkw 0x09f561f603581580 0x013eac3ec06b02b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1287 : W := mkw 0xbeffdfbff0228000 0x37dffbf7fe045000 0x82fffffff8000007 0xf05fffffff000000

def z1288 : W := mkw 0x410020400fd83fb0 0xc820040801fb07f6 0x7d00000007fc1ff8 0x0fa0000000ff83ff

def z1289 : W := mkw 0xc07d340006ffc000 0x380fa68000dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1290 : W := mkw 0x49f561b602580580 0x493eac36c04b00b0 0x3fffe1ff00fc1fc1 0xc7fffc3fe01f83f8

def z1291 : W := mkw 0x3ef7cbb750000000 0x07def976ea000000 0x82fffffff8000007 0xf05fffffff000000

def z1292 : W := mkw 0x3effdfbff0050048 0x07dffbf7fe00a009 0x92fffffff81c01c7 0xf25fffffff038038

def z1293 : W := mkw 0x3effdfbff4800000 0x07dffbf7fe900000 0xe3ffffffffe00007 0xfc7ffffffffc0000

def z1294 : W := mkw 0x07278ac55b157169 0x00e4f158ab62ae2d 0xdbe7ffc7ff1ff1ff 0xbb7cfff8ffe3fe3f

def z1295 : W := mkw 0x00020a4159057069 0x000041482b20ae0d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1296 : W := mkw 0xb60afa1bd06f06da 0x16c15f437a0de0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1297 : W := mkw 0x48d1617205c81c80 0x491a2c2e40b90390 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1298 : W := mkw 0x3eafdbbff0000000 0x07d5fb77fe000000 0x829ff9fff8000005 0xf053ff3fff000000

def z1299 : W := mkw 0xc67fbe0146ffc000 0x38cff7c028dff800 0x73fffe07c7ffe007 0x2e7fffc0f8fffc00

def z1300 : W := mkw 0x077f9ec559003169 0x00eff3d8ab20062d 0x8affffc7f80011ff 0xb15ffff8ff00023f

def z1301 : W := mkw 0x3affd9bff0000000 0x075ffb37fe000000 0x82fff9fff8000005 0xf05fff3fff000000

def z1302 : W := mkw 0x49270ac55b157169 0x4924e158ab62ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1303 : W := mkw 0x3effdfbff00004ca 0x07dffbf7fe000099 0x82fffffff80001c7 0xf05fffffff000038

def z1304 : W := mkw 0x0825609600480480 0x0104ac12c0090090 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z1305 : W := mkw 0x08d1613200480480 0x011a2c2640090090 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z1306 : W := mkw 0xbeffdfbff02706da 0x17dffbf7fe04e0db 0x8efffffff8031fff 0xf1dfffffff0063ff

def z1307 : W := mkw 0x920a9809c827627b 0x124153013904ec4f 0x00001800c003e03c 0x2000030018007c07

def z1308 : W := mkw 0x49f561f60fd83da0 0x493eac3ec1fb07b4 0x7fffe1ff07fffff9 0xcffffc3fe0ffffff

def z1309 : W := mkw 0x198041ffe9003ffa 0xc330083ffd2007ff 0x8c8001fff8001ff9 0xf190003fff0003ff

def z1310 : W := mkw 0x022e9a0002154000 0x0045d3400042a800 0x537ffe00071fe006 0x0a6fffc000e3fc00

def z1311 : W := mkw 0xc67db40006fa8000 0x38cfb68000df5000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1312 : W := mkw 0x067f9e400da2ba30 0x80cff3c801b45746 0x6f7ffe0007e3fe3e 0x0defffc000fc7fc7

def z1313 : W := mkw 0x3effdfbff2104000 0x07dffbf7fe420800 0xc2ffffffff00e007 0xf85fffffffe01c00

def z1314 : W := mkw 0xc67fbe09c6ffc258 0x38cff7c138dff84b 0x7ffffe3fc7ffffff 0x6fffffc7f8ffffff

def z1315 : W := mkw 0x3effdfbff00506da 0x07dffbf7fe00a0db 0x9ffffffff81f1fff 0xf3ffffffff03e3ff

def z1316 : W := mkw 0x86d89568ada2ba30 0xb0db12ad15b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1317 : W := mkw 0x098041f759003169 0x0130083eeb20062d 0x888001fff80011f9 0xf110003fff00023f

def z1318 : W := mkw 0x09a461f603581d80 0x41348c3ec06b03b0 0x7fffe1ff07fc1fc1 0xcffffc3fe0ff83f8

def z1319 : W := mkw 0x0900609600480580 0x41200c12c00900b0 0x3f9fe03f00fc1fc1 0x47f3fc07e01f83f8

def z1320 : W := mkw 0x00006012004d04c8 0x00000c024009a099 0x3f9fe03f00ff1ff9 0x47f3fc07e01fe3ff

def z1321 : W := mkw 0x0effdfb750000000 0x01dffbf6ea000000 0x82fffffff8000007 0xf05fffffff000000

def z1322 : W := mkw 0xced9f53aa4ea8e90 0xf9db3ea7549d51d2 0x2419e03800e00e00 0x44833c07001c01c0

def z1323 : W := mkw 0x4975609606d80580 0x492eac12c0db00b0 0x7fffe03f07fc1fc1 0x4ffffc07e0ff83f8

def z1324 : W := mkw 0x3aaedbbff0000000 0x0755db77fe000000 0x82fffffff8000007 0xf05fffffff000000

def z1325 : W := mkw 0xc67fbe8556ffc000 0x38cff7d0aadff800 0x737ffe0707ffe006 0x0e6fffc0e0fffc00

def z1326 : W := mkw 0x49f561f60fd8bda0 0xc93eac3ec1fb17b4 0x7fffe1ff07fcffc1 0xcffffc3fe0ff9ff8

def z1327 : W := mkw 0x06ff9f2020000000 0x00dff3e404000000 0x827fffc038000006 0x904ffff807000000

def z1328 : W := mkw 0x36d89568ada2ba30 0x86db12ad15b45746 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1329 : W := mkw 0xb20a9809f027025a 0x164153013e04e04b 0x80001800f803003c 0x300003001f006007

def z1330 : W := mkw 0xc22eba0006ffc000 0x3845d74000dff800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1331 : W := mkw 0x12d8d53aa0000000 0x025b1aa754000000 0x82f9fff8f8000007 0xf05f3fff1f000000

def z1332 : W := mkw 0xcf27ea97525d45c9 0x79e4fd52ea4ba8b9 0x1007e007001c01c0 0x0200fc00e0038038

def z1333 : W := mkw 0xc67fbe0006ffcc80 0x78cff7c000dff990 0x777ffe0007ffee06 0x0eefffc000fffdc0

def z1334 : W := mkw 0x8226aa00025d4000 0x1044d540004ba800 0x5367fe00071fe006 0x0a6cffc000e3fc00

def z1335 : W := mkw 0x1002681bc04d06da 0x02004d037809a0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1336 : W := mkw 0xc10020400ffffb79 0xb820040801ffff6f 0x7d00000007fffff8 0x0fa0000000ffffff

def z1337 : W := mkw 0x010060d601481580 0x00200c1ac02902b0 0x3f9fe1ff00fc1fc1 0xc7f3fc3fe01f83f8

def z1338 : W := mkw 0x005814488da2b230 0x000b028911b45646 0xeff81ff8ffe3fe3f 0xfdff03ff1ffc7fc7

def z1339 : W := mkw 0x37268ac55b157169 0x06e4d158ab62ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1340 : W := mkw 0x867fbe0004ef8000 0x10cff7c0009df000 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1341 : W := mkw 0xc6ffbf28a6ffc000 0x38dff7e514dff800 0x737ffe3807ffe006 0x4e6fffc700fffc00

def z1342 : W := mkw 0xc67fbe0006ddc000 0x38cff7c000dbb800 0x527ffe00071ce006 0x0a4fffc000e39c00

def z1343 : W := mkw 0x3efdd7bff0000000 0x07dfbaf7fe000000 0x80f9e7fff8000003 0xf01f3cffff000000

def z1344 : W := mkw 0x0effdfbea0000000 0x01dffbf7d4000000 0x82fffffff8000007 0xf05fffffff000000

def z1345 : W := mkw 0x960afc1bc06f86da 0x32c15f83780df0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1346 : W := mkw 0x38a541bff0000000 0x0714a837fe000000 0x8087e1fff8000001 0xf010fc3fff000000

def z1347 : W := mkw 0x49f561f62fd83da0 0xc93eac3ec5fb07b4 0xffffe1ff3ffc1fc1 0xdffffc3fe7ff83f8

def z1348 : W := mkw 0x00006013404804c8 0x00000c0268090099 0x3f9fe03fc0fc1ff9 0x67f3fc07f81f83ff

def z1349 : W := mkw 0x2ef78fa430000000 0x05def1f486000000 0x8067e7c038000002 0x900cfcf807000000

def z1350 : W := mkw 0x3effdfb770000000 0x07dffbf6ee000000 0x827fffc738000006 0x904ffff8e7000000

def z1351 : W := mkw 0x36dadf3bf0000000 0x06db5be77e000000 0x82fffffff8000007 0xf05fffffff000000

def z1352 : W := mkw 0x362ede9ff0000000 0x06c5dbd3fe000000 0x82fffffff8000007 0xf05fffffff000000

def z1353 : W := mkw 0x0000601200480480 0x00000c0240090090 0x341fe03f00fc0fc0 0x4683fc07e01f81f8

def z1354 : W := mkw 0xd6d9f53aa4ea8e92 0xbadb3ea7549d51d2 0x2419e03800e00e00 0x44833c07001c01c0

def z1355 : W := mkw 0x012400c40b157169 0x002480188162ae2d 0xdbe61fc7ff1ff1ff 0xbb7cc3f8ffe3fe3f

def z1356 : W := mkw 0x49f561f61fd83da1 0x493eac3ec3fb07b4 0xffffe1ff3ffc1fc1 0xdffffc3fe7ff83f8

def z1357 : W := mkw 0xceffbfa406ffc000 0x39dff7f480dff800 0x737fffc007ffe006 0x8e6ffff800fffc00

def z1358 : W := mkw 0x920afc1be06f86da 0x92415f837c0df0db 0x3f9ff83fc0ff1ffd 0x67f3ff07f81fe3ff

def z1359 : W := mkw 0xc67fbe0006ffc048 0x38cff7c000dff809 0x7b7ffe0007fff1fe 0x0f6fffc000fffe3f

def z1360 : W := mkw 0x865abe0004efc000 0x30cb57c0009df800 0x737ffe0007ffe006 0x0e6fffc000fffc00

def z1361 : W := mkw 0x49f563f61fd87da1 0x493eac7ec3fb0fb4 0xffffffffffffffff 0xffffffffffffffff

def z1362 : W := mkw 0x110040d7590035eb 0x0220081aeb2006bd 0x888001c7f80011f9 0xb1100038ff00023f

def z1363 : W := mkw 0x1affdbbfd0000000 0x035ffb77fa000000 0x82fffffff8000007 0xf05fffffff000000

def z1364 : W := mkw 0x410020400b5d75e9 0x48200408016baebd 0x59000000071ff1f8 0x0b20000000e3fe3f

def z1365 : W := mkw 0x090040d7590035e9 0x4120081aeb2006bd 0x888001c7f80011f9 0xb1100038ff00023f

def z1366 : W := mkw 0xeeffbfa576ffc000 0x3ddff7f4aedff800 0xf3ffffc7ffffe007 0xbe7ffff8fffffc00

def z1367 : W := mkw 0x810020400ffffffb 0x9020040801ffffff 0x7d00000007fffff8 0x0fa0000000ffffff

def z1368 : W := mkw 0xc67fbe0156ffc000 0x38cff7c02adff800 0xf37ffe00ffffe006 0x3e6fffc01ffffc00

def z1369 : W := mkw 0x49f561b606d80d80 0x493eac36c0db01b0 0x777fe03f07fc0fc0 0x4eeffc07e0ff81f8

def z1370 : W := mkw 0x45f507e43f90f921 0xa8bea0fc87f21f24 0xc06007c03f00e002 0x980c00f807e01c00

def z1371 : W := mkw 0xc67fbe0146ffc6da 0x38cff7c028dff8db 0x7ffffe07c7ffffff 0x2fffffc0f8ffffff

def z1372 : W := mkw 0x49f565f62fd8bda0 0xc93eacbec5fb17b4 0xffffffffffffffff 0xffffffffffffffff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z10,z5,z6]),(0,[z1,z11,z8,z3,z12,z4,z5]),(0,[z1,z8,z4,z5,z13,z14,z6])],[(0,[z15,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z16,z3,z4,z5,z6]),(0,[z17,z1,z8,z3,z18,z5,z6]),(0,[z1,z19,z8,z3,z4,z5,z6]),(0,[z1,z8,z20,z3,z4,z5,z6]),(1,[z1,z8,z21,z3,z5,z6])],[(1,[z1,z8,z22,z4,z5,z6]),(0,[z8,z3,z10,z4,z23,z5,z6]),(0,[z1,z8,z3,z4,z24,z5,z6]),(0,[z1,z8,z3,z25,z4,z5,z6]),(0,[z1,z8,z3,z4,z26,z5,z6]),(0,[z27,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z10,z18,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z28]),(0,[z29,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z18,z5,z6,z30])],[(0,[z31,z1,z8,z3,z4,z5,z6]),(0,[z32,z1,z8,z3,z4,z5,z6]),(0,[z33,z1,z8,z34,z3,z4,z5]),(0,[z1,z8,z3,z18,z5,z6,z35]),(0,[z1,z8,z3,z36,z4,z5,z6]),(0,[z37,z9,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z38,z4,z5,z6]),(1,[z1,z8,z3,z39,z5,z6])],[(0,[z1,z8,z40,z3,z4,z5,z6])],[(0,[z1,z8,z41,z3,z42,z4,z5]),(0,[z1,z8,z3,z10,z4,z5,z6]),(1,[z1,z8,z43,z4,z5,z6]),(0,[z1,z8,z44,z3,z4,z5,z6]),(1,[z45,z1,z3,z4,z5,z35]),(1,[z9,z1,z8,z3,z46,z6]),(0,[z9,z1,z8,z3,z5,z6,z30])],[(1,[z1,z8,z47,z4,z5,z6]),(1,[z1,z8,z48,z4,z5,z6]),(0,[z1,z8,z49,z3,z4,z23,z5]),(0,[z1,z3,z4,z5,z50,z51,z6]),(0,[z1,z11,z8,z3,z4,z5,z52]),(0,[z1,z8,z53,z3,z4,z5,z6]),(0,[z54,z1,z8,z55,z4,z5,z6]),(0,[z9,z1,z8,z3,z4,z13,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z56,z6]),(1,[z1,z8,z3,z4,z57,z5]),(0,[z1,z8,z3,z4,z58,z5,z6]),(1,[z8,z3,z59,z4,z5,z6]),(0,[z1,z8,z40,z4,z5,z60,z6]),(0,[z1,z61,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z22,z4,z5,z6]),(0,[z1,z8,z3,z4,z62,z5,z6]),(0,[z1,z8,z63,z3,z4,z5,z6]),(0,[z1,z8,z3,z12,z4,z5,z14]),(0,[z1,z8,z3,z4,z64,z5,z6])],[(0,[z65,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z66,z4,z67,z5,z6])],[(0,[z68,z1,z3,z4,z69,z5,z6]),(0,[z1,z8,z70,z4,z5,z6,z71]),(0,[z1,z8,z3,z72,z4,z5,z6]),(0,[z1,z8,z73,z3,z4,z5,z6]),(0,[z1,z8,z34,z74,z4,z5,z6])],[(0,[z75,z1,z8,z3,z23,z5,z6]),(0,[z1,z8,z3,z4,z5,z52,z76]),(0,[z1,z8,z77,z3,z4,z5,z6]),(0,[z1,z78,z8,z79,z4,z5,z6]),(0,[z1,z80,z8,z3,z4,z69,z6]),(0,[z1,z8,z55,z3,z4,z5,z71]),(0,[z81,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z82,z3,z4,z83,z6])],[(0,[z1,z84,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z85,z4,z5,z6]),(1,[z1,z8,z3,z86,z5,z6]),(0,[z1,z8,z87,z3,z4,z5,z6])],[(0,[z1,z8,z3,z47,z4,z5,z6]),(0,[z1,z88,z8,z3,z4,z5,z6]),(0,[z89,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z90]),(0,[z91,z1,z8,z3,z4,z5,z6]),(0,[z92,z1,z8,z3,z4,z5,z6]),(0,[z54,z1,z8,z93,z4,z5,z6]),(0,[z94,z1,z8,z3,z4,z5,z6]),(0,[z95,z1,z8,z3,z4,z5,z6]),(0,[z96,z9,z1,z8,z3,z5,z6]),(0,[z1,z8,z97,z3,z4,z5,z6])],[(0,[z98,z1,z8,z3,z4,z5,z6]),(0,[z9,z99,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z18,z5,z52,z6]),(0,[z54,z1,z8,z3,z4,z5,z100]),(0,[z1,z101,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z102,z5,z6])]],
   [[(0,[z103,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z104,z5])],[(1,[z1,z8,z41,z3,z4,z5]),(0,[z105,z1,z8,z55,z4,z5,z6]),(1,[z1,z8,z106,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z107]),(0,[z1,z8,z3,z108,z4,z5,z6]),(0,[z109,z1,z8,z3,z4,z5,z52]),(0,[z95,z1,z3,z4,z5,z60,z6])],[(0,[z1,z8,z3,z4,z5,z6,z110]),(0,[z1,z8,z3,z4,z5,z6,z111]),(0,[z1,z8,z3,z59,z4,z5,z6]),(0,[z9,z17,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z112]),(0,[z9,z1,z8,z3,z5,z5,z6])],[(0,[z1,z8,z3,z4,z113,z5,z6]),(0,[z114,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z115,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z116,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z117]),(0,[z1,z8,z118,z3,z42,z4,z5]),(0,[z1,z8,z3,z119,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z14,z52]),(0,[z1,z78,z8,z3,z18,z5,z6]),(0,[z1,z8,z120,z3,z4,z5,z6]),(0,[z1,z80,z3,z4,z69,z5,z6]),(0,[z121,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z122,z6])],[(0,[z1,z123,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z42,z4,z5,z6]),(0,[z1,z8,z3,z124,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z125,z6]),(0,[z1,z80,z8,z3,z4,z60,z6]),(0,[z45,z1,z8,z126,z4,z5,z6]),(0,[z1,z8,z127,z3,z4,z5,z14]),(1,[z9,z1,z8,z3,z6,z76]),(0,[z1,z8,z3,z4,z39,z5,z6])],[(0,[z0,z95,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z128,z4,z5,z6]),(0,[z1,z8,z3,z23,z18,z5,z6]),(0,[z1,z8,z3,z129,z4,z5,z6]),(0,[z130,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z93,z18,z5,z6]),(0,[z1,z8,z3,z4,z5,z131,z6]),(0,[z1,z8,z132,z3,z12,z5,z6]),(0,[z1,z8,z133,z3,z4,z5,z6])],[(0,[z1,z8,z3,z134,z4,z5,z6]),(0,[z1,z8,z135,z3,z4,z5,z6]),(0,[z33,z1,z8,z3,z4,z5,z35]),(0,[z136,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z137,z5,z6]),(0,[z1,z8,z3,z12,z4,z5,z71]),(0,[z138,z9,z1,z8,z3,z5,z6])]],
   [[(0,[z1,z8,z139,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z140,z5,z6]),(0,[z105,z1,z8,z93,z4,z5,z6]),(0,[z1,z8,z3,z4,z141,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z142]),(0,[z1,z8,z143,z3,z93,z5,z6]),(0,[z1,z8,z144,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z71]),(0,[z145,z1,z8,z3,z4,z5,z6])],[(0,[z9,z1,z8,z3,z23,z5,z6]),(1,[z99,z8,z3,z4,z51,z6]),(0,[z1,z8,z3,z4,z5,z111,z71]),(0,[z1,z8,z146,z3,z4,z5,z6]),(0,[z1,z8,z143,z4,z5,z13,z6])],[(0,[z1,z8,z3,z4,z5,z147,z6]),(0,[z1,z8,z3,z4,z148,z5,z6]),(0,[z149,z1,z8,z3,z4,z5,z6]),(0,[z9,z109,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z150,z4,z5,z6]),(0,[z1,z8,z3,z151,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z152]),(0,[z1,z8,z34,z3,z153,z4,z5])],[(0,[z1,z8,z3,z4,z5,z154,z6]),(1,[z1,z8,z4,z5,z155,z6]),(0,[z1,z8,z156,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z157])],[(0,[z105,z8,z70,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z158,z5,z6]),(1,[z1,z8,z55,z4,z5,z71]),(0,[z9,z9,z1,z8,z3,z5,z6]),(0,[z1,z8,z159,z3,z18,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z76])],[(0,[z95,z68,z1,z3,z4,z5,z6]),(1,[z75,z8,z3,z10,z5,z6]),(0,[z109,z1,z8,z34,z3,z4,z5]),(0,[z160,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z161,z3,z4,z5,z6]),(0,[z162,z1,z8,z3,z4,z5,z6])],[(0,[z1,z78,z8,z143,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z163,z6]),(0,[z1,z8,z164,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z165,z5,z6]),(0,[z1,z8,z3,z166,z18,z5,z6]),(0,[z1,z8,z3,z153,z4,z64,z5])],[(0,[z1,z167,z8,z22,z4,z5,z6]),(0,[z54,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z3,z168,z4,z5,z6]),(0,[z45,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z132,z3,z4,z83,z5])]],
   [[(0,[z1,z8,z3,z169,z4,z5,z6])],[(0,[z1,z8,z170,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z171]),(0,[z1,z8,z172,z3,z4,z5,z6]),(0,[z1,z8,z3,z173,z4,z23,z6]),(0,[z1,z8,z3,z4,z5,z155,z6]),(0,[z33,z1,z8,z132,z3,z4,z5]),(0,[z54,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z174,z3,z4,z5]),(0,[z9,z1,z8,z3,z175,z5,z6])],[(1,[z1,z8,z3,z176,z5,z6]),(0,[z9,z1,z80,z8,z3,z5,z6]),(1,[z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z3,z18,z5,z177,z6])],[(0,[z1,z8,z3,z4,z5,z50,z6]),(0,[z54,z1,z8,z178,z4,z5,z6]),(0,[z179,z1,z8,z3,z4,z5,z6]),(0,[z45,z1,z8,z3,z4,z64,z5]),(0,[z1,z8,z3,z4,z5,z6,z180]),(0,[z1,z8,z3,z181,z18,z5,z6])],[(0,[z1,z167,z8,z3,z4,z5,z182]),(0,[z1,z8,z4,z5,z183,z6,z35]),(0,[z1,z184,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z4,z46,z6])],[(0,[z185,z1,z8,z3,z4,z5,z6]),(0,[z186,z1,z8,z70,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z187]),(0,[z1,z8,z159,z4,z18,z5,z6])],[(0,[z188,z1,z8,z3,z4,z5,z6]),(0,[z189,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z156,z70,z4,z5,z6]),(0,[z1,z8,z3,z4,z190,z5,z6]),(0,[z1,z191,z8,z3,z4,z5,z6]),(0,[z1,z8,z192,z3,z4,z5,z6]),(0,[z1,z8,z3,z193,z4,z5,z6]),(0,[z1,z8,z21,z3,z153,z5,z6])]],
   [[(0,[z1,z8,z3,z194,z4,z5,z6]),(0,[z1,z8,z3,z195,z4,z5,z6]),(0,[z1,z8,z3,z196,z4,z5,z6]),(0,[z1,z8,z3,z4,z197,z5,z6]),(0,[z1,z8,z3,z4,z83,z198,z6])],[(0,[z1,z8,z3,z199,z4,z5,z6]),(1,[z1,z8,z200,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z201,z6]),(0,[z9,z1,z8,z202,z3,z5,z6]),(0,[z1,z8,z203,z3,z4,z5,z6])],[(1,[z1,z8,z204,z4,z5,z6]),(0,[z1,z8,z3,z18,z5,z6,z111]),(1,[z1,z78,z178,z4,z5,z6]),(0,[z205,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z206,z5,z6]),(1,[z9,z1,z8,z34,z3,z6]),(0,[z1,z8,z3,z4,z5,z207,z6]),(0,[z1,z8,z3,z4,z5,z208,z6])],[(0,[z209,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z182,z6]),(0,[z1,z210,z8,z3,z4,z5,z6]),(0,[z1,z8,z43,z3,z4,z5,z6]),(0,[z9,z1,z211,z8,z3,z5,z6]),(0,[z95,z1,z8,z212,z4,z5,z6]),(0,[z1,z8,z3,z213,z4,z5,z6])],[(0,[z105,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z178,z3,z18,z5,z6]),(0,[z1,z8,z3,z4,z214,z5,z6]),(0,[z1,z8,z143,z4,z26,z5,z6]),(0,[z215,z1,z8,z3,z4,z5,z6])],[(0,[z109,z8,z3,z4,z5,z6,z111]),(0,[z1,z8,z3,z12,z4,z5,z30])],[(0,[z186,z1,z8,z4,z46,z5,z6]),(0,[z105,z1,z8,z178,z4,z5,z6]),(0,[z1,z8,z216,z3,z18,z5,z6]),(0,[z217,z1,z8,z3,z4,z5,z6])],[(0,[z218,z1,z8,z3,z4,z5,z6]),(0,[z219,z1,z8,z3,z4,z5,z6]),(0,[z33,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z178,z3,z4,z5,z6]),(0,[z220,z9,z1,z8,z3,z5,z6])]],
   [[(0,[z0,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z200,z4,z5,z6]),(1,[z1,z8,z3,z4,z5,z107]),(0,[z109,z1,z8,z3,z4,z5,z35]),(0,[z33,z1,z8,z55,z3,z4,z5]),(0,[z45,z1,z8,z3,z4,z5,z221]),(0,[z1,z8,z3,z4,z222,z5,z6]),(1,[z1,z8,z156,z4,z46,z6]),(0,[z1,z8,z3,z18,z5,z6,z71]),(0,[z1,z8,z3,z4,z5,z6,z223])],[(0,[z1,z8,z224,z3,z4,z5,z6]),(1,[z1,z8,z3,z225,z4,z5])],[(0,[z1,z8,z55,z156,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z226,z6])],[(0,[z1,z8,z3,z4,z227,z5,z6]),(1,[z1,z8,z3,z4,z5,z117]),(0,[z1,z8,z228,z3,z4,z5,z6]),(1,[z1,z8,z4,z229,z5,z6]),(1,[z9,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z5,z230,z6])],[(0,[z1,z8,z3,z4,z176,z5,z6]),(0,[z231,z1,z8,z3,z4,z5,z6]),(0,[z186,z1,z8,z232,z4,z5,z6]),(0,[z233,z1,z8,z3,z4,z5,z6]),(1,[z234,z1,z8,z3,z5,z6]),(1,[z1,z8,z235,z4,z5,z6]),(0,[z1,z8,z236,z3,z4,z5,z6]),(0,[z1,z8,z237,z3,z93,z5,z6]),(0,[z1,z8,z3,z4,z18,z5,z6]),(0,[z1,z8,z3,z18,z5,z6,z76]),(0,[z1,z238,z8,z3,z4,z5,z6])],[(0,[z68,z1,z211,z3,z4,z5,z6]),(0,[z9,z1,z11,z8,z3,z5,z6]),(0,[z9,z1,z8,z203,z3,z5,z6])],[(0,[z186,z8,z3,z42,z4,z5,z6]),(0,[z99,z1,z8,z3,z181,z4,z6]),(0,[z1,z211,z8,z3,z4,z5,z6]),(0,[z1,z8,z212,z3,z4,z5,z6]),(0,[z1,z11,z3,z4,z5,z221,z6]),(0,[z239,z9,z1,z8,z3,z5,z6])],[(1,[z1,z8,z3,z4,z5,z240]),(0,[z1,z211,z8,z3,z168,z5,z6]),(0,[z9,z1,z8,z79,z3,z5,z6]),(0,[z1,z8,z3,z4,z241,z5,z6]),(0,[z9,z1,z8,z3,z5,z6,z76]),(0,[z1,z8,z3,z4,z5,z6,z242])]],
   [[(1,[z1,z8,z3,z243,z5,z6]),(1,[z9,z99,z1,z8,z3,z6]),(0,[z1,z8,z3,z4,z244,z5,z6]),(0,[z1,z8,z3,z4,z245,z5,z6])],[(1,[z0,z2,z3,z4,z5,z6]),(0,[z186,z1,z8,z42,z4,z5,z6]),(0,[z1,z8,z246,z3,z4,z5,z6]),(0,[z99,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z3,z4,z247,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z248]),(0,[z1,z8,z3,z4,z5,z5,z6]),(0,[z1,z8,z3,z4,z229,z5,z6]),(0,[z1,z8,z79,z4,z5,z13,z6]),(0,[z1,z8,z3,z4,z46,z5,z249])],[(0,[z186,z1,z8,z4,z5,z14,z6]),(0,[z250,z1,z8,z3,z181,z4,z6]),(0,[z109,z1,z8,z132,z3,z4,z5]),(0,[z1,z8,z55,z3,z18,z5,z6])],[(0,[z251,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z252,z3,z4,z5,z6]),(0,[z9,z250,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z5,z6,z253]),(0,[z1,z8,z156,z4,z5,z14,z6]),(0,[z254,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z255,z3,z4,z5,z6])],[(1,[z105,z8,z70,z4,z5,z6]),(0,[z33,z1,z8,z3,z4,z5,z111]),(0,[z9,z33,z1,z8,z3,z5,z6]),(1,[z1,z256,z8,z3,z5,z6]),(0,[z1,z8,z3,z181,z4,z46,z6]),(0,[z1,z257,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z166,z4,z5]),(1,[z1,z8,z34,z3,z153,z4])],[(0,[z1,z8,z3,z258,z4,z5,z6]),(0,[z250,z1,z8,z3,z18,z5,z6]),(1,[z1,z211,z3,z67,z5,z6]),(0,[z1,z8,z174,z3,z4,z5,z6]),(0,[z95,z1,z8,z3,z4,z69,z6]),(1,[z1,z8,z3,z259,z5,z6]),(0,[z45,z1,z8,z224,z4,z5,z6]),(1,[z1,z8,z3,z4,z222,z6]),(0,[z260,z1,z8,z3,z4,z5,z6]),(0,[z261,z1,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z34,z3,z5,z6])],[(0,[z99,z1,z8,z200,z4,z5,z6]),(0,[z1,z78,z8,z55,z4,z5,z6]),(1,[z1,z8,z4,z5,z183,z6]),(0,[z1,z262,z8,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z2,z3,z4,z5,z6]),(0,[z99,z1,z8,z204,z4,z5,z6]),(0,[z1,z8,z3,z263,z4,z5,z6]),(0,[z1,z8,z264,z3,z4,z5,z6]),(0,[z1,z8,z265,z3,z4,z5,z6]),(0,[z1,z8,z132,z3,z4,z5,z14]),(0,[z266,z9,z1,z8,z3,z5,z6])],[(0,[z1,z8,z267,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z23,z5,z6]),(1,[z1,z8,z3,z268,z5,z6]),(0,[z1,z269,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z270,z5,z6]),(0,[z271,z1,z8,z3,z4,z5,z6]),(0,[z272,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z55,z127,z4,z5,z6]),(0,[z1,z8,z20,z4,z83,z5,z6])],[(0,[z1,z8,z3,z4,z5,z240,z6])],[(0,[z96,z1,z8,z3,z4,z5,z6])],[(0,[z75,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z273,z4,z5,z6]),(0,[z1,z8,z274,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z275,z6]),(0,[z9,z1,z8,z3,z5,z207,z6]),(0,[z9,z1,z8,z3,z4,z18,z6])],[(0,[z0,z99,z8,z3,z4,z5,z6]),(0,[z99,z1,z8,z3,z4,z5,z107]),(0,[z1,z8,z276,z3,z4,z5,z6]),(0,[z1,z78,z8,z93,z4,z5,z6]),(0,[z1,z8,z3,z4,z277,z5,z6]),(0,[z1,z8,z3,z4,z5,z183,z6]),(0,[z1,z8,z3,z12,z18,z5,z6])],[(0,[z17,z1,z8,z3,z4,z5,z6]),(0,[z95,z1,z8,z3,z4,z60,z6]),(0,[z1,z8,z3,z4,z5,z278,z6]),(0,[z1,z8,z156,z3,z4,z5,z279])]],
   [[(0,[z109,z1,z8,z3,z18,z5,z6]),(0,[z280,z1,z8,z3,z4,z5,z6]),(0,[z17,z1,z8,z3,z168,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z281])],[(0,[z1,z8,z3,z4,z5,z282,z6]),(0,[z109,z1,z8,z55,z3,z4,z5]),(0,[z1,z283,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z143,z3,z5,z6]),(0,[z1,z8,z3,z64,z18,z5,z6]),(0,[z1,z8,z3,z12,z4,z5,z6])],[(0,[z284,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z106,z4,z23,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z6]),(0,[z1,z8,z3,z285,z4,z5,z6]),(0,[z138,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z3,z4,z5,z286,z6]),(0,[z1,z8,z287,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z288]),(0,[z1,z8,z3,z4,z5,z6,z289]),(0,[z290,z1,z8,z3,z4,z5,z6])],[(0,[z291,z1,z8,z3,z4,z5,z6]),(0,[z109,z33,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z5,z292,z13,z6]),(0,[z1,z8,z3,z18,z18,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z293])],[(0,[z294,z1,z8,z3,z4,z5,z6]),(0,[z295,z1,z8,z3,z4,z5,z6]),(0,[z1,z296,z8,z3,z4,z5,z6])],[(0,[z1,z8,z297,z3,z4,z5,z6]),(0,[z186,z1,z8,z3,z4,z5,z298]),(0,[z1,z8,z3,z4,z5,z299,z6]),(1,[z1,z8,z66,z4,z5,z6]),(0,[z1,z8,z132,z3,z4,z5,z71]),(0,[z1,z8,z3,z4,z5,z177,z6])],[(0,[z33,z1,z8,z127,z3,z4,z5]),(0,[z1,z8,z3,z4,z5,z6,z300]),(0,[z301,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z302,z4,z5,z6]),(0,[z1,z8,z3,z4,z259,z5,z6]),(0,[z1,z8,z3,z4,z5,z292,z6]),(0,[z9,z1,z8,z3,z18,z5,z6])]],
   [[(0,[z1,z80,z8,z3,z181,z4,z6]),(0,[z1,z8,z3,z46,z18,z5,z6]),(1,[z1,z8,z3,z5,z303,z6])],[(0,[z1,z8,z304,z3,z4,z5,z6]),(0,[z1,z8,z305,z3,z4,z5,z6]),(0,[z306,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z307,z6]),(0,[z1,z8,z3,z4,z5,z308,z6])],[(0,[z1,z8,z3,z309,z4,z5,z6]),(0,[z234,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z268,z5,z6]),(0,[z1,z8,z228,z3,z4,z5,z51]),(0,[z1,z8,z3,z4,z5,z6,z310]),(1,[z1,z8,z3,z4,z5,z311]),(0,[z312,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z127,z3,z18,z5,z6]),(0,[z9,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z18,z5,z5,z6])],[(0,[z9,z186,z1,z8,z3,z5,z6]),(1,[z1,z8,z313,z4,z5,z6]),(0,[z1,z8,z3,z314,z4,z5,z6]),(0,[z9,z1,z8,z3,z168,z5,z6]),(0,[z95,z1,z8,z315,z4,z5,z6]),(0,[z1,z8,z55,z3,z4,z5,z76]),(0,[z1,z8,z4,z5,z14,z6,z71])],[(0,[z1,z8,z316,z3,z4,z5,z6]),(0,[z317,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z235,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z318,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z319])],[(0,[z75,z320,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z321,z4,z5,z6]),(0,[z1,z8,z3,z66,z4,z5,z6]),(0,[z1,z8,z322,z3,z4,z5,z6]),(1,[z1,z8,z3,z323,z5,z6]),(0,[z1,z8,z3,z4,z324,z5,z6])],[(0,[z186,z1,z8,z3,z4,z5,z325]),(0,[z9,z1,z8,z3,z42,z5,z6]),(0,[z1,z8,z326,z3,z4,z5,z6]),(1,[z1,z8,z327,z4,z5,z6]),(0,[z109,z1,z8,z3,z4,z5,z111]),(1,[z1,z8,z3,z4,z5,z100]),(0,[z1,z11,z8,z34,z3,z4,z5]),(0,[z1,z8,z156,z3,z328,z5,z6]),(1,[z1,z8,z3,z181,z18,z6]),(0,[z1,z8,z3,z4,z5,z6,z329])],[(0,[z330,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z331,z6]),(0,[z1,z8,z77,z3,z232,z4,z5]),(0,[z1,z8,z127,z178,z4,z5,z6]),(0,[z1,z8,z3,z4,z332,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z333]),(0,[z1,z8,z3,z4,z5,z334,z6]),(1,[z1,z8,z4,z5,z335,z6])]],
   [[(0,[z45,z1,z3,z4,z5,z6,z35]),(0,[z45,z1,z8,z3,z12,z4,z5])],[(1,[z1,z8,z3,z4,z5,z248]),(0,[z336,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z44,z4,z5,z6]),(0,[z1,z8,z3,z153,z4,z5,z52]),(0,[z1,z337,z8,z3,z4,z5,z6]),(0,[z1,z8,z338,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z339,z5,z6])],[(0,[z1,z8,z3,z313,z4,z5,z6]),(0,[z1,z78,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z64,z76])],[(0,[z1,z8,z3,z243,z4,z5,z6]),(0,[z1,z8,z340,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z341]),(0,[z1,z8,z4,z83,z5,z342,z6])],[(0,[z99,z1,z8,z3,z4,z51,z6]),(0,[z1,z8,z3,z4,z5,z343,z6]),(0,[z1,z78,z8,z178,z4,z5,z6]),(0,[z1,z78,z178,z3,z4,z5,z6]),(0,[z1,z8,z3,z93,z4,z5,z6]),(0,[z9,z1,z8,z132,z3,z5,z6]),(0,[z344,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z345,z18,z5,z6]),(0,[z1,z8,z3,z327,z4,z5,z6]),(1,[z1,z8,z346,z3,z4,z5]),(0,[z1,z8,z3,z4,z347,z5,z6]),(0,[z1,z8,z3,z181,z4,z18,z6]),(1,[z1,z8,z82,z3,z4,z6])],[(0,[z68,z1,z8,z3,z4,z5,z240]),(0,[z1,z8,z348,z3,z4,z5,z6]),(0,[z1,z3,z349,z4,z23,z5,z6]),(0,[z1,z8,z237,z3,z4,z350,z6]),(0,[z1,z8,z4,z46,z5,z6,z71]),(0,[z1,z8,z3,z4,z5,z335,z6]),(0,[z1,z8,z3,z12,z4,z5,z76])],[(0,[z1,z8,z41,z3,z4,z5,z6]),(0,[z45,z1,z8,z3,z4,z5,z52]),(0,[z1,z8,z3,z4,z351,z5,z6])]],
   [[(0,[z1,z8,z352,z3,z4,z5,z6]),(0,[z1,z8,z70,z3,z18,z5,z6]),(1,[z1,z3,z4,z5,z50,z6]),(0,[z1,z8,z3,z4,z5,z6,z353]),(0,[z1,z8,z3,z4,z5,z111,z76]),(0,[z1,z8,z354,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z5,z6,z355])],[(0,[z250,z1,z8,z3,z4,z51,z6]),(0,[z1,z8,z3,z4,z356,z5,z6]),(0,[z1,z8,z3,z4,z5,z303,z6])],[(0,[z1,z8,z357,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z358,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z359]),(0,[z1,z8,z3,z18,z5,z286,z6]),(0,[z1,z8,z159,z3,z4,z5,z6]),(0,[z1,z8,z360,z3,z4,z5,z6])],[(0,[z361,z1,z8,z3,z4,z5,z6]),(0,[z362,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z363,z3,z4,z5,z6]),(0,[z1,z8,z79,z4,z5,z6,z71]),(0,[z1,z8,z3,z4,z5,z6,z364])],[(0,[z1,z8,z3,z365,z4,z5,z6]),(0,[z1,z366,z8,z3,z18,z5,z6]),(0,[z1,z8,z3,z18,z5,z6,z293]),(0,[z1,z8,z3,z166,z4,z5,z6]),(0,[z1,z8,z132,z3,z4,z5,z30]),(1,[z1,z8,z4,z367,z5,z6])],[(0,[z368,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z143,z3,z26,z5,z6]),(0,[z1,z8,z3,z4,z369,z5,z6]),(0,[z1,z8,z3,z4,z370,z5,z6]),(0,[z1,z8,z3,z4,z371,z5,z6])],[(0,[z372,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z373,z5,z6]),(0,[z1,z8,z3,z225,z4,z46,z5]),(0,[z1,z8,z127,z3,z4,z5,z71])],[(0,[z1,z8,z3,z4,z374,z5,z6]),(0,[z1,z8,z3,z4,z375,z5,z6]),(1,[z1,z8,z77,z3,z4,z5]),(0,[z9,z1,z8,z237,z3,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z69,z5,z6]),(0,[z1,z8,z3,z376,z4,z5,z6]),(0,[z1,z8,z3,z377,z4,z5,z6]),(0,[z109,z1,z8,z127,z3,z4,z5]),(0,[z1,z378,z8,z3,z4,z5,z6]),(0,[z95,z1,z80,z3,z4,z5,z6]),(0,[z379,z9,z1,z8,z3,z5,z6]),(1,[z1,z8,z3,z18,z5,z293])],[(1,[z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z380]),(0,[z381,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z382,z4,z5,z6]),(1,[z1,z8,z3,z4,z5,z383]),(0,[z1,z8,z3,z384,z4,z5,z6]),(0,[z1,z11,z8,z3,z4,z5,z35])],[(0,[z1,z385,z3,z4,z23,z5,z6]),(0,[z1,z8,z386,z3,z4,z5,z6]),(0,[z1,z387,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z388]),(0,[z1,z8,z389,z3,z4,z5,z6]),(0,[z1,z390,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z391]),(0,[z1,z8,z3,z225,z4,z5,z6]),(0,[z9,z1,z8,z55,z3,z5,z6]),(0,[z1,z8,z3,z181,z4,z5,z6]),(0,[z1,z8,z34,z3,z181,z4,z6])],[(0,[z1,z8,z3,z392,z4,z5,z6]),(0,[z1,z8,z3,z393,z4,z5,z6]),(0,[z1,z8,z394,z3,z4,z5,z6]),(0,[z1,z8,z178,z4,z5,z13,z6]),(0,[z1,z8,z3,z4,z395,z5,z6]),(1,[z1,z8,z264,z4,z5,z6]),(0,[z1,z8,z3,z4,z367,z5,z6])],[(0,[z1,z8,z396,z3,z4,z5,z6]),(0,[z1,z8,z397,z3,z4,z5,z6]),(0,[z320,z1,z8,z3,z10,z5,z6]),(0,[z1,z8,z3,z4,z5,z398,z6]),(0,[z1,z8,z3,z4,z5,z399,z6]),(0,[z1,z8,z3,z4,z5,z6,z400]),(0,[z239,z1,z8,z3,z4,z5,z6]),(0,[z9,z95,z1,z8,z3,z5,z6]),(1,[z401,z8,z3,z4,z5,z6]),(0,[z1,z8,z402,z3,z18,z5,z6])],[(0,[z1,z8,z118,z3,z4,z5,z6])],[(0,[z1,z8,z3,z403,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z404]),(0,[z1,z8,z3,z4,z5,z6,z405]),(0,[z1,z8,z156,z3,z4,z5,z406]),(0,[z1,z8,z3,z4,z5,z198,z6])],[(0,[z8,z3,z4,z345,z5,z51,z6]),(0,[z1,z8,z407,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z408,z5,z6]),(1,[z1,z8,z18,z5,z335,z6]),(0,[z1,z8,z402,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z409,z6]),(0,[z1,z8,z3,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z410]),(0,[z1,z8,z79,z3,z4,z13,z6]),(0,[z411,z1,z8,z3,z4,z5,z6])],[(0,[z68,z1,z8,z47,z4,z5,z6]),(0,[z68,z1,z8,z48,z4,z5,z6]),(0,[z54,z1,z8,z70,z4,z5,z6]),(0,[z1,z8,z237,z3,z4,z5,z412]),(0,[z1,z8,z3,z153,z39,z5,z6])],[(0,[z413,z1,z8,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z414,z60,z6]),(0,[z1,z3,z4,z69,z5,z60,z6]),(1,[z1,z8,z143,z26,z5,z6]),(0,[z1,z8,z156,z4,z46,z5,z6])],[(0,[z1,z415,z8,z3,z4,z5,z6]),(0,[z1,z8,z416,z3,z4,z5,z6]),(1,[z417,z1,z8,z3,z4,z6]),(0,[z1,z8,z418,z3,z4,z5,z6]),(0,[z1,z8,z419,z3,z4,z5,z6]),(0,[z1,z8,z34,z3,z4,z5,z14])],[(0,[z1,z8,z3,z4,z5,z325,z6]),(0,[z1,z8,z3,z4,z5,z420,z6]),(0,[z1,z8,z3,z4,z421,z5,z6]),(0,[z1,z11,z8,z132,z3,z4,z5]),(0,[z1,z8,z216,z3,z4,z5,z6])],[(0,[z33,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z232,z4,z5,z13,z6]),(0,[z422,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z268,z5,z51,z6]),(0,[z266,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z423]),(0,[z1,z8,z3,z4,z5,z14,z35]),(0,[z1,z8,z3,z4,z5,z6,z424]),(0,[z1,z8,z3,z4,z5,z6,z279]),(0,[z1,z8,z3,z18,z5,z335,z6])],[(0,[z1,z8,z3,z425,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z426]),(0,[z1,z8,z3,z67,z18,z5,z6]),(0,[z9,z1,z8,z3,z4,z6,z76])]],
   [[(0,[z320,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z156,z232,z4,z5,z6]),(0,[z1,z8,z427,z3,z4,z5,z6]),(0,[z1,z8,z3,z153,z4,z5,z35])],[(0,[z1,z8,z106,z3,z4,z5,z6]),(0,[z1,z8,z3,z10,z67,z5,z6]),(0,[z54,z1,z8,z4,z46,z5,z6]),(1,[z1,z8,z40,z4,z5,z6]),(0,[z9,z1,z8,z156,z3,z5,z6]),(0,[z1,z8,z3,z4,z18,z5,z293]),(0,[z1,z8,z3,z4,z428,z5,z6])],[(0,[z1,z8,z3,z4,z5,z429,z6]),(0,[z1,z8,z3,z4,z4,z5,z6]),(0,[z1,z8,z55,z4,z5,z13,z6])],[(0,[z1,z8,z3,z4,z430,z5,z6]),(0,[z431,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z432,z3,z4,z5,z6]),(0,[z105,z1,z8,z70,z4,z5,z6]),(0,[z433,z1,z8,z3,z4,z5,z6]),(0,[z109,z1,z8,z327,z4,z5,z6])],[(0,[z1,z8,z3,z434,z4,z5,z6]),(0,[z1,z8,z156,z3,z86,z5,z6])],[(0,[z435,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z156,z42,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z436,z6]),(0,[z1,z8,z3,z4,z5,z437,z6]),(0,[z37,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z132,z3,z18,z5,z6]),(0,[z1,z8,z438,z3,z4,z5,z6]),(0,[z1,z8,z439,z3,z4,z5,z6])],[(0,[z440,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z298]),(0,[z441,z1,z8,z3,z4,z5,z6]),(0,[z442,z1,z8,z3,z4,z5,z6])],[(0,[z99,z1,z8,z3,z4,z5,z6]),(0,[z54,z1,z8,z232,z4,z5,z6]),(0,[z1,z8,z443,z3,z4,z5,z6])]],
   [[(0,[z1,z3,z168,z4,z67,z5,z6]),(0,[z1,z8,z3,z444,z4,z5,z6]),(0,[z9,z1,z8,z3,z69,z5,z6]),(0,[z1,z445,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z446,z6]),(0,[z1,z8,z3,z166,z4,z18,z5])],[(0,[z1,z8,z3,z4,z5,z6,z447]),(0,[z1,z8,z3,z4,z5,z6,z448]),(0,[z1,z8,z3,z4,z5,z383,z6]),(0,[z9,z45,z1,z8,z3,z5,z6]),(0,[z1,z11,z8,z3,z18,z5,z6]),(0,[z1,z8,z237,z3,z26,z5,z6]),(1,[z1,z8,z3,z5,z292,z6]),(0,[z1,z8,z55,z3,z4,z5,z6]),(0,[z1,z8,z34,z3,z4,z5,z71]),(1,[z9,z1,z8,z3,z6,z355])],[(0,[z68,z1,z3,z168,z4,z5,z6]),(0,[z1,z8,z449,z3,z4,z5,z6]),(0,[z95,z1,z8,z3,z181,z4,z6]),(0,[z1,z8,z3,z450,z4,z5,z6]),(0,[z1,z11,z8,z55,z3,z4,z5])],[(0,[z0,z320,z8,z3,z4,z5,z6]),(0,[z1,z167,z8,z3,z18,z5,z6]),(0,[z105,z1,z8,z4,z46,z5,z6]),(1,[z320,z8,z3,z23,z5,z6]),(0,[z1,z451,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z452,z4,z5,z6]),(0,[z1,z8,z3,z453,z4,z5,z6]),(1,[z9,z95,z1,z8,z3,z6]),(0,[z1,z8,z454,z3,z4,z5,z6])],[(0,[z1,z455,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z67,z23,z5,z6]),(0,[z250,z1,z8,z3,z4,z5,z6]),(0,[z8,z3,z59,z4,z67,z5,z6]),(0,[z1,z8,z237,z3,z4,z5,z456]),(0,[z1,z8,z127,z93,z4,z5,z6]),(0,[z1,z8,z3,z4,z457,z5,z6]),(0,[z9,z1,z8,z3,z5,z13,z6])],[(0,[z320,z1,z8,z3,z23,z5,z6]),(0,[z458,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z143,z4,z5,z6,z71])],[(0,[z9,z1,z8,z2,z3,z5,z6]),(0,[z1,z8,z3,z4,z459,z5,z6]),(0,[z33,z1,z8,z3,z4,z5,z221]),(0,[z54,z1,z8,z4,z5,z14,z6]),(1,[z1,z8,z212,z4,z5,z6]),(1,[z1,z8,z237,z93,z5,z6]),(0,[z1,z8,z3,z4,z64,z5,z14]),(0,[z1,z8,z3,z4,z5,z6,z460])],[(0,[z1,z8,z3,z4,z461,z5,z6]),(0,[z462,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z463,z5,z6]),(0,[z9,z1,z8,z178,z3,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z464])]],
   [[(0,[z9,z1,z78,z8,z3,z5,z6]),(1,[z95,z1,z3,z4,z60,z6]),(1,[z1,z8,z224,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z355]),(1,[z1,z8,z4,z5,z342,z6]),(0,[z465,z1,z8,z3,z4,z5,z6])],[(0,[z0,z68,z8,z3,z4,z5,z6]),(0,[z186,z1,z8,z79,z4,z5,z6]),(0,[z105,z1,z8,z232,z4,z5,z6]),(0,[z1,z8,z3,z4,z466,z5,z6]),(0,[z9,z1,z8,z127,z3,z5,z6])],[(0,[z467,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z468,z5,z6]),(0,[z1,z8,z469,z3,z4,z5,z6]),(1,[z1,z8,z20,z4,z5,z6])],[(0,[z1,z8,z3,z4,z470,z5,z6]),(0,[z1,z8,z3,z18,z5,z60,z6]),(0,[z45,z1,z11,z3,z4,z5,z6]),(0,[z1,z8,z471,z3,z4,z5,z6]),(0,[z1,z8,z472,z3,z4,z5,z6])],[(0,[z320,z8,z3,z4,z23,z5,z6]),(0,[z1,z473,z8,z3,z4,z5,z6]),(0,[z1,z178,z3,z232,z4,z5,z6]),(0,[z1,z8,z3,z474,z4,z5,z6]),(0,[z1,z8,z475,z3,z4,z5,z6]),(0,[z1,z476,z8,z3,z4,z5,z6])],[(0,[z68,z1,z8,z3,z18,z5,z6]),(1,[z1,z8,z276,z4,z5,z6]),(1,[z1,z8,z228,z3,z4,z5]),(0,[z54,z1,z8,z3,z4,z5,z477]),(0,[z1,z478,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z479]),(0,[z9,z1,z8,z3,z93,z5,z6]),(1,[z1,z8,z79,z4,z13,z6]),(0,[z1,z8,z156,z3,z4,z13,z6]),(0,[z1,z8,z3,z83,z5,z6,z30])],[(0,[z105,z1,z8,z42,z4,z5,z6]),(0,[z109,z1,z8,z3,z4,z5,z6]),(0,[z480,z1,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z5,z60,z6]),(0,[z1,z8,z481,z3,z4,z5,z6])],[(0,[z1,z11,z8,z3,z4,z5,z111]),(0,[z1,z8,z3,z4,z5,z482,z6]),(0,[z9,z1,z8,z3,z181,z5,z6]),(0,[z1,z8,z3,z181,z4,z6,z76]),(0,[z1,z8,z483,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z342,z6]),(0,[z1,z8,z34,z3,z4,z64,z6])]],
   [[(0,[z138,z1,z8,z3,z4,z5,z6]),(0,[z105,z1,z8,z4,z5,z14,z6]),(0,[z1,z8,z3,z153,z18,z5,z6])],[(0,[z186,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z3,z4,z484,z5,z6]),(0,[z1,z8,z3,z4,z5,z485,z6]),(0,[z1,z8,z3,z4,z5,z486,z6]),(0,[z1,z8,z3,z4,z5,z6,z487]),(0,[z1,z8,z3,z488,z18,z5,z6])],[(0,[z0,z1,z211,z3,z4,z5,z6]),(0,[z1,z8,z48,z3,z4,z5,z6]),(0,[z99,z167,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z456])],[(0,[z1,z8,z3,z4,z5,z489,z6]),(0,[z1,z167,z8,z3,z4,z5,z117]),(1,[z1,z385,z3,z4,z5,z6]),(0,[z219,z1,z3,z4,z5,z51,z6]),(0,[z1,z8,z346,z3,z4,z5,z6]),(0,[z1,z8,z490,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z491,z5,z6]),(0,[z1,z8,z3,z4,z64,z5,z71]),(0,[z1,z8,z3,z4,z5,z492,z6])],[(0,[z493,z1,z8,z3,z4,z5,z6]),(0,[z9,z99,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z494,z5,z6]),(1,[z1,z8,z3,z4,z5,z279]),(0,[z1,z8,z132,z3,z4,z5,z76])],[(0,[z9,z1,z167,z8,z3,z5,z6]),(0,[z1,z8,z495,z3,z4,z5,z6]),(0,[z1,z8,z496,z3,z4,z5,z6]),(0,[z1,z80,z8,z3,z18,z5,z6]),(0,[z1,z8,z497,z3,z4,z5,z6]),(0,[z1,z8,z3,z498,z4,z5,z6])],[(0,[z1,z8,z3,z499,z4,z5,z6]),(0,[z1,z8,z143,z3,z18,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z463,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z500]),(0,[z1,z8,z127,z3,z4,z5,z6])],[(0,[z1,z385,z8,z3,z4,z5,z6]),(0,[z501,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z502,z6]),(0,[z1,z8,z503,z3,z4,z5,z6])],[(0,[z504,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z505,z6]),(0,[z1,z8,z3,z4,z506,z5,z6])],[(0,[z186,z1,z8,z143,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z507])],[(1,[z1,z8,z3,z508,z4,z5]),(0,[z1,z8,z3,z4,z5,z14,z111]),(0,[z1,z8,z3,z4,z509,z5,z6])],[(0,[z1,z8,z3,z4,z5,z510,z6]),(0,[z9,z1,z80,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z511,z5,z6]),(0,[z9,z1,z512,z8,z3,z5,z6]),(1,[z1,z8,z3,z4,z198,z6])],[(1,[z1,z8,z3,z4,z5,z485]),(0,[z1,z8,z3,z153,z4,z5,z111]),(0,[z1,z8,z143,z127,z4,z5,z6]),(0,[z513,z1,z8,z3,z4,z5,z6]),(0,[z379,z1,z8,z3,z4,z5,z6]),(0,[z1,z514,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z515,z5,z6])],[(0,[z1,z8,z3,z4,z516,z5,z6]),(1,[z186,z8,z42,z4,z5,z6]),(0,[z8,z70,z3,z42,z4,z5,z6]),(0,[z1,z8,z70,z4,z5,z13,z6]),(1,[z1,z8,z49,z3,z4,z5]),(0,[z109,z1,z8,z3,z4,z5,z221]),(0,[z1,z8,z3,z4,z5,z6,z517]),(0,[z518,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z350,z6]),(0,[z9,z1,z8,z3,z46,z5,z6]),(0,[z519,z1,z8,z3,z18,z5,z6])]],
   [[(0,[z68,z1,z167,z3,z4,z5,z6]),(0,[z1,z8,z520,z3,z4,z5,z6]),(0,[z401,z1,z8,z3,z4,z5,z6]),(0,[z401,z8,z3,z4,z5,z60,z6]),(0,[z1,z521,z8,z3,z4,z5,z6]),(0,[z522,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z523,z3,z4,z5,z6]),(0,[z1,z8,z3,z18,z5,z6,z355]),(1,[z1,z8,z3,z12,z5,z30])],[(0,[z1,z8,z3,z4,z524,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z525]),(1,[z1,z8,z3,z474,z5,z6]),(0,[z1,z11,z8,z127,z3,z4,z5])],[(0,[z1,z8,z42,z4,z5,z13,z6]),(0,[z1,z8,z3,z4,z526,z5,z6]),(0,[z250,z1,z8,z3,z463,z5,z6]),(1,[z1,z8,z126,z4,z5,z6]),(0,[z1,z8,z93,z4,z5,z13,z6]),(0,[z1,z512,z8,z3,z4,z5,z6])],[(0,[z68,z1,z2,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z527,z5,z6])],[(0,[z528,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z529,z3,z4,z5]),(0,[z1,z8,z530,z3,z4,z5,z6]),(0,[z9,z1,z19,z8,z3,z5,z6])],[(1,[z9,z1,z8,z3,z13,z6]),(0,[z1,z8,z55,z3,z153,z4,z5]),(0,[z1,z8,z3,z12,z4,z83,z5]),(0,[z531,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z70,z3,z4,z5,z6]),(0,[z1,z8,z532,z3,z4,z5,z6]),(0,[z1,z8,z533,z3,z4,z5,z6]),(0,[z1,z8,z21,z3,z4,z5,z6])],[]],
   [[(0,[z0,z8,z3,z4,z345,z5,z6]),(0,[z1,z8,z44,z4,z5,z6,z111]),(0,[z1,z8,z3,z4,z69,z5,z6]),(0,[z1,z8,z3,z4,z5,z534,z6]),(0,[z1,z8,z3,z4,z535,z5,z6]),(0,[z220,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z536]),(0,[z1,z8,z3,z537,z4,z5,z6])],[(0,[z1,z78,z8,z70,z4,z5,z6]),(0,[z17,z1,z211,z3,z4,z5,z6]),(0,[z1,z211,z8,z3,z67,z5,z6]),(0,[z1,z8,z3,z538,z4,z5,z6]),(0,[z1,z8,z3,z126,z4,z5,z6])],[(0,[z1,z8,z3,z4,z539,z5,z6]),(0,[z1,z8,z3,z4,z5,z540,z6]),(0,[z1,z8,z313,z4,z23,z5,z6]),(0,[z1,z8,z276,z4,z5,z51,z6]),(1,[z33,z8,z3,z4,z5,z52]),(0,[z1,z8,z3,z4,z541,z5,z6]),(0,[z542,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z159,z18,z5,z6]),(0,[z1,z366,z8,z3,z4,z5,z6])],[(0,[z1,z8,z204,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z543,z6]),(0,[z544,z9,z1,z8,z3,z5,z6])],[(0,[z234,z1,z8,z3,z5,z51,z6]),(0,[z1,z8,z4,z5,z155,z6,z111]),(0,[z1,z256,z8,z3,z4,z5,z6]),(0,[z1,z8,z545,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z221,z6,z35]),(0,[z1,z8,z3,z4,z5,z13,z6]),(0,[z9,z1,z8,z3,z5,z14,z6])],[(0,[z1,z8,z3,z546,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z547]),(0,[z1,z8,z3,z4,z5,z221,z71]),(0,[z1,z8,z127,z3,z4,z5,z76]),(0,[z548,z1,z8,z3,z4,z5,z6])],[(0,[z33,z1,z8,z3,z12,z4,z5]),(0,[z1,z8,z549,z3,z4,z5,z6]),(0,[z45,z1,z8,z34,z3,z4,z5]),(0,[z1,z8,z202,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z5,z293]),(1,[z1,z8,z97,z4,z5,z6]),(0,[z1,z8,z34,z3,z153,z4,z6])],[(0,[z550,z1,z8,z3,z4,z5,z6]),(0,[z1,z551,z8,z3,z4,z5,z6]),(0,[z1,z8,z552,z3,z4,z5,z6]),(0,[z1,z8,z3,z553,z4,z5,z6]),(0,[z1,z8,z174,z3,z4,z67,z5])]],
   [[(0,[z1,z8,z49,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z554,z6]),(0,[z555,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z34,z3,z18,z5,z6]),(0,[z1,z8,z3,z12,z153,z4,z5]),(0,[z1,z8,z3,z323,z5,z6,z76])],[(0,[z556,z1,z8,z3,z4,z5,z6]),(0,[z557,z1,z8,z3,z4,z5,z6]),(0,[z558,z1,z8,z3,z4,z5,z6]),(0,[z1,z78,z8,z4,z46,z5,z6]),(0,[z1,z80,z8,z3,z259,z5,z6]),(0,[z1,z8,z559,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z560])],[(0,[z1,z211,z3,z4,z67,z5,z6]),(1,[z17,z1,z3,z168,z5,z6]),(0,[z1,z8,z3,z26,z18,z5,z6]),(0,[z1,z8,z34,z3,z4,z5,z6])],[(0,[z561,z1,z8,z3,z4,z5,z6]),(1,[z114,z1,z8,z3,z4,z6]),(0,[z99,z1,z8,z3,z4,z5,z485]),(0,[z95,z1,z8,z3,z4,z5,z311])],[(0,[z1,z8,z3,z4,z5,z6,z477]),(0,[z1,z8,z93,z4,z26,z5,z6]),(0,[z1,z8,z3,z4,z328,z5,z6])],[(0,[z1,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z60,z6]),(0,[z45,z1,z8,z127,z3,z4,z5]),(0,[z1,z8,z3,z4,z5,z35,z71]),(0,[z562,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z166,z18,z5])],[(0,[z1,z8,z563,z3,z4,z5,z6]),(0,[z1,z78,z8,z232,z4,z5,z6]),(0,[z9,z1,z8,z3,z5,z221,z6]),(0,[z1,z8,z564,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z565])]],
   [[(1,[z1,z8,z118,z3,z4,z5]),(0,[z566,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z79,z3,z18,z5,z6]),(0,[z9,z1,z8,z34,z3,z4,z6])],[(0,[z567,z1,z8,z3,z4,z5,z6])],[(0,[z0,z8,z2,z3,z4,z5,z6]),(1,[z1,z8,z348,z4,z5,z6]),(0,[z17,z1,z8,z3,z67,z5,z6]),(0,[z1,z8,z3,z4,z104,z5,z6]),(0,[z1,z8,z3,z12,z5,z6,z30])],[(0,[z1,z8,z3,z339,z18,z5,z6])],[(0,[z186,z1,z8,z55,z4,z5,z6]),(0,[z1,z568,z8,z3,z4,z5,z6]),(0,[z569,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z264,z4,z5,z6,z35]),(0,[z1,z8,z3,z570,z4,z5,z6]),(0,[z571,z1,z8,z3,z4,z5,z6])],[(0,[z105,z186,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z572,z5,z6]),(0,[z33,z1,z8,z3,z4,z64,z5]),(0,[z1,z8,z3,z4,z573,z5,z6]),(1,[z9,z1,z80,z8,z3,z6]),(0,[z1,z8,z574,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z249])],[(0,[z167,z8,z3,z4,z345,z5,z6]),(0,[z320,z1,z8,z3,z4,z5,z6]),(0,[z1,z78,z8,z4,z5,z14,z6]),(0,[z1,z8,z3,z4,z575,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z576]),(1,[z1,z8,z472,z4,z5,z6])],[(0,[z1,z8,z3,z4,z577,z5,z6]),(0,[z1,z8,z143,z237,z4,z5,z6]),(0,[z1,z8,z79,z127,z4,z5,z6])]],
   [[(0,[z1,z578,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z579,z5,z6]),(0,[z45,z1,z8,z3,z4,z5,z35]),(1,[z1,z8,z74,z4,z5,z6])],[(0,[z99,z250,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z57,z5,z6]),(0,[z9,z250,z1,z8,z3,z5,z6]),(0,[z54,z1,z3,z232,z4,z5,z6])],[(0,[z0,z8,z3,z10,z4,z5,z6]),(0,[z68,z1,z8,z3,z4,z5,z248]),(0,[z186,z1,z8,z93,z4,z5,z6]),(1,[z1,z3,z349,z4,z5,z6]),(0,[z9,z1,z8,z3,z345,z5,z6]),(0,[z1,z8,z580,z3,z4,z5,z6]),(0,[z1,z8,z132,z3,z4,z5,z6])],[(0,[z1,z8,z581,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z5,z6,z35]),(0,[z1,z582,z8,z3,z4,z5,z6]),(0,[z1,z8,z156,z93,z4,z5,z6]),(0,[z1,z8,z3,z18,z5,z13,z6])],[(1,[z1,z8,z3,z4,z5,z182]),(0,[z583,z1,z8,z3,z4,z5,z6]),(0,[z99,z1,z8,z3,z4,z345,z6]),(0,[z1,z8,z3,z4,z5,z52,z71]),(0,[z9,z1,z8,z3,z67,z5,z6])],[(0,[z1,z8,z3,z584,z4,z5,z6]),(0,[z1,z8,z3,z4,z585,z5,z6])],[(0,[z54,z1,z8,z42,z4,z5,z6]),(0,[z586,z1,z8,z3,z4,z5,z6]),(0,[z109,z1,z8,z3,z12,z4,z5]),(0,[z1,z11,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z46,z5,z6])]],
   [[(0,[z9,z75,z1,z8,z3,z5,z6]),(1,[z9,z250,z1,z8,z3,z6]),(0,[z1,z8,z3,z4,z5,z6,z587]),(0,[z1,z8,z588,z3,z4,z5,z6]),(0,[z95,z1,z8,z3,z18,z5,z6]),(0,[z91,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z34,z3,z4,z5,z76]),(0,[z1,z8,z3,z74,z4,z5,z6])],[(0,[z1,z167,z8,z3,z4,z5,z6]),(0,[z589,z1,z8,z3,z4,z5,z6]),(0,[z9,z27,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z590])],[(0,[z1,z8,z3,z591,z4,z5,z6]),(0,[z1,z8,z3,z349,z4,z5,z6]),(0,[z250,z1,z8,z3,z4,z345,z6]),(0,[z1,z8,z3,z232,z18,z5,z6])],[(0,[z1,z8,z42,z4,z5,z6,z71]),(0,[z95,z1,z8,z3,z4,z5,z383]),(0,[z1,z8,z93,z4,z5,z6,z71]),(0,[z15,z9,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z323,z4,z5,z6])],[(1,[z109,z8,z3,z4,z5,z111]),(0,[z45,z1,z8,z132,z3,z4,z5]),(0,[z1,z11,z8,z3,z4,z64,z5]),(0,[z1,z592,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z83,z5,z6]),(0,[z1,z8,z593,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z594,z6]),(0,[z1,z8,z3,z168,z10,z5,z6]),(0,[z1,z8,z3,z4,z595,z5,z6]),(0,[z1,z596,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z100,z6]),(0,[z1,z8,z3,z232,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z412,z6]),(0,[z1,z8,z3,z4,z597,z5,z6])],[(0,[z317,z8,z3,z4,z67,z5,z6]),(0,[z1,z8,z3,z4,z104,z5,z60]),(1,[z1,z8,z3,z4,z350,z6]),(0,[z1,z8,z237,z3,z4,z222,z6])],[(0,[z1,z8,z3,z42,z18,z5,z6]),(0,[z9,z1,z8,z3,z5,z52,z6]),(1,[z8,z3,z4,z5,z414,z6]),(0,[z598,z1,z8,z3,z4,z5,z6]),(0,[z599,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z132,z3,z83,z5])]],
   [[(0,[z167,z8,z2,z3,z4,z5,z6]),(0,[z1,z8,z600,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z601,z6]),(1,[z1,z8,z3,z444,z4,z5]),(0,[z1,z8,z3,z4,z602,z5,z6]),(0,[z1,z8,z3,z62,z5,z60,z6]),(0,[z1,z603,z8,z3,z4,z5,z6])],[(0,[z604,z1,z8,z3,z4,z5,z6]),(0,[z320,z167,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z605,z5,z6]),(0,[z1,z8,z3,z4,z5,z606,z6]),(0,[z1,z8,z235,z4,z67,z5,z6]),(0,[z1,z8,z4,z229,z5,z60,z6]),(0,[z1,z80,z8,z3,z474,z5,z6]),(0,[z1,z8,z3,z4,z607,z5,z6]),(0,[z1,z8,z143,z156,z4,z5,z6]),(0,[z1,z8,z79,z3,z4,z46,z6])],[(0,[z9,z320,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z608,z5,z6]),(0,[z1,z8,z609,z3,z4,z5,z6])],[(0,[z68,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z610,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z611]),(0,[z1,z8,z3,z612,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z613,z6]),(0,[z1,z8,z3,z4,z614,z5,z6]),(0,[z1,z8,z615,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z153,z5,z6]),(0,[z1,z8,z3,z206,z18,z5,z6])],[(0,[z9,z1,z8,z70,z3,z5,z6]),(0,[z1,z8,z3,z4,z5,z51,z6]),(1,[z1,z8,z3,z4,z5,z477]),(0,[z54,z1,z8,z79,z4,z5,z6]),(0,[z1,z8,z3,z616,z4,z5,z6]),(0,[z617,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z14,z6])],[(0,[z1,z8,z3,z4,z5,z618,z6]),(0,[z1,z8,z156,z3,z18,z5,z6])],[(0,[z109,z1,z8,z3,z4,z64,z5]),(0,[z1,z8,z3,z83,z18,z5,z6]),(0,[z1,z8,z3,z153,z4,z5,z6])],[(0,[z1,z167,z8,z348,z4,z5,z6]),(0,[z186,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z178,z4,z5,z6,z71]),(0,[z1,z8,z3,z619,z4,z5,z6]),(0,[z1,z8,z620,z3,z4,z5,z6])]],
   [[(0,[z9,z68,z1,z8,z3,z5,z6]),(0,[z75,z8,z3,z10,z4,z5,z6]),(0,[z250,z1,z8,z3,z572,z5,z6]),(0,[z621,z1,z8,z3,z4,z5,z6]),(0,[z1,z11,z8,z3,z4,z5,z221]),(0,[z1,z8,z3,z4,z622,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z623])],[(0,[z167,z8,z3,z10,z4,z5,z6]),(0,[z186,z1,z8,z178,z4,z5,z6]),(0,[z1,z624,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z625]),(0,[z1,z8,z3,z4,z488,z5,z6]),(0,[z1,z8,z3,z168,z18,z5,z6]),(0,[z1,z8,z3,z4,z5,z414,z6]),(0,[z45,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z3,z4,z626,z5,z6]),(0,[z1,z8,z82,z3,z4,z5,z6]),(0,[z1,z8,z3,z5,z303,z6,z76])],[(0,[z1,z8,z3,z4,z627,z5,z6]),(0,[z1,z8,z156,z178,z4,z5,z6]),(0,[z45,z1,z8,z55,z3,z4,z5]),(0,[z9,z1,z8,z3,z26,z5,z6])],[(0,[z1,z8,z3,z4,z628,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z629]),(0,[z1,z8,z3,z4,z64,z5,z76])],[(0,[z1,z8,z3,z4,z5,z6,z630]),(0,[z631,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z632,z6]),(1,[z317,z8,z3,z4,z5,z6]),(0,[z1,z80,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z181,z4,z13,z6]),(1,[z1,z8,z3,z4,z5,z249])],[(1,[z1,z8,z4,z633,z5,z6]),(0,[z1,z8,z634,z3,z4,z5,z6]),(0,[z635,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z636,z6]),(0,[z1,z8,z143,z3,z4,z5,z6]),(1,[z1,z8,z574,z3,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z637]),(0,[z105,z1,z8,z79,z4,z5,z6]),(0,[z8,z3,z4,z5,z52,z6,z111]),(0,[z1,z8,z346,z3,z232,z4,z5]),(0,[z1,z8,z638,z3,z4,z5,z6])],[(0,[z0,z1,z3,z168,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z221,z6]),(0,[z1,z8,z3,z639,z4,z5,z6])]],
   [[(1,[z1,z8,z3,z4,z5,z298]),(0,[z1,z8,z3,z640,z4,z5,z6]),(0,[z99,z8,z3,z4,z5,z51,z6]),(0,[z1,z8,z641,z3,z4,z5,z6])],[(0,[z544,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z57,z5,z51]),(0,[z54,z1,z78,z3,z4,z5,z6]),(0,[z1,z8,z232,z4,z5,z6,z71]),(1,[z1,z8,z3,z4,z5,z412]),(0,[z9,z1,z8,z3,z64,z5,z6]),(0,[z1,z8,z3,z4,z642,z5,z6])],[],[(0,[z1,z643,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z644,z6]),(0,[z645,z1,z8,z3,z4,z5,z6]),(1,[z9,z1,z8,z3,z18,z6]),(0,[z9,z1,z8,z3,z4,z6,z355]),(0,[z1,z8,z4,z18,z5,z335,z6]),(0,[z1,z8,z3,z646,z4,z5,z6]),(0,[z1,z8,z647,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z633,z5,z6]),(0,[z1,z648,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z649]),(0,[z1,z8,z3,z4,z650,z5,z6])],[(0,[z1,z8,z3,z508,z4,z5,z6]),(0,[z519,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z14,z221]),(0,[z1,z8,z237,z93,z4,z5,z6])],[(0,[z68,z167,z8,z3,z4,z5,z6]),(0,[z105,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z3,z168,z23,z5,z6]),(0,[z54,z1,z8,z143,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z651,z6]),(0,[z9,z95,z1,z8,z3,z4,z6]),(1,[z1,z11,z3,z4,z5,z221]),(0,[z1,z8,z55,z4,z5,z6,z71]),(0,[z1,z8,z3,z4,z652,z5,z6])],[(0,[z1,z8,z127,z70,z4,z5,z6]),(0,[z45,z1,z8,z3,z4,z5,z111]),(0,[z1,z8,z3,z153,z4,z5,z221]),(0,[z1,z8,z3,z653,z4,z5,z6]),(1,[z1,z8,z3,z328,z5,z6]),(0,[z1,z8,z132,z3,z153,z4,z5])]],
   [[(1,[z1,z8,z3,z4,z5,z325]),(0,[z109,z1,z8,z43,z4,z5,z6]),(0,[z1,z256,z8,z3,z5,z60,z6]),(0,[z9,z1,z8,z3,z12,z5,z6])],[(0,[z1,z654,z8,z3,z4,z5,z6]),(0,[z1,z8,z529,z3,z4,z5,z6]),(0,[z1,z8,z3,z655,z4,z5,z6]),(0,[z1,z8,z656,z3,z4,z5,z6])],[(0,[z0,z1,z8,z3,z176,z5,z6]),(0,[z0,z1,z8,z3,z18,z5,z6]),(0,[z657,z1,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z5,z6,z111]),(0,[z417,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z127,z4,z5,z14])],[(0,[z658,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z345,z5,z6]),(0,[z1,z8,z659,z3,z4,z5,z6]),(1,[z54,z1,z232,z4,z5,z6]),(0,[z1,z8,z660,z3,z4,z5,z6]),(0,[z1,z8,z661,z3,z4,z5,z6]),(0,[z1,z8,z662,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z30]),(0,[z1,z8,z3,z4,z64,z6,z76])],[(0,[z1,z8,z3,z18,z5,z51,z6]),(0,[z1,z8,z3,z4,z5,z6,z35]),(0,[z1,z8,z3,z4,z5,z6,z663]),(0,[z1,z8,z3,z18,z5,z14,z6]),(0,[z1,z664,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z665,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z666,z6])],[(0,[z1,z8,z3,z4,z67,z5,z6]),(0,[z1,z8,z3,z175,z4,z5,z6]),(0,[z1,z8,z3,z667,z4,z5,z6])],[(0,[z9,z54,z1,z8,z3,z5,z6]),(0,[z668,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z669,z6]),(0,[z1,z8,z156,z3,z4,z46,z6])],[(0,[z670,z1,z8,z3,z4,z5,z6]),(0,[z1,z671,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z672,z5,z6]),(0,[z9,z1,z8,z3,z5,z51,z6]),(0,[z1,z8,z3,z4,z5,z673,z6]),(0,[z417,z1,z8,z3,z4,z67,z6]),(0,[z674,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z574,z3,z5,z13,z6]),(0,[z1,z8,z3,z86,z4,z5,z6]),(0,[z1,z8,z127,z4,z46,z5,z6])]],
   [[(0,[z105,z1,z8,z143,z4,z5,z6]),(0,[z1,z8,z3,z572,z4,z5,z6]),(0,[z1,z211,z8,z3,z18,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z311]),(0,[z9,z1,z8,z3,z5,z6,z71]),(1,[z1,z8,z159,z4,z5,z6])],[(0,[z1,z8,z3,z444,z4,z67,z5]),(1,[z1,z8,z315,z4,z5,z6]),(0,[z1,z8,z3,z69,z18,z5,z6]),(0,[z1,z675,z8,z3,z4,z5,z6]),(0,[z1,z8,z472,z153,z4,z5,z6])],[(1,[z250,z8,z3,z4,z345,z6]),(0,[z676,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z677,z5,z6]),(0,[z1,z8,z79,z156,z4,z5,z6]),(0,[z1,z8,z4,z46,z5,z13,z6]),(0,[z9,z1,z8,z3,z5,z6,z152]),(0,[z678,z1,z8,z3,z18,z5,z6])],[(0,[z75,z1,z8,z3,z10,z5,z6]),(0,[z679,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z680,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z681,z6]),(0,[z1,z8,z3,z173,z4,z5,z6]),(0,[z682,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z221,z76]),(1,[z1,z8,z3,z4,z5,z456]),(0,[z1,z8,z3,z470,z18,z5,z6]),(0,[z1,z8,z3,z4,z83,z5,z6])],[(0,[z1,z8,z127,z232,z4,z5,z6]),(0,[z1,z683,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z553,z4,z6]),(0,[z1,z8,z3,z4,z5,z406,z6]),(0,[z684,z1,z8,z3,z4,z5,z6]),(0,[z678,z1,z8,z3,z4,z5,z6])],[(0,[z105,z9,z1,z8,z3,z5,z6]),(0,[z17,z1,z3,z168,z4,z5,z6]),(0,[z1,z8,z237,z3,z18,z5,z6])],[(0,[z685,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z52,z6]),(0,[z1,z8,z3,z553,z4,z67,z6]),(0,[z1,z8,z3,z18,z5,z221,z6])]],
   [[(0,[z1,z8,z3,z686,z4,z5,z6]),(0,[z33,z1,z8,z3,z4,z5,z52]),(0,[z1,z8,z3,z687,z4,z5,z6]),(0,[z1,z8,z3,z315,z4,z5,z6]),(1,[z1,z8,z3,z62,z5,z6]),(0,[z1,z8,z3,z4,z688,z5,z6]),(0,[z1,z8,z34,z97,z4,z5,z6]),(0,[z1,z8,z3,z689,z4,z5,z6])],[(0,[z1,z8,z690,z3,z4,z5,z6]),(0,[z1,z8,z3,z508,z4,z23,z5]),(1,[z219,z1,z3,z4,z5,z6]),(0,[z33,z8,z3,z4,z5,z52,z6]),(0,[z1,z8,z691,z3,z4,z5,z6]),(0,[z1,z8,z237,z3,z4,z5,z6]),(0,[z1,z8,z692,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z693,z6])],[(0,[z0,z9,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z694,z5,z6]),(0,[z1,z8,z2,z3,z18,z5,z6]),(0,[z1,z8,z127,z42,z4,z5,z6]),(0,[z1,z8,z3,z4,z695,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z696]),(0,[z1,z8,z697,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z232,z5,z6]),(0,[z1,z698,z8,z3,z4,z5,z6]),(0,[z1,z8,z132,z3,z83,z5,z6])],[(0,[z1,z699,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z173,z4,z6]),(0,[z1,z8,z3,z181,z4,z6,z355]),(0,[z1,z8,z3,z153,z4,z6,z76])],[(0,[z250,z8,z3,z4,z345,z5,z6]),(0,[z1,z8,z700,z3,z4,z5,z6]),(0,[z1,z8,z127,z4,z5,z14,z6]),(0,[z1,z8,z153,z4,z367,z5,z6])],[(0,[z0,z1,z167,z3,z4,z5,z6]),(0,[z1,z8,z529,z3,z4,z5,z60]),(0,[z1,z8,z3,z4,z5,z35,z76]),(0,[z1,z8,z3,z701,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z702,z6]),(0,[z114,z1,z8,z3,z4,z23,z6]),(0,[z1,z8,z3,z4,z703,z5,z6]),(0,[z1,z8,z79,z3,z4,z5,z6]),(0,[z1,z8,z55,z3,z4,z5,z14]),(0,[z1,z8,z3,z704,z4,z5,z6])],[(0,[z0,z1,z8,z3,z243,z5,z6]),(0,[z1,z78,z8,z42,z4,z5,z6]),(0,[z1,z8,z705,z3,z4,z5,z6]),(0,[z75,z1,z8,z3,z18,z5,z6]),(0,[z1,z8,z4,z633,z5,z51,z6]),(0,[z1,z8,z706,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z5,z406]),(0,[z1,z8,z127,z3,z153,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z8,z3,z707,z5,z6]),(0,[z1,z8,z3,z4,z708,z6]),(0,[z1,z8,z4,z5,z709,z6]),(0,[z1,z8,z710,z4,z5,z6]),(0,[z1,z8,z3,z711,z5,z6]),(0,[z1,z8,z712,z4,z5,z6]),(0,[z1,z8,z55,z4,z5,z71]),(0,[z9,z1,z8,z159,z18,z6])],[(0,[z1,z8,z3,z4,z5,z713]),(0,[z219,z1,z228,z3,z4,z5])],[(0,[z9,z1,z8,z235,z5,z6]),(0,[z1,z8,z229,z18,z5,z6])],[(0,[z1,z8,z3,z714,z5,z6]),(0,[z1,z8,z3,z4,z5,z249]),(0,[z9,z1,z715,z3,z5,z6])],[(0,[z9,z1,z8,z305,z3,z6])],[(0,[z1,z8,z3,z716,z5,z6]),(0,[z1,z8,z3,z4,z5,z717]),(0,[z1,z8,z132,z3,z166,z5])],[(0,[z1,z8,z3,z4,z5,z718]),(1,[z1,z719,z4,z5,z6]),(0,[z1,z8,z174,z3,z4,z5])],[(0,[z99,z8,z3,z4,z51,z107])],[(0,[z467,z9,z1,z8,z3,z6]),(0,[z1,z8,z3,z720,z5,z6]),(0,[z9,z1,z8,z3,z166,z5])],[(0,[z385,z3,z10,z4,z5,z6]),(0,[z8,z66,z59,z4,z5,z6]),(0,[z45,z1,z224,z4,z5,z35]),(0,[z1,z8,z156,z225,z4,z5]),(0,[z9,z1,z8,z3,z225,z5]),(0,[z9,z1,z8,z3,z5,z721])],[(0,[z722,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z723,z5]),(0,[z401,z8,z3,z18,z5,z6]),(0,[z1,z8,z724,z3,z4,z5]),(0,[z1,z8,z21,z3,z6,z76])],[(0,[z1,z3,z4,z725,z5,z6]),(0,[z1,z8,z70,z4,z5,z279]),(0,[z417,z1,z8,z3,z23,z6]),(0,[z75,z8,z3,z716,z5,z6]),(0,[z1,z8,z204,z18,z5,z6]),(0,[z1,z8,z3,z726,z5,z6]),(0,[z1,z256,z8,z3,z104,z5])],[(0,[z1,z8,z727,z3,z4,z5]),(0,[z1,z8,z728,z3,z4,z5]),(0,[z109,z8,z3,z4,z5,z404]),(0,[z1,z8,z729,z4,z5,z6]),(0,[z1,z8,z730,z4,z5,z6]),(0,[z9,z1,z8,z3,z511,z6]),(0,[z1,z8,z731,z3,z4,z5])],[(0,[z1,z8,z732,z3,z4,z5]),(0,[z1,z8,z200,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z733]),(0,[z9,z1,z8,z3,z6,z223])],[(0,[z9,z99,z167,z8,z3,z6]),(0,[z1,z8,z79,z4,z282,z6]),(0,[z1,z8,z734,z4,z5,z6]),(0,[z1,z78,z178,z4,z5,z6])],[(0,[z1,z11,z8,z44,z4,z5]),(0,[z8,z3,z4,z5,z6,z735]),(0,[z9,z1,z8,z46,z6,z71])]],
   [[(0,[z9,z1,z8,z3,z6,z311]),(0,[z8,z3,z62,z5,z414,z6])],[(0,[z9,z1,z78,z8,z46,z6]),(0,[z1,z8,z3,z4,z5,z736]),(0,[z1,z8,z3,z4,z5,z737])],[(0,[z1,z738,z3,z4,z5,z6]),(0,[z219,z99,z3,z4,z51,z6])],[(0,[z0,z296,z3,z4,z5,z6]),(0,[z586,z9,z1,z8,z3,z6]),(0,[z1,z8,z3,z739,z5,z6]),(0,[z1,z8,z3,z4,z740,z6]),(0,[z1,z8,z4,z46,z5,z279]),(0,[z741,z1,z8,z3,z4,z5])],[(0,[z9,z1,z8,z3,z681,z6]),(0,[z1,z8,z3,z18,z5,z117]),(0,[z1,z11,z523,z3,z4,z5]),(0,[z9,z1,z742,z8,z5,z6])],[(0,[z320,z8,z3,z716,z5,z6]),(0,[z109,z1,z8,z264,z4,z5]),(0,[z1,z8,z235,z18,z5,z6]),(0,[z1,z8,z225,z4,z5,z71]),(0,[z1,z8,z3,z4,z743,z5])],[(0,[z9,z744,z1,z8,z3,z6]),(0,[z95,z1,z529,z3,z4,z60]),(0,[z1,z8,z3,z5,z745,z6])],[(0,[z9,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z746,z5,z6]),(0,[z9,z1,z8,z3,z5,z383])],[(0,[z1,z78,z8,z225,z4,z5]),(0,[z8,z747,z3,z4,z5,z6])],[(0,[z1,z8,z3,z748,z5,z6]),(0,[z250,z8,z3,z4,z345,z6]),(0,[z9,z1,z8,z315,z5,z6]),(0,[z9,z1,z8,z55,z5,z71]),(0,[z9,z1,z8,z3,z693,z6]),(0,[z1,z8,z159,z4,z5,z293]),(0,[z1,z8,z3,z303,z198,z6])],[(0,[z114,z1,z8,z3,z168,z6]),(0,[z9,z1,z451,z8,z3,z6]),(0,[z94,z9,z1,z8,z3,z6]),(0,[z401,z8,z4,z229,z5,z6]),(0,[z1,z8,z4,z749,z5,z6]),(0,[z9,z1,z8,z750,z5,z6])],[(1,[z9,z1,z8,z3,z311])],[(0,[z1,z8,z93,z148,z5,z6]),(0,[z1,z8,z4,z5,z14,z477]),(0,[z1,z8,z3,z4,z751,z6])],[(0,[z1,z8,z3,z752,z5,z6]),(0,[z9,z99,z250,z8,z3,z6]),(0,[z9,z1,z8,z3,z35,z76]),(0,[z1,z8,z3,z18,z5,z753])],[(0,[z105,z8,z70,z18,z5,z6]),(0,[z1,z8,z754,z4,z5,z6])],[(0,[z1,z8,z4,z755,z5,z6]),(0,[z1,z385,z106,z4,z5,z6]),(0,[z1,z8,z706,z4,z5,z71]),(0,[z9,z1,z80,z3,z69,z6]),(0,[z9,z1,z8,z3,z5,z756])]],
   [[(0,[z1,z8,z3,z4,z757,z6]),(0,[z1,z88,z178,z4,z5,z6]),(0,[z1,z8,z34,z3,z4,z436]),(0,[z1,z8,z55,z4,z688,z5])],[(0,[z1,z8,z232,z4,z5,z298])],[(0,[z1,z8,z758,z3,z5,z6]),(0,[z1,z8,z3,z4,z5,z759]),(0,[z1,z8,z3,z173,z4,z6]),(0,[z317,z211,z3,z4,z5,z6])],[(0,[z114,z1,z8,z3,z67,z6]),(0,[z1,z228,z3,z4,z5,z50]),(0,[z1,z211,z3,z760,z5,z6]),(0,[z9,z1,z8,z3,z6,z28]),(0,[z9,z1,z8,z34,z3,z76])],[(0,[z1,z8,z761,z3,z4,z5]),(0,[z1,z8,z127,z4,z5,z307]),(0,[z379,z1,z8,z3,z5,z207]),(0,[z1,z8,z4,z5,z6,z762])],[(0,[z1,z8,z127,z619,z4,z5]),(0,[z1,z8,z3,z351,z18,z6])],[(0,[z1,z8,z42,z4,z5,z298]),(0,[z1,z8,z763,z3,z4,z5]),(0,[z1,z8,z156,z4,z506,z6]),(0,[z1,z8,z3,z4,z5,z764]),(0,[z1,z8,z265,z4,z5,z14]),(0,[z9,z1,z8,z34,z74,z6]),(0,[z1,z8,z765,z4,z5,z6])],[(0,[z9,z1,z8,z3,z200,z6]),(0,[z1,z8,z766,z4,z5,z6])],[(0,[z767,z1,z8,z3,z4,z6]),(0,[z1,z8,z4,z5,z14,z298]),(0,[z256,z8,z3,z5,z414,z6])],[(0,[z1,z8,z143,z5,z292,z6]),(0,[z1,z8,z127,z4,z367,z5])],[(0,[z1,z8,z4,z5,z768,z6]),(0,[z9,z1,z8,z427,z3,z6]),(0,[z1,z8,z3,z4,z350,z412]),(0,[z1,z8,z3,z323,z64,z76])],[(0,[z1,z8,z4,z5,z769,z6])],[],[(0,[z1,z8,z3,z4,z770,z6])],[(0,[z1,z8,z48,z4,z5,z6]),(0,[z1,z8,z3,z57,z268,z5]),(0,[z1,z8,z3,z4,z771,z6])],[(0,[z1,z8,z4,z772,z5,z6]),(0,[z99,z19,z8,z3,z4,z6]),(0,[z1,z8,z66,z18,z5,z6]),(0,[z1,z8,z40,z62,z5,z6]),(0,[z1,z8,z773,z3,z4,z5]),(0,[z1,z8,z4,z5,z774,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z775]),(0,[z1,z8,z633,z268,z5,z6]),(0,[z1,z8,z776,z4,z5,z6]),(1,[z1,z8,z4,z777,z6]),(0,[z9,z1,z8,z55,z3,z76]),(0,[z9,z1,z778,z3,z5,z6]),(0,[z1,z779,z8,z4,z5,z6]),(0,[z1,z8,z3,z12,z5,z303])],[(0,[z1,z385,z3,z176,z5,z6]),(0,[z1,z8,z3,z4,z780,z6]),(0,[z1,z8,z305,z4,z13,z6]),(0,[z9,z1,z8,z264,z5,z6]),(0,[z1,z8,z781,z3,z5,z6])],[(0,[z54,z1,z8,z41,z4,z5]),(0,[z1,z78,z498,z4,z5,z6]),(0,[z1,z366,z3,z488,z5,z6]),(0,[z1,z8,z3,z4,z650,z76])],[(0,[z8,z782,z3,z4,z5,z6]),(0,[z1,z8,z783,z4,z5,z6]),(0,[z1,z8,z3,z784,z5,z6]),(0,[z1,z8,z3,z4,z5,z785])],[(0,[z9,z33,z8,z3,z5,z52]),(0,[z9,z1,z8,z3,z334,z6]),(0,[z1,z8,z3,z5,z303,z6])],[(0,[z1,z8,z786,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z311]),(0,[z95,z1,z4,z229,z60,z6]),(1,[z1,z8,z4,z5,z787])],[(0,[z1,z8,z327,z18,z5,z6]),(0,[z54,z1,z8,z346,z4,z5]),(0,[z1,z8,z788,z4,z5,z6]),(0,[z1,z8,z4,z5,z789,z6]),(0,[z1,z8,z3,z4,z104,z5])],[(0,[z1,z8,z143,z524,z5,z6]),(0,[z1,z8,z41,z3,z4,z5]),(0,[z1,z8,z790,z4,z5,z6]),(0,[z1,z8,z791,z4,z5,z6])],[(0,[z1,z8,z792,z4,z5,z6]),(0,[z1,z8,z3,z793,z4,z5]),(0,[z9,z1,z8,z3,z626,z6]),(0,[z519,z1,z3,z5,z177,z6])],[(0,[z794,z1,z8,z3,z5,z6]),(0,[z1,z8,z4,z5,z795,z6]),(0,[z1,z8,z44,z18,z5,z6]),(0,[z1,z8,z3,z4,z5,z100]),(0,[z9,z1,z8,z3,z597,z6]),(0,[z9,z1,z8,z3,z12,z76])],[(0,[z1,z8,z3,z4,z5,z796]),(0,[z1,z8,z3,z797,z5,z6]),(0,[z96,z9,z1,z8,z3,z76])],[(0,[z1,z8,z3,z5,z798,z6]),(0,[z1,z8,z3,z4,z799,z6])],[(0,[z186,z8,z42,z18,z5,z6]),(0,[z114,z320,z8,z3,z23,z6]),(0,[z1,z8,z3,z4,z5,z800]),(0,[z1,z8,z801,z4,z5,z6]),(0,[z1,z8,z3,z4,z350,z456]),(0,[z1,z8,z3,z4,z5,z802])],[(0,[z1,z8,z3,z803,z5,z6]),(0,[z1,z8,z804,z4,z5,z6]),(0,[z1,z8,z3,z4,z64,z76])],[(0,[z1,z8,z3,z805,z5,z6]),(0,[z1,z8,z3,z4,z158,z76]),(0,[z1,z3,z760,z4,z5,z6]),(0,[z1,z8,z237,z93,z222,z6]),(0,[z1,z8,z4,z5,z14,z787])]],
   [[],[(0,[z186,z8,z118,z42,z4,z5]),(0,[z9,z1,z8,z70,z13,z6]),(0,[z1,z806,z3,z4,z5,z6]),(0,[z9,z114,z1,z8,z3,z6]),(0,[z9,z433,z1,z8,z3,z6]),(0,[z1,z8,z807,z3,z4,z5]),(0,[z1,z808,z8,z4,z5,z6])],[(0,[z1,z8,z22,z4,z5,z182]),(0,[z1,z8,z3,z809,z4,z5]),(0,[z1,z8,z200,z4,z5,z485]),(0,[z1,z8,z810,z3,z4,z5]),(0,[z1,z8,z3,z18,z5,z811])],[(0,[z1,z8,z812,z4,z5,z6]),(0,[z95,z1,z256,z3,z60,z6]),(0,[z1,z8,z813,z4,z5,z6])],[(0,[z75,z8,z3,z10,z5,z6]),(0,[z320,z8,z3,z508,z23,z5]),(0,[z219,z1,z276,z4,z5,z6]),(0,[z1,z8,z3,z814,z4,z5]),(0,[z266,z1,z202,z3,z5,z6]),(0,[z379,z9,z1,z8,z3,z76])],[(0,[z1,z8,z4,z5,z14,z637]),(0,[z1,z8,z327,z4,z5,z111]),(0,[z1,z8,z3,z5,z815,z6]),(0,[z1,z8,z3,z4,z575,z76])],[(0,[z1,z8,z4,z816,z5,z6]),(0,[z1,z8,z346,z127,z4,z5])],[(0,[z0,z192,z3,z4,z5,z6])],[(0,[z1,z8,z817,z3,z4,z5]),(0,[z1,z8,z3,z4,z5,z818]),(0,[z33,z8,z3,z18,z5,z52]),(0,[z9,z54,z1,z8,z46,z6]),(0,[z1,z648,z8,z55,z4,z5]),(0,[z1,z8,z4,z367,z5,z6])],[(0,[z1,z8,z3,z819,z4,z5]),(0,[z1,z8,z3,z4,z820,z6]),(0,[z1,z8,z225,z4,z5,z13]),(0,[z1,z8,z3,z181,z4,z293])],[(0,[z1,z8,z3,z18,z5,z6]),(0,[z9,z1,z8,z549,z3,z6]),(0,[z1,z8,z3,z18,z5,z383])],[(0,[z9,z1,z8,z4,z335,z6])],[(0,[z1,z3,z168,z461,z5,z6]),(0,[z9,z1,z8,z3,z5,z485]),(0,[z1,z8,z264,z18,z5,z6])],[(0,[z1,z821,z3,z4,z5,z6]),(0,[z109,z8,z43,z4,z5,z111]),(0,[z1,z8,z822,z3,z4,z6]),(0,[z1,z603,z178,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z823]),(0,[z9,z1,z385,z3,z5,z6])],[(0,[z234,z1,z8,z633,z5,z6]),(0,[z33,z1,z8,z97,z4,z5]),(0,[z1,z8,z824,z3,z4,z5]),(0,[z1,z8,z3,z825,z5,z6]),(0,[z81,z1,z8,z55,z4,z5]),(0,[z9,z1,z8,z3,z18,z293]),(0,[z9,z1,z8,z826,z5,z6])]],
   [[(0,[z105,z8,z4,z5,z543,z6]),(0,[z9,z95,z1,z8,z3,z311]),(0,[z1,z8,z827,z4,z5,z6])],[(0,[z1,z8,z828,z4,z5,z6]),(0,[z1,z8,z93,z5,z292,z6]),(0,[z9,z1,z8,z34,z3,z6])],[(0,[z1,z8,z3,z829,z5,z6]),(0,[z1,z8,z3,z553,z18,z6]),(0,[z1,z8,z97,z4,z5,z14]),(0,[z1,z8,z34,z97,z153,z4])],[(0,[z1,z8,z276,z4,z57,z5]),(0,[z9,z1,z8,z44,z5,z6]),(0,[z417,z317,z8,z3,z4,z6]),(0,[z1,z8,z212,z4,z5,z311])],[(0,[z830,z1,z8,z4,z5,z6]),(0,[z1,z8,z3,z181,z6,z831])],[(0,[z1,z8,z3,z4,z832,z6]),(0,[z95,z1,z3,z4,z60,z311]),(0,[z1,z8,z338,z4,z5,z71])],[(0,[z33,z8,z3,z4,z5,z833]),(0,[z1,z8,z834,z259,z5,z6]),(0,[z1,z8,z237,z5,z335,z6]),(0,[z1,z8,z4,z5,z835,z6]),(0,[z1,z8,z3,z4,z197,z76])],[(0,[z1,z8,z3,z4,z5,z107])],[(0,[z1,z8,z3,z836,z5,z6]),(0,[z1,z8,z837,z4,z5,z6]),(0,[z1,z8,z3,z173,z18,z6]),(0,[z1,z8,z232,z4,z5,z477]),(0,[z1,z8,z3,z838,z18,z5])],[(0,[z105,z9,z1,z8,z46,z6]),(0,[z1,z8,z3,z4,z839,z6]),(0,[z1,z8,z4,z367,z5,z221]),(0,[z1,z8,z3,z4,z5,z840])],[(0,[z1,z8,z4,z229,z5,z6]),(0,[z9,z1,z8,z34,z3,z207]),(0,[z1,z841,z3,z18,z5,z6])],[(0,[z676,z9,z1,z8,z3,z6]),(0,[z1,z8,z132,z3,z83,z198])],[(0,[z1,z8,z3,z173,z463,z6]),(0,[z1,z8,z842,z3,z4,z5]),(0,[z1,z8,z159,z26,z5,z6]),(0,[z1,z8,z3,z843,z5,z6]),(0,[z9,z1,z806,z3,z5,z6]),(0,[z9,z1,z8,z132,z3,z76]),(0,[z1,z8,z74,z181,z4,z6]),(0,[z1,z8,z472,z18,z5,z6])],[(0,[z1,z8,z3,z4,z5,z844]),(0,[z1,z8,z42,z4,z5,z477]),(0,[z1,z8,z40,z4,z5,z6]),(0,[z9,z1,z521,z8,z3,z6])],[(0,[z1,z8,z529,z40,z4,z5]),(0,[z1,z8,z55,z4,z5,z279]),(0,[z9,z1,z8,z34,z3,z153]),(0,[z96,z1,z8,z3,z4,z76]),(0,[z1,z8,z402,z82,z3,z6])],[(0,[z1,z8,z3,z5,z845,z6]),(0,[z1,z8,z4,z846,z5,z6]),(0,[z1,z8,z367,z18,z5,z6])]],
   [[(0,[z401,z8,z40,z4,z5,z6]),(0,[z1,z8,z847,z3,z4,z6]),(0,[z9,z1,z8,z788,z5,z6]),(0,[z1,z8,z132,z3,z5,z207])],[(0,[z8,z3,z4,z345,z489,z6]),(0,[z105,z9,z8,z70,z5,z6]),(0,[z1,z385,z313,z4,z5,z6]),(0,[z306,z1,z3,z168,z5,z6]),(0,[z1,z8,z3,z444,z553,z4])],[(0,[z1,z8,z3,z4,z5,z848]),(0,[z1,z8,z3,z509,z18,z6])],[(0,[z1,z8,z849,z4,z5,z6]),(0,[z1,z8,z850,z4,z5,z6]),(0,[z1,z8,z156,z4,z626,z6]),(0,[z1,z8,z39,z367,z5,z6])],[(0,[z1,z8,z41,z4,z5,z13]),(0,[z851,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z852,z4,z5]),(0,[z99,z8,z276,z4,z51,z6])],[(0,[z1,z853,z3,z4,z5,z6]),(0,[z1,z8,z228,z4,z633,z5]),(0,[z1,z8,z3,z259,z5,z6]),(0,[z1,z512,z3,z168,z5,z6]),(0,[z1,z8,z3,z5,z292,z6]),(0,[z9,z1,z8,z593,z3,z6])],[(0,[z1,z8,z3,z4,z5,z854]),(0,[z1,z8,z4,z5,z183,z6]),(0,[z9,z1,z8,z529,z3,z5])],[(0,[z1,z855,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z856,z6]),(0,[z1,z8,z212,z18,z5,z6]),(0,[z9,z1,z8,z3,z278,z6]),(0,[z9,z1,z8,z857,z5,z6]),(0,[z1,z858,z8,z3,z4,z5])],[(0,[z1,z8,z348,z4,z5,z117]),(0,[z1,z8,z3,z4,z5,z859])],[(0,[z1,z211,z3,z176,z5,z6]),(0,[z1,z8,z3,z4,z5,z860]),(0,[z95,z1,z3,z18,z60,z6]),(0,[z1,z8,z224,z18,z5,z6])],[(0,[z317,z8,z3,z444,z4,z5]),(0,[z17,z1,z3,z5,z177,z6])],[(0,[z0,z440,z3,z4,z5,z6]),(0,[z1,z8,z126,z4,z5,z35]),(1,[z1,z8,z749,z5,z6])],[(0,[z1,z8,z3,z861,z5,z6]),(0,[z8,z3,z4,z862,z51,z6]),(0,[z9,z1,z8,z3,z6,z293])],[(0,[z1,z8,z3,z863,z5,z6]),(0,[z548,z8,z3,z4,z5,z52]),(0,[z864,z8,z3,z4,z5,z6])],[(0,[z1,z8,z41,z3,z18,z5]),(0,[z1,z8,z3,z865,z5,z6]),(0,[z9,z1,z8,z3,z6,z487]),(0,[z1,z8,z79,z18,z13,z6])],[(0,[z1,z4,z633,z5,z50,z6]),(0,[z1,z3,z760,z67,z5,z6]),(0,[z9,z1,z11,z8,z34,z3]),(0,[z1,z8,z3,z665,z4,z76])]],
   [[(0,[z1,z8,z3,z866,z5,z6]),(0,[z1,z8,z3,z6,z867,z76]),(0,[z1,z8,z868,z18,z5,z6]),(0,[z1,z8,z3,z4,z869,z64])],[(0,[z1,z8,z3,z4,z5,z870]),(0,[z1,z8,z228,z3,z4,z5]),(0,[z234,z1,z8,z276,z5,z6]),(0,[z1,z8,z871,z4,z5,z6]),(0,[z1,z8,z872,z4,z5,z6]),(0,[z1,z8,z132,z3,z39,z5])],[(0,[z114,z1,z3,z349,z4,z6]),(0,[z1,z8,z3,z5,z873,z6]),(0,[z1,z8,z857,z4,z5,z6]),(0,[z1,z8,z3,z4,z356,z76])],[(0,[z874,z8,z3,z4,z5,z6]),(0,[z1,z8,z55,z4,z5,z281])],[(0,[z9,z1,z8,z22,z5,z6]),(0,[z417,z1,z8,z3,z10,z6]),(0,[z422,z8,z3,z4,z5,z111])],[(0,[z1,z8,z3,z875,z5,z6]),(0,[z1,z8,z3,z4,z5,z876]),(0,[z9,z1,z8,z3,z6,z867])],[(0,[z1,z8,z79,z4,z5,z298]),(0,[z1,z8,z3,z5,z877,z6]),(0,[z1,z8,z3,z878,z5,z6]),(0,[z1,z8,z3,z4,z879,z5]),(0,[z1,z8,z3,z18,z5,z279])],[(0,[z1,z385,z3,z4,z5,z6]),(0,[z1,z8,z880,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z881]),(0,[z9,z1,z8,z3,z259,z6]),(1,[z9,z1,z8,z3,z293])],[(0,[z8,z3,z59,z553,z4,z6]),(0,[z1,z8,z3,z882,z5,z6]),(0,[z883,z1,z8,z3,z4,z5])],[(0,[z1,z8,z3,z4,z884,z5]),(0,[z9,z1,z8,z3,z141,z6]),(0,[z1,z8,z653,z4,z13,z6]),(0,[z9,z1,z8,z74,z5,z6])],[(0,[z317,z8,z3,z176,z5,z6]),(0,[z0,z9,z99,z8,z3,z6]),(0,[z114,z1,z8,z106,z4,z6]),(0,[z1,z8,z3,z4,z5,z885])],[(0,[z1,z8,z178,z4,z5,z279])],[(0,[z1,z3,z349,z173,z4,z6]),(0,[z1,z8,z4,z5,z886,z6]),(0,[z1,z8,z93,z573,z5,z6]),(0,[z95,z1,z40,z4,z60,z6]),(0,[z9,z1,z8,z3,z350,z6]),(0,[z1,z8,z3,z4,z5,z887])],[(0,[z54,z1,z232,z4,z5,z477]),(0,[z9,z1,z8,z837,z5,z6]),(0,[z9,z1,z8,z472,z5,z6]),(0,[z1,z8,z166,z18,z5,z335])],[(0,[z1,z8,z888,z4,z5,z6]),(0,[z54,z1,z8,z225,z4,z5]),(0,[z417,z1,z8,z3,z444,z4]),(0,[z1,z8,z18,z5,z183,z6]),(0,[z1,z8,z4,z5,z335,z6]),(0,[z9,z1,z8,z3,z335,z6]),(0,[z1,z8,z3,z18,z198,z6])],[(0,[z1,z8,z889,z4,z5,z6]),(0,[z1,z8,z890,z3,z5,z6]),(0,[z1,z8,z3,z18,z5,z485]),(0,[z1,z8,z174,z3,z18,z5]),(0,[z1,z8,z3,z18,z5,z412]),(0,[z9,z8,z891,z3,z5,z6]),(0,[z1,z8,z3,z181,z18,z293])]],
   [[(0,[z1,z8,z3,z4,z5,z248]),(0,[z1,z8,z892,z4,z5,z6]),(0,[z893,z1,z8,z3,z4,z6]),(0,[z9,z1,z8,z3,z111,z76]),(0,[z1,z8,z3,z894,z5,z6])],[(0,[z1,z8,z156,z46,z18,z6])],[(0,[z1,z8,z3,z895,z4,z5]),(0,[z1,z3,z4,z5,z896,z35])],[(0,[z1,z8,z49,z3,z4,z5]),(0,[z1,z8,z508,z313,z4,z5]),(0,[z1,z8,z3,z5,z897,z6]),(0,[z1,z8,z898,z3,z4,z5]),(0,[z1,z8,z4,z494,z5,z71]),(0,[z1,z8,z3,z5,z899,z6])],[(0,[z1,z8,z900,z3,z4,z5]),(0,[z1,z8,z3,z4,z5,z901]),(0,[z1,z8,z3,z18,z420,z6]),(0,[z1,z8,z143,z541,z5,z6]),(0,[z1,z8,z3,z4,z902,z6]),(0,[z1,z8,z3,z4,z5,z903]),(0,[z1,z8,z904,z3,z5,z6]),(0,[z1,z8,z4,z626,z5,z71]),(0,[z1,z8,z905,z4,z5,z6])],[(0,[z1,z8,z3,z4,z869,z5])],[(0,[z1,z715,z3,z4,z5,z6]),(0,[z99,z8,z3,z4,z862,z6]),(0,[z1,z8,z127,z195,z4,z5]),(0,[z9,z1,z8,z3,z5,z279])],[(0,[z1,z8,z79,z4,z777,z6]),(0,[z1,z8,z3,z86,z5,z406]),(0,[z9,z1,z8,z175,z46,z6])],[(0,[z1,z8,z3,z906,z5,z6]),(0,[z1,z8,z143,z4,z5,z298])],[],[(0,[z9,z1,z8,z3,z5,z249]),(0,[z1,z8,z3,z4,z907,z5])],[(0,[z1,z8,z908,z4,z5,z6]),(0,[z105,z1,z8,z41,z4,z5]),(0,[z1,z269,z178,z4,z5,z6]),(0,[z401,z8,z529,z3,z4,z5])],[(0,[z0,z552,z3,z4,z5,z6]),(0,[z114,z1,z385,z3,z4,z6]),(0,[z1,z8,z4,z5,z909,z6]),(0,[z1,z8,z276,z268,z5,z6]),(0,[z234,z1,z8,z228,z3,z5]),(0,[z1,z8,z315,z181,z4,z6]),(0,[z1,z11,z609,z3,z4,z5])],[(0,[z114,z1,z8,z3,z508,z4]),(0,[z1,z910,z8,z3,z5,z6]),(0,[z911,z1,z8,z3,z4,z5])],[(0,[z679,z8,z70,z4,z5,z6]),(0,[z1,z8,z912,z3,z4,z5]),(0,[z1,z8,z3,z913,z4,z6]),(0,[z9,z1,z8,z3,z198,z6])],[(0,[z1,z8,z3,z4,z5,z914]),(0,[z9,z1,z8,z3,z5,z412]),(0,[z9,z1,z8,z3,z6,z560]),(0,[z1,z8,z3,z83,z743,z5])]],
   [[(0,[z105,z1,z8,z346,z4,z5]),(0,[z1,z8,z3,z4,z5,z915]),(0,[z1,z8,z3,z4,z5,z916]),(0,[z1,z8,z3,z4,z5,z917]),(0,[z1,z8,z4,z367,z64,z5])],[(0,[z320,z385,z3,z23,z5,z6]),(0,[z1,z8,z3,z4,z5,z918]),(0,[z417,z8,z3,z59,z4,z6]),(0,[z9,z1,z8,z93,z13,z6]),(0,[z1,z8,z156,z225,z4,z46]),(0,[z9,z1,z8,z3,z225,z46])],[(0,[z1,z8,z919,z4,z5,z6]),(0,[z1,z8,z920,z4,z5,z6]),(0,[z1,z8,z4,z921,z5,z6]),(0,[z1,z8,z3,z18,z5,z456]),(0,[z1,z8,z3,z4,z5,z293])],[(0,[z9,z1,z8,z315,z4,z6]),(0,[z1,z8,z529,z4,z229,z5]),(0,[z1,z8,z922,z3,z4,z5]),(0,[z45,z1,z3,z38,z4,z5]),(0,[z45,z1,z8,z97,z4,z5]),(0,[z1,z8,z216,z5,z335,z6])],[(0,[z1,z8,z4,z5,z923,z6]),(0,[z1,z8,z924,z4,z5,z6]),(0,[z925,z1,z8,z3,z4,z5])],[(0,[z317,z211,z3,z67,z5,z6]),(0,[z926,z1,z8,z3,z5,z6])],[(0,[z1,z8,z927,z3,z176,z5]),(0,[z1,z8,z928,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z929]),(0,[z1,z8,z3,z4,z930,z5]),(0,[z1,z8,z3,z12,z535,z5]),(0,[z1,z8,z3,z4,z931,z6]),(0,[z1,z8,z18,z5,z335,z6])],[],[(0,[z114,z1,z8,z3,z4,z6]),(0,[z8,z3,z10,z716,z5,z6]),(0,[z1,z8,z3,z4,z5,z833]),(0,[z9,z95,z1,z8,z212,z6]),(0,[z932,z1,z8,z3,z5,z6])],[(0,[z8,z3,z10,z227,z5,z6]),(0,[z1,z8,z127,z327,z4,z5]),(0,[z1,z8,z143,z26,z5,z6]),(0,[z1,z8,z127,z4,z5,z308]),(0,[z9,z1,z8,z127,z5,z14])],[(0,[z1,z8,z3,z5,z933,z6]),(0,[z1,z934,z8,z3,z5,z6])],[(0,[z935,z1,z8,z3,z5,z6]),(0,[z936,z1,z8,z3,z4,z5])],[(0,[z1,z8,z3,z937,z5,z6]),(0,[z1,z8,z574,z79,z13,z6]),(0,[z1,z8,z127,z4,z5,z787])],[(0,[z1,z8,z938,z4,z5,z6]),(0,[z109,z8,z327,z4,z5,z111]),(0,[z1,z8,z3,z5,z939,z6]),(0,[z1,z8,z3,z4,z5,z940])],[(0,[z1,z8,z348,z4,z5,z6]),(0,[z114,z1,z8,z49,z3,z4]),(0,[z8,z3,z941,z4,z5,z6]),(0,[z1,z8,z127,z126,z4,z5])],[(0,[z1,z8,z942,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z943,z4,z5]),(0,[z1,z8,z944,z463,z5,z6]),(0,[z1,z8,z3,z4,z5,z945])],[(0,[z1,z8,z3,z946,z5,z6]),(0,[z1,z8,z3,z4,z5,z947]),(0,[z1,z8,z3,z572,z5,z6]),(0,[z9,z1,z8,z3,z444,z5]),(0,[z1,z8,z3,z6,z831,z355]),(0,[z1,z8,z3,z64,z18,z76])],[(0,[z1,z8,z948,z3,z4,z6]),(1,[z8,z782,z4,z5,z6]),(0,[z9,z99,z1,z8,z204,z6]),(0,[z417,z1,z8,z66,z4,z6]),(0,[z95,z3,z4,z414,z60,z6]),(0,[z9,z1,z8,z3,z5,z456])],[(0,[z320,z8,z3,z173,z23,z6]),(0,[z1,z8,z97,z4,z5,z71]),(0,[z1,z8,z21,z367,z5,z6])],[(0,[z1,z8,z949,z4,z5,z6]),(0,[z1,z3,z349,z18,z5,z6]),(0,[z9,z109,z1,z8,z34,z3]),(0,[z1,z8,z93,z4,z5,z477]),(0,[z45,z1,z3,z18,z5,z35]),(0,[z1,z8,z18,z5,z909,z6]),(0,[z1,z8,z132,z3,z5,z303])],[(0,[z109,z8,z4,z5,z155,z111]),(0,[z317,z8,z66,z4,z5,z6]),(1,[z1,z8,z3,z6,z831])],[(0,[z1,z8,z3,z4,z5,z950]),(0,[z260,z9,z1,z8,z3,z6])],[(0,[z186,z8,z692,z4,z5,z6]),(0,[z1,z8,z3,z951,z5,z6]),(0,[z8,z3,z444,z59,z4,z5]),(0,[z1,z8,z3,z181,z259,z6]),(0,[z9,z571,z1,z8,z3,z6]),(0,[z1,z8,z952,z18,z5,z6]),(0,[z1,z8,z97,z4,z5,z76])],[(0,[z9,z1,z8,z3,z6,z355]),(0,[z1,z8,z402,z3,z166,z5]),(0,[z1,z8,z159,z166,z4,z5])],[(0,[z1,z8,z79,z292,z13,z6]),(0,[z1,z8,z5,z303,z774,z6])],[(0,[z1,z385,z3,z508,z4,z5]),(0,[z1,z8,z3,z4,z5,z953]),(0,[z1,z8,z3,z954,z5,z6]),(0,[z1,z8,z3,z26,z222,z6]),(0,[z1,z8,z156,z4,z46,z406])],[(0,[z1,z8,z3,z12,z743,z5])],[(0,[z1,z8,z3,z955,z5,z6]),(0,[z9,z250,z1,z8,z3,z6]),(0,[z1,z8,z956,z4,z5,z6])],[(0,[z558,z8,z42,z4,z5,z6]),(0,[z1,z8,z79,z4,z5,z477]),(0,[z1,z8,z237,z93,z5,z6]),(0,[z1,z8,z957,z18,z5,z6]),(0,[z1,z8,z3,z153,z4,z869])],[(0,[z1,z8,z3,z463,z5,z6]),(0,[z1,z8,z181,z4,z335,z6])],[(0,[z1,z8,z3,z958,z5,z6]),(0,[z1,z8,z3,z4,z5,z959]),(0,[z1,z8,z3,z960,z5,z6]),(0,[z1,z11,z3,z4,z5,z896]),(0,[z1,z8,z620,z4,z5,z14]),(0,[z1,z8,z3,z18,z350,z6]),(0,[z9,z1,z8,z3,z482,z6])]],
   [[(0,[z1,z8,z22,z4,z5,z117]),(0,[z1,z8,z961,z4,z5,z6]),(0,[z1,z8,z93,z4,z5,z298]),(0,[z105,z8,z72,z4,z5,z6]),(0,[z109,z8,z3,z4,z5,z111]),(0,[z8,z3,z4,z104,z5,z414]),(0,[z1,z8,z700,z4,z5,z71])],[(0,[z1,z8,z750,z4,z5,z6]),(0,[z1,z8,z3,z4,z962,z5]),(0,[z1,z8,z20,z4,z5,z6])],[(0,[z1,z8,z4,z5,z963,z6]),(0,[z1,z3,z4,z57,z5,z50]),(0,[z1,z8,z964,z3,z4,z5])],[(0,[z8,z3,z4,z5,z414,z6]),(0,[z9,z1,z8,z3,z489,z6]),(0,[z1,z8,z965,z463,z5,z6]),(0,[z250,z8,z3,z4,z862,z6]),(0,[z1,z8,z132,z3,z83,z5])],[(0,[z1,z8,z276,z4,z5,z6]),(0,[z1,z8,z44,z4,z5,z298])],[(0,[z1,z8,z4,z5,z6,z787])],[(0,[z1,z8,z3,z966,z5,z6]),(0,[z1,z8,z3,z4,z5,z967]),(0,[z9,z1,z8,z41,z3,z5]),(0,[z1,z3,z508,z349,z4,z5]),(0,[z9,z95,z1,z512,z3,z6])],[(0,[z968,z9,z8,z3,z5,z6])],[(0,[z1,z8,z346,z126,z4,z5]),(0,[z1,z8,z156,z86,z46,z6]),(0,[z9,z1,z8,z402,z3,z6]),(0,[z1,z8,z159,z5,z335,z6])],[(0,[z1,z8,z969,z4,z5,z6]),(0,[z1,z8,z47,z4,z5,z240]),(0,[z9,z1,z8,z3,z502,z6])],[(0,[z105,z8,z124,z4,z5,z6]),(0,[z9,z1,z8,z3,z505,z6]),(0,[z1,z8,z4,z970,z5,z6]),(0,[z1,z8,z3,z4,z5,z971]),(0,[z1,z8,z3,z972,z5,z6]),(0,[z9,z1,z8,z156,z46,z6]),(0,[z1,z8,z55,z18,z5,z71]),(0,[z9,z1,z8,z3,z5,z785])],[(0,[z9,z1,z8,z346,z3,z5])],[(0,[z250,z744,z1,z8,z3,z6]),(0,[z1,z8,z3,z4,z5,z973]),(0,[z1,z8,z438,z4,z5,z14])],[(0,[z9,z1,z8,z55,z13,z6]),(0,[z1,z8,z3,z18,z5,z249]),(0,[z1,z8,z63,z4,z5,z71]),(0,[z9,z1,z8,z20,z5,z6])],[(0,[z974,z1,z8,z3,z5,z6]),(0,[z99,z8,z204,z4,z51,z6]),(0,[z1,z8,z975,z4,z5,z6]),(0,[z1,z8,z4,z229,z104,z5]),(0,[z9,z1,z8,z3,z104,z5]),(0,[z9,z1,z8,z127,z3,z76])],[(0,[z1,z8,z927,z3,z4,z5]),(0,[z1,z8,z976,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z977]),(0,[z1,z8,z3,z4,z5,z978]),(0,[z219,z1,z3,z4,z57,z5]),(0,[z1,z8,z143,z4,z5,z477])]],
   [[(0,[z45,z1,z4,z5,z183,z35])],[(0,[z1,z8,z979,z3,z4,z5]),(0,[z1,z8,z3,z814,z463,z5]),(0,[z1,z8,z3,z760,z5,z6]),(0,[z1,z8,z159,z181,z18,z6])],[(0,[z1,z8,z3,z980,z5,z6]),(0,[z1,z8,z3,z4,z981,z6]),(0,[z33,z8,z503,z3,z4,z5]),(0,[z1,z8,z235,z444,z4,z5])],[(0,[z1,z8,z3,z166,z5,z293]),(0,[z1,z8,z132,z82,z3,z83])],[(0,[z1,z8,z3,z4,z5,z298]),(0,[z1,z49,z3,z349,z4,z5]),(0,[z982,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z983]),(0,[z1,z8,z3,z984,z5,z6]),(0,[z8,z3,z4,z5,z6,z985])],[(0,[z105,z8,z782,z4,z5,z6]),(0,[z1,z211,z3,z553,z67,z6]),(0,[z1,z8,z3,z986,z5,z6]),(0,[z1,z8,z826,z4,z5,z6])],[(0,[z1,z8,z987,z4,z5,z6]),(0,[z1,z8,z988,z4,z5,z6]),(0,[z1,z8,z49,z3,z173,z4]),(0,[z1,z8,z200,z18,z5,z6]),(0,[z9,z1,z445,z8,z3,z6]),(0,[z9,z1,z262,z8,z3,z6]),(0,[z1,z8,z159,z206,z5,z6])],[(0,[z9,z1,z8,z3,z373,z6]),(0,[z1,z8,z3,z4,z5,z989]),(0,[z9,z990,z8,z3,z5,z6]),(0,[z9,z1,z8,z3,z324,z6])],[(0,[z1,z8,z991,z3,z4,z5]),(0,[z1,z8,z3,z5,z992,z6]),(0,[z1,z8,z126,z4,z5,z6]),(0,[z9,z1,z8,z3,z666,z6]),(0,[z1,z8,z34,z3,z153,z39])],[(0,[z320,z385,z3,z4,z5,z6]),(0,[z317,z8,z3,z23,z5,z6])],[(0,[z9,z1,z8,z200,z5,z6]),(0,[z109,z8,z3,z4,z652,z5]),(0,[z1,z8,z4,z367,z5,z52]),(0,[z8,z3,z18,z5,z414,z6]),(0,[z1,z8,z529,z3,z4,z5]),(0,[z830,z9,z1,z8,z5,z6]),(0,[z220,z1,z8,z175,z5,z6]),(0,[z1,z8,z3,z18,z5,z737]),(0,[z1,z8,z3,z18,z5,z736])],[(0,[z1,z8,z993,z4,z5,z6]),(0,[z1,z8,z4,z5,z994,z6]),(0,[z9,z219,z1,z3,z5,z6]),(0,[z9,z1,z8,z3,z13,z6])],[(0,[z1,z8,z995,z176,z5,z6])],[(0,[z1,z78,z4,z5,z226,z6]),(0,[z317,z8,z235,z4,z5,z6]),(0,[z1,z8,z3,z4,z996,z5]),(0,[z1,z8,z126,z4,z64,z5]),(0,[z1,z8,z127,z4,z5,z14])],[(0,[z1,z8,z997,z4,z5,z6]),(0,[z9,z1,z8,z5,z155,z6])]],
   [[(0,[z0,z9,z95,z1,z3,z6]),(0,[z9,z1,z8,z47,z5,z6]),(0,[z1,z8,z132,z3,z468,z5]),(0,[z8,z235,z59,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z998]),(0,[z1,z8,z999,z3,z5,z6])],[(0,[z1,z8,z3,z1000,z4,z6]),(1,[z8,z3,z4,z862,z6]),(0,[z234,z1,z3,z5,z50,z6]),(0,[z465,z8,z3,z4,z5,z111])],[(0,[z9,z45,z1,z8,z34,z3])],[(0,[z1,z8,z3,z1001,z5,z6]),(0,[z1,z8,z159,z18,z5,z293])],[(0,[z186,z8,z316,z4,z5,z6]),(0,[z1,z8,z4,z5,z1002,z6]),(0,[z1,z8,z200,z4,z5,z107]),(0,[z33,z8,z133,z3,z4,z5]),(0,[z1,z8,z3,z4,z5,z1003]),(0,[z1,z8,z159,z4,z5,z6]),(0,[z1,z8,z143,z749,z5,z6]),(0,[z1,z8,z3,z1004,z5,z6])],[(0,[z1,z8,z1005,z4,z5,z6]),(0,[z1,z8,z1006,z4,z5,z6]),(0,[z417,z1,z8,z174,z3,z4]),(0,[z1,z8,z97,z4,z5,z6]),(0,[z1,z8,z3,z4,z777,z6]),(0,[z1,z8,z3,z102,z18,z6]),(0,[z1,z8,z3,z64,z303,z76])],[(0,[z1,z8,z235,z174,z4,z5]),(0,[z1,z8,z1007,z3,z5,z6]),(0,[z1,z8,z3,z943,z18,z5])],[(0,[z0,z2,z3,z176,z5,z6]),(0,[z1,z8,z1008,z4,z5,z6]),(0,[z105,z1,z8,z225,z4,z5]),(0,[z9,z91,z1,z8,z3,z6]),(0,[z1,z8,z1009,z4,z5,z6]),(0,[z1,z8,z3,z1010,z5,z6]),(0,[z1,z8,z3,z4,z5,z1011]),(0,[z1,z8,z229,z62,z5,z6]),(0,[z1012,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z5,z6,z831])],[],[(0,[z1,z8,z1013,z4,z5,z6]),(0,[z1,z8,z3,z4,z1014,z5]),(0,[z1,z8,z79,z4,z606,z6])],[(0,[z17,z1,z3,z168,z5,z6]),(0,[z1,z8,z126,z4,z5,z221])],[(0,[z1,z8,z3,z1015,z5,z6]),(0,[z1,z8,z3,z4,z5,z787])],[(0,[z239,z1,z512,z3,z5,z6]),(0,[z1,z8,z21,z34,z3,z6])],[(0,[z1,z8,z3,z4,z5,z1016]),(0,[z54,z1,z161,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1017]),(0,[z1,z8,z1018,z4,z5,z6]),(0,[z9,z1,z8,z3,z5,z107])],[(0,[z1,z8,z3,z1019,z5,z6]),(0,[z1,z8,z118,z3,z4,z5]),(0,[z95,z1,z3,z4,z799,z6]),(0,[z401,z8,z3,z62,z5,z6]),(0,[z8,z529,z3,z4,z5,z414]),(0,[z9,z1,z8,z3,z206,z6])]],
   [[(0,[z968,z8,z3,z4,z5,z6])],[],[(0,[z1,z8,z1020,z4,z5,z6]),(0,[z1,z8,z1021,z4,z5,z6]),(0,[z1,z8,z237,z93,z5,z412]),(0,[z96,z1,z8,z3,z5,z152])],[(0,[z109,z8,z44,z4,z5,z111]),(0,[z1,z8,z1022,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z406])],[(0,[z1,z8,z4,z1023,z5,z6]),(0,[z9,z1,z80,z8,z3,z6])],[(0,[z1,z8,z3,z4,z1024,z6]),(0,[z1,z8,z3,z4,z1025,z5]),(0,[z1,z8,z21,z3,z5,z6]),(0,[z1,z8,z20,z4,z198,z6])],[(0,[z1,z8,z22,z4,z5,z6]),(0,[z1,z8,z4,z1026,z5,z6])],[(0,[z1,z8,z1027,z3,z4,z5]),(0,[z1,z8,z529,z3,z62,z5]),(0,[z9,z1,z8,z3,z650,z6])],[(0,[z1,z8,z48,z18,z5,z6]),(0,[z9,z417,z1,z8,z3,z6]),(0,[z1,z8,z1028,z4,z5,z6]),(0,[z1,z8,z74,z4,z5,z6]),(0,[z1,z8,z3,z39,z5,z6])],[(0,[z1,z8,z1029,z4,z5,z6]),(0,[z9,z1,z8,z3,z52,z76]),(0,[z8,z3,z59,z18,z5,z6])],[(0,[z1,z1030,z3,z4,z5,z6]),(0,[z1,z8,z3,z1031,z5,z6]),(0,[z1,z8,z43,z4,z5,z6]),(0,[z1,z385,z3,z67,z5,z6]),(0,[z1,z8,z228,z3,z18,z5]),(0,[z1,z8,z3,z1032,z5,z6]),(0,[z1,z8,z4,z1033,z5,z6]),(0,[z1,z8,z3,z292,z350,z6]),(0,[z9,z1,z8,z3,z46,z6])],[(0,[z1,z8,z47,z4,z5,z6]),(0,[z9,z682,z1,z8,z3,z6]),(0,[z9,z1,z8,z146,z3,z6]),(0,[z1,z8,z4,z688,z46,z6])],[(0,[z1,z8,z3,z4,z5,z182]),(0,[z1,z8,z3,z4,z5,z1034]),(0,[z0,z2,z3,z243,z5,z6])],[(0,[z1,z8,z3,z4,z1035,z5]),(0,[z1,z211,z235,z67,z5,z6])],[(0,[z9,z95,z1,z3,z60,z6])],[(0,[z1,z8,z1036,z4,z5,z6])]],
   [[(1,[z9,z1,z8,z315,z6]),(0,[z1,z8,z3,z18,z5,z311])],[(0,[z250,z8,z3,z4,z642,z6]),(0,[z1,z8,z1037,z4,z5,z6]),(0,[z1,z256,z8,z229,z5,z6]),(0,[z1,z8,z3,z86,z5,z6]),(0,[z9,z678,z1,z8,z3,z6])],[(0,[z1,z8,z3,z4,z5,z1038]),(0,[z320,z19,z8,z3,z5,z6]),(0,[z1,z8,z1039,z4,z5,z6]),(0,[z9,z1,z8,z3,z125,z6])],[(0,[z1,z8,z1040,z3,z4,z6]),(0,[z1,z211,z174,z3,z67,z5]),(0,[z9,z1,z8,z74,z4,z6])],[(0,[z1,z8,z1041,z4,z5,z6]),(0,[z8,z3,z4,z5,z862,z6]),(0,[z250,z8,z3,z463,z345,z6]),(0,[z9,z1,z8,z3,z158,z6]),(0,[z1,z8,z3,z18,z5,z100]),(0,[z9,z1,z1042,z8,z3,z6]),(0,[z9,z1043,z8,z3,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1044]),(0,[z1045,z8,z3,z4,z5,z6]),(0,[z1,z8,z237,z93,z5,z456]),(0,[z1,z8,z34,z153,z4,z367])],[(0,[z1,z8,z1046,z4,z5,z6]),(0,[z1,z8,z3,z222,z18,z6]),(0,[z1,z8,z3,z12,z5,z152])],[(0,[z1047,z1,z8,z3,z5,z6]),(0,[z1,z3,z4,z5,z1048,z6]),(0,[z1,z8,z3,z444,z4,z5]),(0,[z1,z256,z8,z40,z5,z6]),(0,[z1,z8,z1049,z3,z4,z5])],[(0,[z1,z8,z3,z4,z5,z1050]),(0,[z1,z3,z4,z5,z1051,z6]),(0,[z1,z1052,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1053]),(0,[z219,z1,z3,z268,z5,z6]),(0,[z9,z1,z8,z174,z3,z5])],[(0,[z1,z8,z1054,z3,z4,z5]),(0,[z1,z8,z3,z1055,z5,z6]),(0,[z9,z1,z8,z5,z342,z6]),(0,[z1,z8,z97,z153,z4,z5])],[(0,[z186,z8,z42,z4,z5,z298]),(0,[z1,z8,z41,z127,z4,z5]),(0,[z234,z1,z8,z3,z57,z5]),(0,[z9,z1,z8,z3,z575,z6])],[(0,[z1,z8,z1056,z4,z5,z6]),(0,[z1,z8,z3,z4,z1057,z6]),(0,[z1,z8,z3,z4,z5,z477]),(0,[z1,z80,z1042,z8,z3,z6]),(0,[z1,z8,z132,z3,z577,z5])],[(0,[z1,z8,z49,z3,z18,z5]),(0,[z1,z8,z143,z370,z5,z6]),(0,[z1,z8,z93,z749,z5,z6])],[(0,[z1,z8,z44,z4,z5,z14]),(0,[z1,z8,z264,z4,z5,z477]),(0,[z1,z8,z749,z26,z5,z6])],[(0,[z1,z8,z1058,z4,z5,z6]),(0,[z9,z1,z8,z232,z13,z6]),(0,[z1,z8,z3,z4,z5,z1059]),(0,[z1,z8,z1060,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1061,z6]),(0,[z95,z1,z256,z8,z3,z6]),(0,[z1,z8,z3,z1062,z5,z6]),(0,[z1,z8,z34,z3,z4,z207])]],
   [[(0,[z9,z1,z8,z3,z5,z311]),(0,[z9,z1,z8,z224,z5,z6])],[(0,[z1,z8,z3,z1063,z176,z6]),(0,[z1,z8,z3,z1064,z4,z5]),(0,[z1,z8,z529,z3,z18,z5]),(0,[z1,z8,z97,z4,z5,z279])],[(0,[z186,z8,z42,z4,z5,z325]),(0,[z9,z1,z8,z313,z5,z6]),(0,[z645,z1,z232,z4,z5,z6]),(0,[z1,z8,z126,z12,z4,z5]),(0,[z9,z1,z8,z34,z97,z6])],[(0,[z317,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z5,z1065,z6])],[(0,[z1,z8,z1066,z4,z5,z6]),(0,[z9,z1,z8,z3,z5,z100]),(0,[z1,z8,z40,z4,z104,z5]),(0,[z1,z11,z8,z97,z4,z5]),(0,[z1,z8,z574,z3,z5,z6]),(0,[z1067,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z4,z249])],[(0,[z9,z1,z8,z18,z335,z6])],[(0,[z167,z3,z4,z5,z613,z6]),(0,[z1,z8,z3,z4,z1068,z5]),(0,[z1,z3,z4,z5,z799,z6])],[(0,[z1,z8,z70,z4,z5,z477]),(0,[z1,z211,z66,z67,z5,z6]),(0,[z9,z1,z8,z3,z5,z802]),(0,[z1,z8,z1069,z4,z5,z6]),(0,[z1,z8,z4,z198,z342,z6])],[(0,[z1,z8,z3,z4,z5,z1070]),(0,[z1,z8,z3,z1071,z4,z5]),(0,[z1,z8,z151,z4,z5,z71]),(0,[z9,z1,z8,z3,z64,z76]),(0,[z1,z8,z21,z472,z5,z6])],[(0,[z1,z385,z3,z173,z4,z6]),(0,[z1,z8,z126,z4,z5,z52])],[(0,[z17,z1,z3,z760,z5,z6]),(0,[z9,z1,z8,z3,z18,z6])],[(0,[z9,z1,z8,z265,z3,z6]),(0,[z9,z1,z8,z3,z197,z6]),(0,[z9,z1,z8,z3,z5,z901])],[(0,[z1,z8,z533,z4,z13,z6]),(0,[z9,z1072,z1,z8,z5,z6]),(0,[z1,z8,z3,z83,z5,z293])],[(0,[z121,z8,z3,z4,z5,z52]),(0,[z1,z11,z3,z4,z5,z221]),(0,[z9,z1,z8,z159,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1073]),(0,[z1,z8,z204,z4,z5,z6]),(0,[z9,z1,z8,z3,z463,z6]),(0,[z1,z8,z1074,z3,z4,z5]),(0,[z1,z8,z1075,z4,z5,z6]),(0,[z1,z8,z1076,z4,z5,z6]),(0,[z518,z9,z1,z8,z3,z6]),(0,[z1,z8,z3,z1077,z5,z6])],[(0,[z1,z8,z3,z4,z5,z325]),(0,[z320,z8,z106,z23,z5,z6]),(0,[z9,z1,z8,z389,z3,z6]),(0,[z1,z8,z264,z4,z5,z14]),(0,[z1,z8,z159,z93,z5,z6]),(0,[z1,z3,z18,z5,z1048,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z1078]),(0,[z1,z313,z349,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1079]),(0,[z1,z8,z4,z367,z5,z111]),(0,[z1,z8,z3,z749,z5,z6])],[(0,[z114,z1,z8,z3,z18,z6]),(0,[z1,z8,z3,z18,z5,z107]),(0,[z1,z8,z346,z156,z4,z5]),(0,[z8,z4,z229,z5,z414,z6]),(0,[z217,z1,z3,z4,z5,z35])],[(0,[z1,z8,z633,z18,z5,z6]),(0,[z54,z1,z232,z4,z5,z6]),(0,[z1,z8,z237,z93,z350,z6])],[(0,[z95,z1,z3,z4,z147,z6]),(0,[z1,z8,z70,z4,z5,z298]),(0,[z81,z8,z3,z4,z5,z111]),(0,[z9,z1,z8,z77,z3,z5]),(0,[z9,z317,z8,z3,z5,z6])],[(0,[z9,z186,z1,z8,z46,z6]),(0,[z1,z8,z4,z5,z1080,z6]),(0,[z54,z1,z63,z4,z5,z6]),(0,[z1,z8,z156,z4,z46,z6]),(0,[z1,z8,z1081,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1082,z6]),(0,[z417,z1,z211,z8,z3,z6]),(0,[z1,z8,z3,z206,z222,z6]),(0,[z1,z8,z3,z743,z5,z30])],[(0,[z99,z3,z4,z50,z51,z6]),(0,[z1,z78,z4,z241,z5,z6]),(0,[z1,z8,z1083,z4,z5,z6])],[(0,[z556,z9,z1,z8,z3,z6]),(0,[z1,z8,z3,z4,z5,z1084]),(0,[z1,z8,z3,z4,z6,z831])],[(0,[z1,z8,z3,z1085,z4,z5]),(0,[z99,z8,z3,z268,z51,z6]),(0,[z1,z8,z315,z4,z5,z6]),(0,[z9,z95,z1,z80,z3,z6]),(0,[z1,z8,z315,z4,z5,z383]),(0,[z9,z1,z8,z13,z14,z6]),(0,[z1,z8,z34,z3,z4,z869])],[(0,[z1,z8,z232,z4,z5,z279]),(0,[z1,z8,z127,z225,z4,z5]),(0,[z1,z8,z3,z4,z869,z6])],[],[(0,[z1,z8,z3,z4,z5,z240]),(0,[z1,z8,z4,z46,z5,z298]),(1,[z1,z3,z760,z5,z6]),(0,[z1,z8,z4,z1086,z5,z6]),(0,[z1,z8,z34,z3,z4,z122])],[(0,[z1,z8,z3,z243,z5,z6]),(0,[z9,z99,z1,z8,z3,z6]),(0,[z8,z3,z4,z5,z52,z833]),(0,[z1,z8,z1087,z4,z5,z6]),(0,[z544,z27,z8,z3,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1088,z6]),(0,[z1,z8,z3,z4,z1089,z6]),(0,[z1,z3,z4,z5,z6,z896]),(0,[z1,z8,z3,z86,z5,z279])],[(0,[z1,z8,z48,z4,z5,z248]),(0,[z1,z8,z42,z4,z5,z279]),(0,[z8,z3,z4,z1090,z5,z6]),(0,[z95,z401,z3,z4,z60,z6]),(0,[z1,z8,z3,z328,z5,z406])],[(0,[z1,z8,z327,z4,z5,z35]),(0,[z1,z8,z3,z62,z5,z6]),(0,[z1,z8,z132,z3,z743,z5])]],
   [[(0,[z219,z1,z3,z4,z5,z6]),(0,[z1091,z8,z3,z4,z5,z6]),(0,[z1,z8,z4,z5,z14,z279])],[(0,[z1,z8,z1092,z3,z4,z6]),(0,[z1,z8,z3,z4,z5,z1093]),(0,[z9,z1,z8,z34,z3,z152]),(0,[z1,z8,z159,z166,z18,z5]),(0,[z1,z8,z34,z3,z153,z4]),(0,[z1,z8,z34,z4,z367,z5])],[(0,[z219,z234,z1,z3,z5,z6]),(0,[z1,z211,z3,z67,z5,z6]),(0,[z8,z174,z3,z59,z4,z5]),(0,[z1,z8,z3,z1094,z5,z6]),(0,[z1,z8,z3,z4,z5,z1095])],[(0,[z45,z1,z126,z4,z5,z35])],[(0,[z1,z8,z3,z1096,z5,z6]),(0,[z0,z9,z2,z3,z5,z6]),(0,[z1,z8,z3,z4,z5,z1097]),(0,[z1,z8,z228,z3,z268,z5]),(0,[z1,z8,z3,z4,z5,z1098]),(0,[z401,z256,z8,z3,z5,z6]),(0,[z1,z8,z143,z175,z5,z6])],[(0,[z211,z3,z59,z67,z5,z6]),(0,[z417,z1,z211,z3,z67,z6])],[(0,[z9,z1,z8,z3,z282,z6])],[(0,[z9,z1,z8,z3,z553,z6])],[(0,[z1,z8,z1099,z176,z5,z6]),(0,[z1,z8,z106,z508,z4,z5]),(0,[z1,z8,z3,z12,z5,z293])],[(0,[z1,z8,z3,z4,z5,z1100])],[(0,[z1,z8,z3,z1063,z4,z6]),(0,[z250,z8,z3,z572,z345,z6]),(0,[z990,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z1101,z4,z5])],[(0,[z186,z8,z407,z4,z5,z6]),(0,[z1,z8,z4,z5,z14,z447]),(0,[z1,z8,z871,z18,z5,z6]),(0,[z1,z8,z872,z18,z5,z6])],[(0,[z1,z3,z1102,z4,z5,z6]),(0,[z109,z1,z8,z97,z4,z5]),(0,[z1103,z8,z3,z4,z5,z6]),(0,[z1,z8,z4,z46,z777,z6]),(0,[z1,z8,z21,z34,z3,z153])],[(0,[z1,z8,z3,z1104,z4,z5]),(0,[z9,z1,z8,z276,z5,z6]),(0,[z1,z8,z3,z444,z18,z5]),(0,[z1,z8,z1105,z4,z5,z6])],[(0,[z1,z8,z3,z4,z869,z76])],[(0,[z1,z8,z3,z4,z57,z5]),(0,[z1,z8,z4,z511,z13,z6]),(0,[z1,z8,z34,z3,z4,z688])]],
   [[(0,[z1,z8,z1106,z3,z4,z5]),(0,[z1030,z2,z3,z4,z5,z6]),(0,[z9,z1,z8,z348,z5,z6]),(0,[z1,z8,z3,z4,z1107,z6]),(0,[z1,z8,z1108,z4,z5,z6]),(0,[z33,z8,z615,z3,z4,z5]),(0,[z1,z238,z3,z4,z5,z221])],[(0,[z8,z70,z782,z4,z5,z6]),(0,[z1,z385,z3,z18,z5,z6]),(0,[z1,z8,z880,z18,z5,z6])],[(0,[z685,z1,z8,z55,z4,z5]),(0,[z99,z8,z3,z4,z51,z485]),(0,[z1,z8,z66,z4,z5,z6]),(0,[z9,z1,z8,z3,z5,z859])],[(0,[z1,z8,z3,z4,z5,z1109]),(0,[z109,z8,z3,z4,z5,z833]),(0,[z1,z8,z1110,z4,z5,z6]),(0,[z1,z8,z1111,z4,z5,z6]),(0,[z1,z8,z4,z777,z13,z6])],[(0,[z1,z1112,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z6,z333]),(0,[z9,z1,z476,z8,z3,z6])],[(0,[z1,z8,z3,z4,z1113,z6])],[(0,[z162,z1,z8,z55,z4,z5])],[(0,[z1,z8,z313,z4,z5,z6]),(0,[z1,z3,z4,z1114,z5,z6]),(0,[z95,z1,z315,z4,z60,z6])],[(0,[z1115,z1,z8,z3,z5,z6]),(0,[z0,z139,z3,z4,z5,z6]),(0,[z0,z3,z4,z140,z5,z6]),(0,[z1,z8,z106,z4,z5,z6]),(0,[z9,z1,z8,z3,z6,z341]),(0,[z33,z1,z8,z264,z4,z5]),(0,[z1,z8,z143,z5,z335,z6]),(0,[z1,z8,z203,z93,z5,z6])],[(0,[z1,z8,z346,z4,z5,z71]),(0,[z1,z8,z1116,z3,z4,z5]),(0,[z1,z8,z1117,z3,z4,z5])],[(0,[z1,z8,z3,z18,z5,z248]),(0,[z621,z8,z70,z4,z5,z6]),(0,[z1,z8,z1118,z4,z5,z6]),(0,[z99,z8,z228,z3,z4,z51]),(0,[z1,z8,z3,z4,z5,z1119]),(0,[z1,z8,z1120,z3,z4,z5])],[(0,[z1,z8,z3,z1121,z5,z6])],[(0,[z1,z8,z1122,z4,z5,z6]),(0,[z1,z8,z389,z4,z13,z6]),(0,[z9,z1,z8,z3,z6,z76])],[(0,[z1,z8,z3,z4,z1123,z6]),(0,[z1,z8,z472,z39,z5,z6])],[(0,[z9,z95,z68,z1,z3,z6]),(0,[z1,z8,z3,z181,z463,z6]),(0,[z95,z1,z3,z62,z60,z6]),(0,[z9,z1,z8,z3,z303,z6]),(0,[z1,z8,z905,z18,z5,z6])],[(0,[z8,z3,z4,z5,z1124,z6]),(0,[z1,z8,z93,z5,z446,z6]),(0,[z1,z8,z3,z4,z5,z721]),(0,[z1,z8,z132,z4,z367,z5])]],
   [[(0,[z114,z1,z8,z313,z4,z6]),(0,[z99,z8,z3,z4,z51,z6])],[(0,[z1,z8,z782,z4,z5,z6]),(0,[z1,z8,z3,z4,z1125,z6]),(0,[z1,z8,z127,z4,z5,z666]),(0,[z9,z1,z8,z3,z166,z18]),(0,[z1,z8,z82,z3,z4,z6])],[(0,[z1,z8,z3,z1126,z5,z6]),(0,[z1,z8,z4,z5,z155,z6]),(0,[z1,z8,z3,z1127,z5,z6]),(0,[z417,z1,z8,z235,z4,z6])],[(0,[z1,z8,z3,z4,z5,z1128]),(0,[z1,z8,z204,z4,z5,z485]),(0,[z1,z8,z4,z1129,z5,z6]),(0,[z1130,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z896]),(0,[z1,z8,z34,z3,z153,z18])],[(0,[z1,z3,z4,z5,z50,z6]),(0,[z744,z1,z8,z3,z5,z6]),(0,[z1,z8,z1131,z3,z4,z5]),(0,[z9,z1,z8,z143,z13,z6]),(0,[z1132,z9,z1,z3,z5,z6]),(0,[z1,z8,z34,z472,z153,z4])],[(0,[z1,z8,z1133,z4,z5,z6]),(0,[z27,z8,z3,z10,z5,z6]),(0,[z9,z1,z8,z200,z4,z6]),(0,[z9,z250,z8,z3,z345,z6]),(0,[z1,z8,z3,z1134,z4,z5]),(0,[z1,z8,z1135,z4,z5,z6]),(0,[z9,z45,z1,z3,z5,z35])],[(0,[z1,z366,z3,z67,z5,z6]),(0,[z9,z1,z808,z8,z5,z6]),(0,[z9,z1,z8,z3,z5,z887])],[(0,[z1,z8,z3,z1136,z5,z6]),(0,[z320,z8,z49,z3,z23,z5]),(0,[z1,z8,z3,z4,z64,z486]),(0,[z9,z1,z8,z3,z6,z391])],[(0,[z1,z1137,z8,z3,z5,z6]),(0,[z9,z1,z8,z3,z375,z6]),(0,[z8,z40,z4,z5,z414,z6]),(0,[z9,z1,z8,z97,z5,z6])],[],[(0,[z1,z8,z3,z176,z5,z6]),(0,[z1,z8,z1138,z4,z5,z6]),(0,[z9,z1,z8,z3,z5,z248]),(1,[z9,z1,z8,z74,z6])],[(0,[z1,z8,z3,z4,z1139,z6])],[(0,[z9,z99,z8,z3,z51,z6]),(0,[z317,z8,z3,z553,z4,z6]),(0,[z1,z698,z3,z4,z5,z221])],[(0,[z1,z8,z3,z4,z5,z1140]),(0,[z1,z8,z3,z1141,z5,z6]),(0,[z9,z1,z8,z3,z6,z410]),(0,[z1,z8,z55,z4,z367,z5]),(0,[z1,z8,z3,z166,z181,z18])],[(0,[z9,z1,z8,z633,z5,z6]),(0,[z1,z8,z44,z4,z5,z71]),(0,[z9,z1,z8,z3,z347,z6])],[(0,[z1,z8,z127,z4,z5,z540]),(0,[z1,z8,z1142,z4,z5,z6]),(0,[z1,z8,z4,z5,z1143,z6]),(0,[z1,z8,z3,z1144,z4,z5])]],
   [[(0,[z401,z8,z3,z4,z5,z6]),(0,[z678,z8,z3,z23,z5,z6]),(0,[z1,z8,z3,z4,z5,z1145]),(0,[z1146,z8,z3,z4,z5,z6]),(0,[z1147,z1,z3,z4,z5,z6])],[(0,[z320,z8,z313,z23,z5,z6]),(0,[z9,z99,z1,z8,z3,z485]),(0,[z1148,z1,z3,z4,z5,z6]),(0,[z9,z8,z3,z59,z5,z6]),(0,[z1,z8,z174,z66,z4,z5]),(0,[z1,z8,z1149,z4,z5,z6]),(0,[z1,z8,z1150,z4,z5,z6]),(0,[z9,z1,z11,z3,z5,z221]),(0,[z1,z11,z439,z3,z4,z5]),(0,[z9,z1,z366,z8,z3,z6])],[(0,[z1,z8,z44,z4,z5,z76]),(0,[z1,z8,z4,z46,z5,z477]),(0,[z1,z8,z159,z328,z5,z6])],[(0,[z99,z234,z1,z8,z3,z6]),(0,[z109,z8,z700,z3,z4,z5]),(0,[z1,z8,z1151,z4,z5,z6]),(0,[z1,z8,z3,z1152,z5,z292]),(0,[z9,z1,z8,z3,z230,z6])],[(0,[z1,z8,z1153,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1154]),(0,[z1,z8,z3,z1155,z5,z6])],[(0,[z1,z8,z995,z4,z5,z6]),(0,[z1,z8,z1156,z4,z5,z6]),(0,[z1,z8,z3,z1157,z4,z6]),(0,[z1,z8,z3,z4,z5,z1158])],[(0,[z1,z8,z3,z484,z18,z6]),(0,[z1,z1159,z3,z4,z5,z6]),(0,[z1160,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z5,z1161]),(0,[z8,z3,z18,z5,z1124,z6])],[(0,[z1,z8,z118,z3,z18,z5]),(0,[z9,z1,z8,z3,z4,z107]),(0,[z33,z8,z3,z4,z5,z319]),(0,[z9,z1,z8,z3,z607,z6]),(0,[z1,z8,z3,z225,z4,z5])],[(0,[z1,z8,z3,z4,z5,z1162]),(0,[z272,z8,z42,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1163]),(0,[z1,z8,z4,z1164,z5,z6]),(0,[z1,z8,z132,z20,z83,z5])],[(0,[z1,z8,z3,z4,z5,z117]),(0,[z320,z8,z3,z176,z5,z6]),(0,[z9,z1,z8,z42,z13,z6]),(0,[z1,z8,z252,z4,z5,z71]),(0,[z1,z8,z1165,z3,z4,z6]),(0,[z1,z8,z3,z1166,z5,z6]),(0,[z33,z1,z8,z44,z4,z5]),(0,[z1,z8,z18,z5,z155,z6]),(0,[z1,z8,z40,z18,z5,z6]),(1,[z1,z3,z4,z5,z896])],[(0,[z0,z767,z1,z8,z3,z6]),(0,[z9,z1,z8,z340,z3,z6]),(0,[z1,z8,z1167,z4,z5,z6]),(0,[z234,z1,z8,z3,z5,z6]),(0,[z45,z1,z8,z44,z4,z5]),(0,[z1,z8,z235,z4,z5,z6]),(0,[z1,z778,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1168,z6]),(0,[z9,z99,z1,z8,z200,z6]),(0,[z1,z3,z18,z5,z50,z6]),(0,[z9,z1,z8,z3,z5,z293])],[(0,[z1,z8,z3,z1169,z5,z6]),(0,[z9,z1,z8,z3,z46,z249])],[(0,[z1,z8,z3,z4,z5,z1170]),(0,[z1,z8,z3,z4,z5,z1171]),(0,[z9,z1,z8,z3,z703,z6])],[(0,[z1,z8,z3,z4,z1172,z6]),(0,[z1,z8,z3,z4,z5,z1173]),(0,[z1174,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z1175,z4,z5]),(0,[z1,z8,z79,z4,z334,z6]),(0,[z1,z8,z3,z1176,z5,z6]),(0,[z9,z1,z858,z8,z3,z5]),(0,[z8,z891,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z4,z633,z57,z5]),(0,[z1,z8,z264,z4,z5,z71]),(0,[z1,z8,z1177,z4,z5,z6])],[(0,[z9,z1,z8,z3,z374,z6]),(0,[z1,z8,z3,z4,z5,z1178])],[(0,[z1,z8,z3,z4,z5,z1179]),(0,[z9,z1,z8,z66,z5,z6]),(0,[z1,z8,z3,z4,z5,z1180]),(0,[z1,z8,z225,z4,z367,z5]),(0,[z1,z8,z3,z166,z5,z30])],[(0,[z1,z8,z3,z4,z5,z753]),(0,[z1,z8,z3,z86,z13,z6])],[(0,[z105,z8,z70,z4,z5,z6]),(0,[z1,z8,z1181,z3,z4,z5]),(0,[z1,z8,z1182,z4,z5,z6]),(0,[z1,z256,z8,z3,z5,z6]),(0,[z9,z272,z1,z8,z3,z6]),(0,[z1,z8,z3,z166,z4,z5]),(0,[z1,z8,z3,z18,z5,z953])],[(0,[z1,z8,z3,z1183,z5,z6]),(0,[z1,z8,z3,z4,z1184,z6]),(0,[z1,z8,z3,z4,z222,z6])],[(1,[z8,z3,z716,z5,z6]),(0,[z75,z8,z3,z5,z286,z6])],[(0,[z1,z8,z41,z327,z4,z5]),(0,[z320,z8,z3,z23,z5,z6]),(0,[z1,z8,z1185,z3,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1186]),(0,[z1,z8,z3,z268,z5,z6]),(0,[z9,z95,z1,z8,z315,z6]),(0,[z9,z1,z8,z3,z6,z281]),(0,[z1,z8,z181,z18,z335,z6])],[(0,[z1,z8,z3,z1187,z5,z6]),(0,[z1,z8,z3,z1188,z5,z6]),(0,[z1,z8,z924,z259,z5,z6]),(0,[z1,z8,z3,z1189,z4,z6])],[(0,[z519,z417,z1,z8,z3,z6]),(0,[z1,z8,z1190,z4,z5,z6])],[(0,[z9,z1,z8,z3,z6,z288]),(0,[z1,z78,z719,z4,z5,z6]),(0,[z1,z178,z719,z4,z5,z6]),(0,[z1,z8,z3,z5,z6,z867]),(0,[z1,z8,z20,z18,z5,z6])],[(0,[z1,z8,z132,z327,z4,z5]),(0,[z1,z8,z3,z4,z5,z1191]),(0,[z1,z8,z4,z5,z1192,z6]),(0,[z1,z8,z4,z5,z342,z6]),(0,[z9,z1,z8,z1193,z5,z6])],[(0,[z1194,z8,z3,z4,z5,z6]),(0,[z220,z1,z8,z4,z13,z6]),(0,[z1,z8,z3,z4,z5,z1195])],[(0,[z1,z8,z1099,z4,z5,z6]),(0,[z1,z8,z49,z313,z4,z5]),(0,[z1,z8,z276,z18,z5,z6]),(0,[z1,z8,z79,z4,z5,z279]),(0,[z9,z645,z1,z8,z3,z6]),(0,[z9,z1,z8,z5,z6,z762]),(0,[z1,z8,z1196,z4,z5,z6])],[(0,[z1,z8,z1197,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z833]),(0,[z317,z3,z168,z4,z5,z6]),(0,[z9,z1,z8,z3,z292,z6])]],
   [[(0,[z1,z8,z3,z4,z862,z6]),(0,[z1,z3,z168,z760,z5,z6])],[(0,[z1,z8,z3,z1198,z5,z6]),(0,[z99,z8,z4,z633,z51,z6]),(0,[z1,z8,z132,z126,z4,z5]),(0,[z1,z8,z3,z5,z292,z840]),(0,[z9,z290,z1,z8,z3,z6]),(0,[z1,z8,z3,z339,z5,z293]),(0,[z1,z8,z3,z12,z4,z198])],[(1,[z9,z1,z8,z200,z6]),(0,[z1,z8,z3,z4,z5,z1199]),(0,[z9,z1,z8,z3,z277,z6]),(0,[z1,z8,z3,z4,z1200,z6])],[(0,[z9,z1,z8,z3,z5,z182]),(0,[z186,z8,z700,z4,z5,z6]),(0,[z1201,z8,z3,z4,z5,z6]),(0,[z1,z8,z868,z4,z5,z6]),(0,[z1,z8,z4,z5,z1202,z6]),(0,[z1,z80,z256,z8,z3,z6])],[(0,[z1,z8,z1203,z3,z4,z5]),(0,[z1,z8,z1204,z3,z4,z5]),(0,[z9,z1,z8,z118,z3,z5]),(0,[z1,z8,z634,z4,z5,z14]),(0,[z1,z8,z3,z743,z5,z6])],[(0,[z9,z99,z27,z8,z3,z6]),(0,[z1,z8,z4,z1205,z5,z6]),(0,[z1,z719,z232,z4,z5,z6])],[],[(0,[z9,z1,z8,z3,z539,z6]),(0,[z1,z8,z454,z4,z13,z6]),(0,[z1,z8,z3,z181,z4,z249])],[(0,[z1,z385,z3,z168,z5,z6]),(0,[z219,z99,z3,z4,z5,z6])],[(0,[z1,z8,z3,z1206,z176,z5]),(0,[z317,z8,z174,z3,z4,z5]),(0,[z9,z95,z1,z202,z3,z6]),(0,[z1,z8,z3,z1207,z5,z6]),(0,[z1,z8,z3,z5,z303,z293])],[(0,[z8,z1208,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z4,z311]),(0,[z1,z8,z4,z5,z1209,z6])],[(0,[z1,z8,z3,z4,z5,z1210]),(0,[z205,z1,z8,z4,z5,z71]),(0,[z1,z8,z127,z4,z5,z201])],[(0,[z684,z8,z70,z4,z5,z6]),(0,[z1,z8,z3,z553,z259,z6]),(0,[z1,z8,z3,z5,z1211,z6]),(0,[z45,z1,z8,z264,z4,z5]),(0,[z9,z1,z8,z3,z873,z6]),(0,[z1,z8,z3,z323,z5,z6])],[(0,[z1,z8,z327,z4,z5,z6]),(0,[z1,z8,z4,z5,z1212,z6]),(0,[z1,z8,z3,z181,z18,z6]),(0,[z91,z8,z3,z5,z286,z6])],[(0,[z1,z8,z3,z18,z5,z298]),(0,[z1,z8,z106,z49,z4,z5]),(0,[z9,z519,z1,z8,z3,z6])],[(0,[z1,z8,z55,z126,z4,z5])]],
   [[(0,[z1,z8,z1213,z4,z5,z6]),(0,[z1,z8,z44,z4,z5,z6]),(0,[z1,z8,z1214,z4,z5,z6]),(0,[z1,z8,z143,z4,z5,z279]),(0,[z1,z8,z4,z5,z335,z293])],[(0,[z1,z8,z834,z4,z5,z6]),(0,[z1,z8,z1215,z3,z4,z5])],[(0,[z1,z8,z3,z4,z5,z485]),(0,[z1,z8,z944,z4,z5,z6]),(0,[z1,z8,z327,z4,z64,z5]),(0,[z109,z8,z3,z537,z4,z5]),(0,[z9,z1,z8,z3,z5,z477]),(0,[z9,z54,z1,z232,z5,z6]),(0,[z95,z1,z3,z4,z104,z60]),(0,[z1,z8,z3,z4,z5,z1216]),(0,[z1,z8,z156,z4,z607,z6])],[(0,[z186,z8,z42,z4,z5,z6]),(0,[z99,z234,z8,z3,z51,z6]),(0,[z1,z8,z126,z18,z5,z6]),(0,[z1,z8,z156,z4,z46,z279]),(0,[z1,z8,z34,z74,z153,z4])],[(0,[z1,z8,z346,z3,z4,z5]),(0,[z95,z1,z202,z3,z4,z6]),(0,[z1,z8,z3,z4,z64,z502]),(0,[z1,z8,z18,z5,z342,z6]),(0,[z1,z8,z12,z4,z367,z5])],[(0,[z9,z99,z19,z8,z3,z6]),(0,[z9,z109,z8,z3,z5,z111]),(0,[z1,z8,z3,z474,z5,z6])],[(0,[z99,z8,z3,z4,z147,z6]),(0,[z1,z8,z3,z4,z5,z1217]),(0,[z9,z1,z390,z8,z3,z6]),(0,[z1,z211,z202,z3,z5,z6]),(0,[z8,z3,z1218,z4,z5,z6]),(1,[z9,z1,z8,z335,z6])],[(0,[z1,z8,z228,z276,z4,z5]),(0,[z1,z8,z1193,z4,z5,z6]),(0,[z9,z1,z8,z212,z5,z6]),(0,[z1,z8,z156,z4,z46,z249]),(0,[z9,z465,z1,z8,z3,z6])],[(0,[z162,z1,z232,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z811]),(0,[z401,z3,z4,z69,z5,z6]),(0,[z1,z1042,z8,z3,z5,z6]),(0,[z1,z8,z127,z18,z5,z14])],[(0,[z1,z8,z3,z1219,z5,z6]),(0,[z9,z1,z8,z327,z5,z6]),(0,[z1,z8,z4,z46,z632,z6])],[(0,[z9,z1,z8,z3,z6,z388]),(0,[z1,z8,z1220,z4,z5,z6])],[(0,[z9,z1,z8,z228,z3,z5]),(0,[z1,z8,z3,z1221,z5,z6])],[(0,[z1,z8,z1222,z4,z5,z6]),(0,[z1223,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z178,z13,z6]),(0,[z9,z8,z3,z5,z414,z6])],[(0,[z1,z8,z1224,z3,z5,z6]),(0,[z9,z1,z8,z3,z627,z6]),(0,[z9,z1,z3,z5,z50,z6])],[(0,[z9,z1,z8,z3,z5,z298]),(0,[z33,z8,z3,z4,z5,z52]),(0,[z1,z8,z327,z4,z5,z221]),(0,[z1,z8,z77,z3,z4,z5]),(0,[z9,z1,z8,z126,z5,z6]),(0,[z1,z8,z3,z225,z18,z5])],[(0,[z1,z8,z1225,z4,z5,z6]),(0,[z1,z8,z3,z104,z62,z5]),(0,[z1,z8,z143,z328,z5,z6]),(0,[z1,z8,z3,z18,z5,z293]),(0,[z1,z8,z97,z18,z5,z6]),(0,[z1,z8,z1226,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z1227,z4,z5]),(0,[z1,z8,z1228,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z383])],[(0,[z1,z8,z3,z4,z5,z1229]),(0,[z1,z8,z34,z327,z4,z5]),(0,[z1,z8,z126,z4,z5,z111]),(0,[z1,z8,z3,z4,z64,z560])],[(0,[z1,z8,z264,z4,z5,z6]),(0,[z1,z8,z156,z328,z46,z6]),(0,[z9,z741,z1,z8,z3,z5]),(0,[z9,z1,z8,z3,z5,z989])],[],[(0,[z1,z8,z3,z4,z5,z1230]),(0,[z9,z1,z8,z3,z491,z6]),(0,[z219,z1,z4,z633,z5,z6]),(0,[z9,z1,z8,z43,z5,z6]),(0,[z9,z1,z8,z3,z6,z565])],[(0,[z1,z8,z3,z4,z5,z1231]),(0,[z1,z8,z965,z4,z5,z6]),(0,[z1,z8,z3,z1232,z5,z6]),(0,[z1,z8,z1233,z3,z259,z5])],[(0,[z1,z8,z34,z126,z4,z5]),(0,[z1,z8,z3,z873,z13,z6]),(0,[z37,z1,z8,z203,z5,z6])],[(0,[z68,z3,z4,z5,z163,z6]),(0,[z186,z1,z8,z41,z4,z5])],[(0,[z1,z8,z3,z4,z1234,z5]),(0,[z1,z8,z3,z4,z5,z756]),(0,[z1,z8,z18,z5,z335,z293]),(0,[z1,z8,z3,z166,z39,z5])],[(0,[z9,z1,z8,z3,z450,z6])],[(0,[z8,z3,z10,z176,z5,z6]),(0,[z1,z8,z1235,z4,z5,z6]),(0,[z186,z8,z41,z42,z4,z5]),(0,[z1,z8,z3,z1236,z4,z5]),(0,[z417,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z222,z412]),(0,[z9,z1,z8,z3,z6,z249]),(0,[z1,z8,z3,z166,z18,z5]),(0,[z678,z8,z3,z470,z5,z6]),(0,[z1,z8,z3,z18,z5,z940])],[(0,[z1,z8,z348,z18,z5,z6]),(0,[z1,z8,z1237,z4,z5,z6])],[(0,[z186,z1,z8,z346,z4,z5]),(0,[z1,z8,z143,z4,z5,z456])],[(0,[z9,z1,z8,z3,z516,z6]),(0,[z1,z8,z55,z4,z5,z477]),(0,[z1,z8,z4,z5,z1238,z6]),(0,[z1,z8,z3,z18,z5,z406])],[(0,[z1,z8,z3,z4,z5,z1239]),(0,[z1,z8,z93,z4,z350,z6]),(0,[z1240,z1,z8,z4,z5,z6])],[(0,[z1,z8,z4,z1241,z5,z6]),(0,[z1,z8,z4,z5,z777,z6])]],
   [[(0,[z1,z8,z22,z18,z5,z6]),(0,[z1,z8,z1242,z3,z5,z6]),(0,[z1,z841,z3,z4,z5,z6]),(0,[z1,z8,z3,z93,z222,z6]),(0,[z1,z8,z360,z4,z5,z71])],[(0,[z9,z1,z8,z3,z6,z448])],[(0,[z1,z8,z3,z1206,z4,z5]),(0,[z219,z3,z4,z345,z5,z6]),(0,[z95,z401,z3,z4,z5,z6]),(0,[z1,z8,z638,z3,z18,z6]),(0,[z1,z8,z472,z4,z5,z6]),(0,[z1,z8,z74,z18,z5,z6]),(0,[z1,z8,z132,z3,z4,z198])],[(0,[z1,z8,z3,z4,z5,z1243]),(0,[z1,z8,z1244,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1245]),(1,[z1,z8,z3,z743,z5])],[(0,[z1,z8,z43,z18,z5,z6]),(0,[z1,z8,z44,z153,z4,z5]),(0,[z1,z8,z235,z553,z4,z6]),(0,[z9,z1,z8,z229,z5,z6])],[(0,[z1,z8,z1246,z4,z5,z6]),(0,[z1,z8,z47,z18,z5,z6]),(1,[z9,z1,z8,z3,z249]),(0,[z1,z8,z1247,z4,z5,z6])],[(0,[z1,z8,z3,z18,z5,z182]),(0,[z1,z8,z3,z4,z1248,z6])],[(0,[z9,z1,z8,z3,z358,z6]),(0,[z1,z8,z3,z12,z421,z5]),(0,[z1,z8,z3,z1249,z4,z6]),(0,[z1,z8,z264,z4,z5,z76]),(0,[z1,z3,z4,z5,z6,z1250]),(0,[z1,z8,z132,z3,z5,z446])],[(0,[z1,z8,z93,z4,z5,z279]),(0,[z1,z8,z1251,z4,z5,z6])],[(0,[z1,z8,z55,z4,z5,z298]),(0,[z1,z8,z3,z104,z18,z5])],[(0,[z0,z3,z168,z10,z5,z6]),(0,[z1,z8,z1252,z4,z5,z6]),(0,[z1,z8,z3,z4,z1253,z6]),(0,[z1,z8,z3,z4,z5,z1254]),(0,[z75,z114,z1,z8,z3,z6]),(0,[z9,z95,z1,z8,z3,z6]),(0,[z9,z95,z1,z8,z3,z383]),(0,[z9,z1,z8,z40,z5,z6])],[(0,[z1,z8,z3,z4,z1255,z6]),(0,[z1,z8,z1256,z4,z5,z6]),(0,[z1,z8,z1037,z18,z5,z6])],[(0,[z1,z78,z170,z4,z5,z6]),(0,[z1,z8,z719,z4,z5,z6]),(0,[z1,z3,z719,z4,z5,z6]),(0,[z1,z8,z1257,z3,z4,z5])],[(0,[z81,z8,z42,z4,z5,z6]),(0,[z1,z385,z49,z3,z4,z5]),(0,[z109,z8,z3,z18,z5,z111]),(0,[z1,z8,z212,z4,z5,z6]),(0,[z1,z8,z212,z4,z5,z383]),(0,[z9,z312,z1,z8,z3,z6]),(0,[z1,z8,z3,z4,z222,z456]),(0,[z1,z8,z3,z1258,z5,z6]),(0,[z9,z1,z8,z3,z5,z406]),(0,[z1,z8,z287,z4,z5,z14])],[(0,[z767,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z1259,z4,z5]),(0,[z15,z19,z8,z3,z5,z6]),(0,[z1132,z1,z3,z4,z5,z6])],[(0,[z1,z8,z1260,z4,z5,z6]),(0,[z1,z8,z549,z3,z153,z4]),(0,[z1,z8,z224,z4,z5,z6]),(0,[z95,z1,z3,z4,z60,z6]),(0,[z95,z1,z3,z4,z60,z383])]],
   [[(0,[z54,z1,z393,z4,z5,z6]),(0,[z1,z106,z349,z4,z5,z6]),(0,[z1,z8,z346,z4,z5,z13]),(0,[z1,z8,z4,z1261,z5,z6])],[(0,[z1,z8,z1262,z4,z5,z6]),(0,[z317,z8,z3,z10,z5,z6]),(0,[z9,z1,z8,z3,z486,z6]),(0,[z1,z8,z3,z181,z303,z6])],[(0,[z9,z1,z8,z3,z508,z5]),(0,[z1,z3,z4,z5,z221,z896]),(0,[z1,z8,z3,z1152,z4,z5]),(0,[z9,z1,z8,z533,z3,z6]),(0,[z1,z8,z132,z4,z5,z342])],[(0,[z1,z8,z3,z4,z5,z1263]),(0,[z1,z8,z174,z3,z553,z4]),(0,[z1,z256,z8,z529,z3,z5])],[(0,[z1,z8,z3,z4,z5,z1264]),(0,[z1,z8,z1265,z4,z5,z6]),(0,[z1266,z1,z8,z3,z5,z6]),(0,[z1,z8,z146,z3,z153,z4]),(0,[z1,z8,z79,z4,z13,z6]),(0,[z1,z8,z3,z1267,z5,z6]),(0,[z1,z8,z12,z4,z5,z342])],[(0,[z1,z8,z1268,z4,z5,z6]),(0,[z1,z8,z4,z46,z56,z6]),(0,[z9,z1,z8,z3,z321,z6]),(0,[z1,z8,z3,z18,z5,z477]),(0,[z1,z8,z4,z5,z1269,z6]),(0,[z37,z9,z1,z8,z13,z6])],[(0,[z1,z3,z168,z176,z5,z6]),(0,[z1,z8,z3,z1270,z5,z6]),(0,[z9,z1,z8,z3,z57,z5]),(0,[z1,z8,z327,z12,z4,z5]),(0,[z1,z8,z1271,z4,z5,z6])],[(0,[z8,z3,z4,z5,z6,z1272]),(0,[z1,z8,z93,z328,z5,z6])],[(0,[z45,z1,z3,z4,z5,z426]),(0,[z1,z8,z3,z677,z18,z6]),(0,[z1,z8,z3,z18,z5,z1059]),(0,[z1,z8,z1081,z5,z303,z6])],[(0,[z1,z8,z48,z4,z5,z240]),(0,[z1,z8,z3,z4,z1273,z6]),(0,[z1,z8,z1274,z3,z4,z5]),(0,[z1,z8,z143,z4,z350,z6])],[(0,[z1,z1275,z3,z4,z5,z6]),(0,[z1,z8,z1276,z3,z4,z5]),(0,[z1,z8,z178,z4,z5,z477]),(0,[z1,z8,z346,z3,z18,z5]),(0,[z1,z8,z82,z3,z18,z6]),(1,[z1,z8,z3,z4,z869])],[(0,[z1,z8,z1277,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1278]),(0,[z1,z8,z4,z5,z1279,z6]),(0,[z1,z8,z82,z3,z6,z30])],[(1,[z767,z1,z8,z3,z6]),(0,[z54,z1,z232,z4,z5,z100]),(0,[z1,z8,z3,z4,z5,z279]),(0,[z1,z8,z3,z18,z5,z978])],[(0,[z566,z9,z1,z8,z3,z6]),(0,[z9,z1,z8,z3,z510,z6]),(0,[z99,z8,z200,z4,z51,z6]),(0,[z1,z8,z327,z4,z5,z52]),(0,[z1,z8,z55,z327,z4,z5]),(0,[z317,z8,z3,z18,z5,z6]),(0,[z9,z1,z8,z1280,z5,z6]),(0,[z1,z8,z3,z153,z4,z597])],[(0,[z9,z1,z8,z3,z173,z6]),(0,[z1281,z1,z8,z3,z5,z6]),(0,[z1,z8,z66,z553,z4,z6]),(0,[z1,z8,z315,z4,z5,z311]),(0,[z9,z1,z8,z82,z3,z6])],[(0,[z1,z8,z4,z5,z1282,z6]),(0,[z9,z1,z8,z204,z5,z6]),(0,[z9,z1,z8,z3,z194,z6]),(0,[z1,z8,z4,z1283,z5,z6])]],
   [[(0,[z1,z8,z1284,z4,z5,z6]),(0,[z45,z1,z63,z3,z4,z5]),(0,[z1,z8,z4,z5,z6,z1285]),(0,[z1,z8,z55,z4,z5,z787])],[(0,[z1,z8,z4,z633,z5,z6]),(0,[z320,z3,z349,z23,z5,z6]),(0,[z91,z114,z1,z8,z3,z6]),(0,[z1,z8,z1131,z3,z463,z5]),(0,[z1,z8,z1286,z3,z5,z6]),(0,[z1,z8,z444,z66,z4,z5]),(0,[z1,z8,z4,z5,z1287,z6])],[(0,[z8,z3,z716,z4,z5,z6])],[(0,[z32,z9,z1,z8,z3,z6]),(0,[z1,z8,z3,z508,z4,z5]),(0,[z9,z1,z8,z49,z3,z5]),(0,[z250,z234,z1,z8,z3,z6]),(0,[z1,z8,z1288,z4,z5,z6]),(0,[z1,z8,z166,z4,z5,z335])],[(0,[z1,z8,z3,z4,z5,z1289]),(0,[z1,z8,z3,z508,z173,z4]),(0,[z1,z8,z200,z181,z4,z6]),(0,[z1,z8,z77,z3,z18,z5]),(0,[z1,z8,z93,z4,z5,z456]),(0,[z1,z8,z3,z86,z46,z6]),(0,[z9,z1,z8,z203,z46,z6]),(0,[z1,z8,z3,z4,z198,z6])],[(0,[z1,z8,z41,z156,z4,z5]),(0,[z1,z8,z3,z1290,z5,z6]),(0,[z1,z387,z3,z4,z5,z221]),(0,[z1,z8,z3,z4,z5,z412])],[(0,[z1,z8,z1291,z4,z5,z6]),(0,[z1,z8,z1292,z4,z5,z6]),(0,[z1,z8,z178,z4,z5,z298]),(0,[z1,z8,z1293,z4,z5,z6])],[(0,[z1,z1294,z3,z4,z5,z6]),(0,[z1,z11,z3,z18,z5,z221]),(0,[z1,z8,z3,z12,z5,z30])],[(0,[z1295,z1,z3,z4,z5,z6]),(0,[z9,z1,z8,z5,z335,z6]),(0,[z1,z8,z3,z1144,z18,z5])],[(0,[z1,z8,z3,z18,z5,z325]),(0,[z1,z8,z313,z173,z4,z6]),(0,[z9,z401,z8,z3,z5,z6]),(0,[z1,z8,z156,z4,z777,z6])],[(0,[z1,z8,z106,z173,z4,z6])],[(0,[z301,z8,z3,z10,z5,z6]),(0,[z1,z8,z3,z181,z4,z107]),(0,[z1,z8,z3,z328,z5,z6]),(0,[z9,z254,z1,z8,z3,z6])],[(0,[z1,z78,z8,z41,z4,z5]),(0,[z1,z8,z3,z4,z1296,z6]),(0,[z8,z3,z716,z23,z5,z6]),(0,[z54,z1,z232,z18,z5,z6]),(0,[z95,z1,z212,z4,z60,z6]),(0,[z9,z1,z8,z3,z273,z6])],[(0,[z162,z1,z3,z4,z5,z35]),(0,[z1,z8,z18,z5,z1269,z6])],[(0,[z1,z8,z3,z1297,z5,z6]),(0,[z1,z8,z1298,z4,z5,z6]),(0,[z9,z1,z8,z34,z3,z14])],[(0,[z1,z8,z3,z4,z5,z1299]),(0,[z1,z8,z1300,z3,z4,z5])]],
   [[(0,[z417,z1,z8,z3,z18,z6]),(0,[z45,z1,z3,z4,z515,z5]),(0,[z1,z8,z203,z4,z46,z6]),(0,[z1,z8,z1301,z4,z5,z6])],[(0,[z105,z8,z4,z408,z5,z6]),(0,[z1,z8,z156,z4,z358,z6]),(0,[z1,z3,z1302,z4,z5,z6]),(0,[z54,z1,z719,z4,z5,z6]),(0,[z1,z78,z8,z346,z4,z5]),(0,[z9,z1,z8,z3,z221,z76]),(0,[z1,z8,z159,z18,z5,z6]),(0,[z1,z8,z3,z18,z6,z831])],[(0,[z186,z8,z782,z4,z5,z6]),(0,[z1,z8,z1303,z4,z5,z6]),(0,[z1,z8,z315,z18,z5,z6])],[(0,[z1,z8,z1304,z3,z5,z6]),(0,[z1,z8,z1305,z3,z5,z6]),(0,[z1,z8,z18,z5,z1279,z6]),(0,[z1,z8,z4,z5,z1306,z6])],[(0,[z9,z1,z8,z432,z3,z6]),(0,[z1,z8,z3,z1307,z5,z6])],[(0,[z1,z8,z3,z1308,z5,z6]),(0,[z1,z8,z3,z18,z5,z240]),(0,[z1,z8,z1309,z3,z4,z5]),(0,[z1,z8,z204,z4,z5,z107]),(0,[z1,z8,z1310,z3,z4,z5]),(0,[z9,z1,z8,z367,z5,z6])],[(0,[z0,z690,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z4,z293])],[(0,[z0,z2,z3,z18,z5,z6]),(0,[z1,z8,z3,z4,z5,z1311]),(0,[z1,z8,z1312,z4,z5,z6]),(0,[z1,z276,z4,z5,z50,z6])],[(0,[z8,z782,z42,z4,z5,z6]),(0,[z1,z8,z1313,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z456]),(0,[z9,z217,z1,z8,z3,z6])],[(0,[z1,z8,z3,z4,z5,z1314]),(0,[z9,z1,z8,z3,z5,z325]),(0,[z1,z8,z3,z553,z4,z6]),(0,[z1,z8,z1315,z4,z5,z6])],[(0,[z219,z1,z3,z18,z5,z6]),(0,[z1091,z8,z3,z18,z5,z6])],[(0,[z1,z8,z47,z4,z5,z248]),(0,[z1,z473,z3,z4,z5,z35]),(0,[z9,z33,z1,z8,z34,z3]),(0,[z54,z1,z346,z232,z4,z5]),(0,[z8,z3,z4,z1316,z5,z6]),(0,[z1,z8,z1317,z3,z4,z5]),(0,[z1,z8,z5,z292,z335,z6])],[(0,[z1,z8,z1318,z3,z5,z6]),(0,[z1,z8,z3,z793,z259,z5]),(0,[z9,z1,z8,z34,z3,z71])],[(0,[z8,z3,z4,z5,z833,z111]),(0,[z1,z8,z1319,z3,z5,z6]),(0,[z1320,z1,z8,z3,z4,z6]),(0,[z1,z8,z1321,z4,z5,z6])],[(0,[z1,z3,z4,z5,z6,z1322]),(0,[z17,z417,z1,z8,z3,z6]),(0,[z1,z8,z3,z153,z4,z626]),(0,[z1,z8,z3,z18,z5,z1098])],[(0,[z1,z8,z3,z1323,z5,z6]),(0,[z54,z1,z471,z4,z5,z6]),(0,[z1,z8,z3,z838,z4,z5])]],
   [[],[(0,[z9,z1,z8,z3,z5,z117]),(0,[z1,z3,z4,z799,z60,z6]),(0,[z1,z8,z1324,z4,z5,z6]),(0,[z9,z1,z8,z3,z6,z831])],[(0,[z1,z8,z3,z4,z5,z1325]),(0,[z1,z8,z3,z1326,z5,z6]),(0,[z1,z8,z1327,z4,z5,z6]),(0,[z8,z1328,z3,z4,z5,z6]),(0,[z1,z8,z3,z181,z292,z6]),(0,[z1,z8,z3,z5,z1329,z6])],[(0,[z186,z1,z8,z225,z4,z5]),(0,[z9,z99,z1,z8,z3,z107]),(0,[z1,z8,z3,z4,z5,z1330]),(0,[z1,z8,z1331,z4,z5,z6])],[(0,[z98,z9,z1,z8,z3,z6]),(0,[z1,z211,z3,z444,z67,z5]),(0,[z8,z3,z4,z5,z6,z1332]),(0,[z220,z9,z1,z8,z13,z6])],[(0,[z9,z1,z8,z48,z5,z6]),(0,[z9,z1,z8,z3,z5,z240]),(0,[z54,z1,z77,z232,z4,z5]),(0,[z1,z8,z3,z4,z5,z1333])],[(0,[z1,z3,z268,z5,z50,z6]),(0,[z1,z8,z3,z4,z1334,z5]),(0,[z9,z1,z8,z46,z13,z6])],[(0,[z8,z1030,z3,z4,z5,z6]),(0,[z1072,z1,z8,z4,z5,z6]),(0,[z1,z8,z82,z20,z4,z6])],[(0,[z8,z3,z4,z345,z862,z6]),(0,[z1,z8,z1335,z3,z4,z6]),(0,[z9,z1,z8,z3,z315,z6])],[(0,[z9,z440,z1,z8,z3,z6]),(0,[z1,z8,z4,z5,z1336,z6]),(0,[z1,z210,z232,z4,z5,z6]),(0,[z261,z8,z3,z4,z5,z52]),(0,[z1,z1337,z8,z3,z5,z6]),(0,[z1,z8,z132,z83,z5,z342]),(0,[z1,z8,z82,z4,z342,z6])],[(0,[z0,z1030,z3,z4,z5,z6]),(0,[z0,z3,z591,z4,z5,z6]),(0,[z1,z3,z349,z4,z5,z6]),(0,[z45,z1,z3,z4,z5,z35]),(0,[z1,z8,z4,z367,z5,z35])],[(0,[z9,z1,z415,z8,z3,z6]),(0,[z1338,z8,z3,z4,z5,z6]),(0,[z1,z8,z4,z5,z787,z71])],[(0,[z8,z3,z59,z4,z5,z6]),(0,[z1,z1339,z3,z4,z5,z6]),(0,[z45,z1,z264,z4,z5,z35]),(0,[z9,z1,z8,z3,z222,z6])],[(0,[z1,z8,z41,z4,z5,z71]),(0,[z1,z8,z3,z4,z1340,z5]),(0,[z1,z8,z952,z4,z5,z6]),(0,[z1,z8,z3,z18,z636,z6]),(0,[z1,z8,z3,z181,z4,z311]),(0,[z1,z11,z8,z264,z4,z5])],[(0,[z1,z8,z3,z4,z5,z1341]),(0,[z1,z8,z3,z4,z5,z1342]),(0,[z9,z1,z8,z3,z6,z107]),(0,[z1,z8,z1343,z4,z5,z6])],[(0,[z1,z8,z1344,z4,z5,z6]),(0,[z1,z8,z3,z4,z1345,z6]),(0,[z9,z1,z8,z127,z46,z6])]],
   [[(0,[z1,z8,z1346,z4,z5,z6]),(0,[z1,z8,z3,z1347,z5,z6]),(0,[z9,z1,z8,z3,z601,z6]),(0,[z1348,z1,z8,z3,z4,z6]),(0,[z9,z925,z1,z8,z3,z5])],[(0,[z9,z1,z3,z349,z5,z6]),(0,[z1,z8,z313,z18,z5,z6]),(0,[z1,z8,z1349,z4,z5,z6]),(0,[z9,z1,z8,z3,z606,z6]),(0,[z9,z936,z1,z8,z3,z5])],[(0,[z9,z186,z8,z42,z5,z6]),(0,[z1,z8,z106,z18,z5,z6]),(0,[z1,z8,z1350,z4,z5,z6]),(0,[z9,z1,z8,z3,z395,z6]),(0,[z1,z8,z1233,z3,z4,z5]),(0,[z1,z8,z237,z749,z5,z6]),(0,[z9,z1,z8,z79,z13,z6])],[(0,[z1,z8,z1351,z4,z5,z6]),(0,[z1,z8,z1352,z4,z5,z6]),(0,[z9,z1,z8,z5,z183,z6]),(0,[z1,z8,z957,z4,z5,z6])],[(0,[z1353,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z57,z18,z5]),(0,[z1,z3,z4,z5,z6,z1354]),(0,[z250,z8,z3,z345,z18,z6]),(0,[z109,z1,z8,z44,z4,z5]),(0,[z1,z8,z1280,z4,z5,z6])],[(0,[z1,z1355,z3,z4,z5,z6]),(0,[z1,z8,z3,z1356,z5,z6]),(0,[z1,z8,z3,z4,z350,z6]),(0,[z1,z8,z3,z4,z5,z1357])],[(0,[z1,z8,z3,z4,z1358,z6])],[(0,[z1,z8,z3,z4,z5,z1359]),(0,[z401,z8,z3,z4,z104,z5]),(0,[z1,z8,z3,z328,z5,z279]),(0,[z1,z742,z8,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1360,z5]),(0,[z99,z8,z3,z4,z57,z51]),(0,[z1043,z8,z3,z4,z5,z6])],[(0,[z9,z1,z8,z106,z5,z6]),(0,[z1,z8,z3,z508,z18,z5]),(1,[z9,z1,z8,z3,z107]),(0,[z1,z8,z3,z1361,z5,z6]),(1,[z8,z3,z4,z5,z833]),(0,[z1,z8,z264,z153,z4,z5])],[(0,[z1,z8,z348,z4,z5,z182]),(0,[z99,z8,z3,z18,z51,z6]),(0,[z1,z8,z1362,z3,z4,z5]),(0,[z1,z8,z1363,z4,z5,z6])],[(0,[z1,z8,z1364,z4,z5,z6]),(0,[z1,z8,z1365,z3,z4,z5]),(0,[z1,z8,z3,z4,z5,z1366]),(0,[z45,z1,z3,z4,z5,z896])],[(0,[z1,z8,z4,z1367,z5,z6]),(0,[z1,z8,z3,z4,z5,z1368]),(0,[z9,z1,z8,z3,z506,z6]),(0,[z1,z8,z3,z12,z5,z364])],[(0,[z1,z8,z3,z1369,z5,z6]),(0,[z1,z11,z3,z4,z5,z289]),(0,[z1,z8,z3,z12,z39,z5])],[(0,[z1,z8,z132,z82,z3,z6])],[(0,[z767,z1,z8,z3,z176,z6]),(0,[z1,z8,z3,z1370,z4,z6]),(0,[z114,z320,z1,z8,z3,z6]),(0,[z1,z8,z3,z4,z5,z1371]),(0,[z1,z8,z3,z1372,z5,z6]),(0,[z9,z1,z8,z3,z74,z6]),(0,[z1,z8,z1133,z18,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 496) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 496).take 494) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 990).take 392) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1382)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [496, 494, 392] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 124).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 124).take 125).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 249).take 117).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 366).take 120).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 486).take 26).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [124, 125, 117, 120, 26] = true :=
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

end PEqualNP.Outside.L_meta_83537

theorem PEqualNP.Outside.L_meta_83537 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3938511040 * 2 ^ 32 + 3904940160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3938511040 * 2 ^ 32 + 3904940160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83537.solve