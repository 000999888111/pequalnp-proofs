import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87937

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
  Nat.testBit (3941264008 * 2 ^ 32 + 3940608000) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x2001584db0bc386c#64 ++ 0x080056136c2f0e1b#64 ++ 0xfce3f8fff3fc78fd#64 ++ 0xbf38fe3ffcff1e3f#64 : BitVec 256),
   (0x014cc322d58d8b15#64 ++ 0x005330c8b56362c5#64 ++ 0x7f5cc723fd8f8f1e#64 ++ 0xdfd731c8ff63e3c7#64 : BitVec 256),
   (0x0a9705c38a06dda0#64 ++ 0x82a5c170e281b768#64 ++ 0xbf9f07c38e0fffe3#64 ++ 0xefe7c1f0e383fff8#64 : BitVec 256),
   (0x07e006b40f5006d8#64 ++ 0x41f801ad03d401b6#64 ++ 0xefe007fc0ff00ffc#64 ++ 0xfbf801ff03fc03ff#64 : BitVec 256),
   (0x97fae8000feb6000#64 ++ 0x25feba0003fad800#64 ++ 0x37fff8000ffff003#64 ++ 0x0dfffe0003fffc00#64 : BitVec 256),
   (0x5bffb7fb60000000#64 ++ 0x16ffedfed8000000#64 ++ 0x3bfffffff0000000#64 ++ 0x0efffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [9, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z1 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z2 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z3 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xc400000003fc78fd 0xb100000000ff1e3f

def z4 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z5 : W := mkw 0x96b228000a626000 0x25ac8a0002989800 0x00a3380002707001 0x0028ce00009c1c00

def z6 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z7 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x3bfffffff0000000 0x0efffffffc000000

def z8 : W := mkw 0x9568a00005410000 0x255a280001504000 0x0000000000000000 0x0000000000000000

def z9 : W := mkw 0x0000480000a82000 0x00001200002a0800 0x0060f80001f00000 0x00183e00007c0000

def z10 : W := mkw 0x06a004940a5004c8 0x41a8012502940132 0x80a000dc027000e0 0x20280037009c0038

def z11 : W := mkw 0x0004010200008100 0x0001004080002040 0x031c07000c038702 0x40c701c00300e1c0

def z12 : W := mkw 0x00004000908c0804 0x0000100024230201 0x44000000018c081c 0x9100000000630207

def z13 : W := mkw 0x27e15efdbffc3efc 0x49f857bf6fff0fbf 0xffe3fffffffc7ffd 0xfff8ffffffff1fff

def z14 : W := mkw 0x240048049ffc3efc 0x4900120127ff0fbf 0xc40000000ffc7ffd 0xf100000003ff1fff

def z15 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xd403f803f3fc78fd 0xb500fe00fcff1e3f

def z16 : W := mkw 0x101aa00000000000 0x0406a80000000000 0x101ff80000000000 0x0407fe0000000000

def z17 : W := mkw 0x000c810240000000 0x0003204090000000 0x101cc003f0000000 0x04073000fc000000

def z18 : W := mkw 0x2bdfdfefffbffffd 0x8af7f7fbffefffff 0xffffffffffffffff 0xffffffffffffffff

def z19 : W := mkw 0x06a004940a5004c8 0x41a8012502940132 0xafa007dc0e700fe0 0xebe801f7039c03f8

def z20 : W := mkw 0x597fb37b60000000 0x165fecded8000000 0x107ff83ff0000000 0x041ffe0ffc000000

def z21 : W := mkw 0x7bfffffbf0ac3824 0x1efffffefc2b0e09 0x3bfffffff00c7001 0x0efffffffc031c00

def z22 : W := mkw 0x0bdf87e3cf07dfb1 0x82f7e1f8f3c1f7ec 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z23 : W := mkw 0x0000000000000000 0x0000000000000000 0xac8000c0020008e0 0xab20003000800238

def z24 : W := mkw 0x97faeeb00feb6690 0x65febbac03fad9a4 0x37ffff000ffff703 0x4dffffc003fffdc0

def z25 : W := mkw 0x07e000000f400000 0x01f8000003d00000 0x27e000000ff00000 0x09f8000003fc0000

def z26 : W := mkw 0x5fffb7fb6f400000 0x17ffedfedbd00000 0x3ffffffffff00000 0x0ffffffffffc0000

def z27 : W := mkw 0x516cf33af58d8b15 0x145b3ccebd6362c5 0x7f7cff3ffd8f8f1e 0xdfdf3fcfff63e3c7

def z28 : W := mkw 0x0004010280048900 0x00010040a0012240 0x3f1c07038c0f8f02 0xcfc701c0e303e3c0

def z29 : W := mkw 0x0a9304c10a0254a0 0x82a4c13042809528 0x808300c0020070e1 0x2020c03000801c38

def z30 : W := mkw 0x07e046b49fdc0edc 0x41f811ad27f703b7 0xffe0c7fffffc0ffc 0xfff831ffffff03ff

def z31 : W := mkw 0x00004000908c0804 0x0000100024230201 0x7c40c023f18c081c 0x9f103008fc630207

def z32 : W := mkw 0x214ddb6ff5bdbb7d 0x085376dbfd6f6edf 0xffffffffffffffff 0xffffffffffffffff

def z33 : W := mkw 0x06a006b40a5006d8 0x41a801ad029401b6 0xc8a007fc02700ffc 0xf22801ff009c03ff

def z34 : W := mkw 0x2ff75fffbffefffc 0xcbfdd7ffefffbfff 0xffffffffffffffff 0xffffffffffffffff

def z35 : W := mkw 0x000006b4001006d8 0x400001ad000401b6 0xc80007fc00000ffc 0xf20001ff000003ff

def z36 : W := mkw 0x20015849b0ac3824 0x080056126c2b0e09 0x1003f803f00c7001 0x0400fe00fc031c00

def z37 : W := mkw 0xdfffb7fb6f434000 0x37ffedfedbd0d000 0x3bfffffffc038002 0x0effffffff00e000

def z38 : W := mkw 0x0148c80005a92000 0x00523200016a4800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z39 : W := mkw 0x07ec87b64f5187d9 0x41fb21ed93d461f6 0xeffc07fc0ff38ffe 0xfbff01ff03fce3ff

def z40 : W := mkw 0x095fc363d58fdb35 0x8257f0d8f563f6cd 0x7f5fc723fd8fff1f 0xdfd7f1c8ff63ffc7

def z41 : W := mkw 0x0148c000958d8b15 0x00523000256362c5 0x775cc0000d8f8f1e 0xddd730000363e3c7

def z42 : W := mkw 0x5abfb5db60000000 0x16afed76d8000000 0x10bff8dff0000000 0x042ffe37fc000000

def z43 : W := mkw 0x028004800a000480 0x00a0012002800120 0x808000c0020000e0 0x2020003000800038

def z44 : W := mkw 0x014c832245018311 0x005320c8914060c4 0x031c07000c038702 0x40c701c00300e1c0

def z45 : W := mkw 0x97feeb22dfefeb15 0x25ffbac8b7fbfac5 0x7fffff23ffffff1f 0xdfffffc8ffffffc7

def z46 : W := mkw 0x028004800a000480 0x00a0012002800120 0xaf8007c00e000fe0 0xebe001f0038003f8

def z47 : W := mkw 0x9568e80005e92000 0x255a3a00017a4800 0x0060f80001f00000 0x00183e00007c0000

def z48 : W := mkw 0x0001004180041820 0x0000401060010608 0xbc8300c3820c78e1 0xaf20c030e0831e38

def z49 : W := mkw 0x2a975dcfbabefdec 0x8aa5d773eeafbf7b 0xffffffffffffffff 0xffffffffffffffff

def z50 : W := mkw 0x056002340f5006d8 0x4158008d03d401b6 0xc460003c0ff00ffc 0xf118000f03fc03ff

def z51 : W := mkw 0x0000000000000000 0x0000000000000000 0x28e000fc00000000 0x0a38003f00000000

def z52 : W := mkw 0x0001104920000000 0x0000441248000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z53 : W := mkw 0x13faa00000000000 0x04fea80000000000 0x031c000000000000 0x00c7000000000000

def z54 : W := mkw 0x040000040a5004c8 0x4100000102940132 0x80000000027000e0 0x20000000009c0038

def z55 : W := mkw 0x5ab2249000000000 0x16ac892400000000 0x0000000000000000 0x0000000000000000

def z56 : W := mkw 0x9eb32cc10a6274a0 0xa7accb3042989d28 0x80a338c0027070e1 0x2028ce30009c1c38

def z57 : W := mkw 0x956ceb22d5edab15 0x255b3ac8b57b6ac5 0x7f7cff23fdff8f1e 0xdfdf3fc8ff7fe3c7

def z58 : W := mkw 0x0000000005018311 0x00000000014060c4 0x000000000c038702 0x400000000300e1c0

def z59 : W := mkw 0x03ccc7a2df8d8f95 0x00f331e8b7e363e5 0xffdcc7e3ff8f8ffe 0xfff731f8ffe3e3ff

def z60 : W := mkw 0x040000040f5006d8 0x4100000103d401b6 0xc40000000ff00ffc 0xf100000003fc03ff

def z61 : W := mkw 0x581fb14b60000000 0x1607ec52d8000000 0x101ff803f0000000 0x0407fe00fc000000

def z62 : W := mkw 0x081705c38006dda0 0x8205c170e001b768 0x981f07c3800fffe3 0xe607c1f0e003fff8

def z63 : W := mkw 0x0000000400100048 0x0000000100040012 0xece000fc03f008fc 0xbb38003f00fc023f

def z64 : W := mkw 0x081701438006d920 0x8205c050e001b648 0x101f0003800ff003 0x0407c000e003fc00

def z65 : W := mkw 0x5568b23c65500258 0x555a2c8f19540096 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z66 : W := mkw 0x0a9605828a06dda0 0x82a58160a281b768 0x871c07000e0fffe3 0xe1c701c00383fff8

def z67 : W := mkw 0x0148c22055890215 0x0052308815624085 0x4040c0207180001c 0x101030081c600007

def z68 : W := mkw 0x2001184d20303068 0x08004613480c0c1a 0x80a338dc027070e1 0x2028ce37009c1c38

def z69 : W := mkw 0x014c832240000000 0x005320c890000000 0x3b5cc723f0000000 0x0ed731c8fc000000

def z70 : W := mkw 0x5ab334d920000000 0x16accd3648000000 0x00a338dc00000000 0x0028ce3700000000

def z71 : W := mkw 0x0000100820000000 0x0000040208000000 0x0060f83c70000000 0x00183e0f1c000000

def z72 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x0b1c07fff0000000 0x02c701fffc000000

def z73 : W := mkw 0x07e006b00f400690 0x41f801ac03d001a4 0x030007000c000700 0x40c001c0030001c0

def z74 : W := mkw 0x5fffb7fb6f400690 0x57ffedfedbd001a4 0x3bfffffffc000700 0x4effffffff0001c0

def z75 : W := mkw 0x516cb33a60000000 0x145b2cce98000000 0x3b7cff3ff0000000 0x0edf3fcffc000000

def z76 : W := mkw 0x5bffb7fb65018311 0x16ffedfed94060c4 0x3bfffffffc038702 0x4effffffff00e1c0

def z77 : W := mkw 0x5bffb7fbe006d920 0x96ffedfef801b648 0x3bfffffff00ff003 0x0efffffffc03fc00

def z78 : W := mkw 0x2000480090ac3824 0x08001200242b0e09 0x00000000000c7001 0x0000000000031c00

def z79 : W := mkw 0x9568ea3405f92258 0x655a3a8d017e4896 0x4060f83c01f0001c 0x10183e0f007c0007

def z80 : W := mkw 0x97faeeb40ffb66d8 0x65febbad03fed9b6 0xfffffffc0fffffff 0xffffffff03ffffff

def z81 : W := mkw 0x00011049a0041820 0x0000441268010608 0xbce3f8fff20c78e1 0xaf38fe3ffc831e38

def z82 : W := mkw 0x957ae80005eb6000 0x255eba00017ad800 0x107ff80001fff003 0x041ffe00007ffc00

def z83 : W := mkw 0x0a9705c38006d920 0x82a5c170e001b648 0x3b9f07c3800ff003 0x0ee7c1f0e003fc00

def z84 : W := mkw 0x2001584dbabefdec 0x880056136eafbf7b 0xfce3f8ffffffffff 0xff38fe3fffffffff

def z85 : W := mkw 0x2001584d30b8306c 0x080056134c2e0c1b 0xc0e3f8fc73f070fd 0x3038fe3f1cfc1c3f

def z86 : W := mkw 0x2005136ff0149b7d 0x080144dbfc0526df 0xc80007fff0000ffc 0xf20001fffc0003ff

def z87 : W := mkw 0x2a975dcbbaaefda4 0x8aa5d772eeabbf69 0xbf9fffc3fe0fffe3 0xefe7fff0ff83fff8

def z88 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z89 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0x90a3f8dff27c70e1 0x2428fe37fc9f1c38

def z90 : W := mkw 0x000c810240018101 0x0003204090006040 0x001c000000038002 0x000700000000e000

def z91 : W := mkw 0x0a9715cb20000000 0x02a5c572c8000000 0x3bfffffff0000000 0x0efffffffc000000

def z92 : W := mkw 0x014c832245018311 0x005320c8914060c4 0x3b5cc723fc038702 0x4ed731c8ff00e1c0

def z93 : W := mkw 0xdffffffb6feb6000 0x37fffffedbfad800 0x3ffffffffffff003 0x0ffffffffffffc00

def z94 : W := mkw 0x901ae80000ab6000 0x2406ba00002ad800 0x101ff800000ff003 0x0407fe000003fc00

def z95 : W := mkw 0x0001004180041820 0x0000401060010608 0x880000c3800008e0 0xa2000030e0000238

def z96 : W := mkw 0x7bfffffffabefdec 0x9efffffffeafbf7b 0xffffffffffffffff 0xffffffffffffffff

def z97 : W := mkw 0x0140022005000210 0x0050008801400084 0x6f4007200d800f1c 0xdbd001c8036003c7

def z98 : W := mkw 0x96bae8000aeb6000 0x25aeba0002bad800 0x10bff800027ff003 0x042ffe00009ffc00

def z99 : W := mkw 0x07ecc7b6dfdd8fdd 0x41fb31edb7f763f7 0xfffcc7ffffff8ffe 0xffff31ffffffe3ff

def z100 : W := mkw 0x5bfff7fbf58d8b15 0x16fffdfefd6362c5 0x7ffffffffd8f8f1e 0xdfffffffff63e3c7

def z101 : W := mkw 0x7ab37cddb0bc386c 0x1eacdf376c2f0e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z102 : W := mkw 0x941ae8000feb6000 0x2506ba0003fad800 0x141ff8000ffff003 0x0507fe0003fffc00

def z103 : W := mkw 0x5168b23860000000 0x145a2c8e18000000 0x0060f83c70000000 0x00183e0f1c000000

def z104 : W := mkw 0x596db7fb60000000 0x165b6dfed8000000 0x0860fffff0000000 0x02183ffffc000000

def z105 : W := mkw 0x27e04eb49ffc3efc 0x49f813ad27ff0fbf 0xefe007fc0ffc7ffd 0xfbf801ff03ff1fff

def z106 : W := mkw 0x4fe517ff6f5006d8 0x53f945ffdbd401b6 0xefe007fffff00ffc 0xfbf801fffffc03ff

def z107 : W := mkw 0x0000000400100048 0x0000000100040012 0x80a000dc027000e0 0x20280037009c0038

def z108 : W := mkw 0x00044322d58d8b15 0x000110c8b56362c5 0x4c000723fd8f8f1e 0xd30001c8ff63e3c7

def z109 : W := mkw 0xa401584dbfff786c 0x290056136fffde1b 0xfce3f8fffffff8ff 0xbf38fe3ffffffe3f

def z110 : W := mkw 0x5008b00860000000 0x14022c0218000000 0x0000f80070000000 0x00003e001c000000

def z111 : W := mkw 0x929ae8000aab6000 0x24a6ba0002aad800 0x379ff8000e0ff003 0x0de7fe000383fc00

def z112 : W := mkw 0x0001004100000000 0x0000401040000000 0x388300c380000000 0x0e20c030e0000000

def z113 : W := mkw 0x9fffedc38feffda0 0xa7fffb70e3fbff68 0xbfffffc38fffffe3 0xeffffff0e3fffff8

def z114 : W := mkw 0x1bffa5c38a06dda0 0x86ffe970e281b768 0xbfffffc38e0fffe3 0xeffffff0e383fff8

def z115 : W := mkw 0x0000000080040800 0x0000000020010200 0x3c000003800c0800 0x8f000000e0030200

def z116 : W := mkw 0x97faea200feb6210 0x25feba8803fad884 0x7fffff200fffff1f 0xdfffffc803ffffc7

def z117 : W := mkw 0x00004000958d8b15 0x00001000256362c5 0x440000000d8f8f1e 0xd10000000363e3c7

def z118 : W := mkw 0x0560023405500258 0x4158008d01540096 0x4060003c01f0001c 0x1018000f007c0007

def z119 : W := mkw 0x2000580cb0bc386c 0x080016032c2f0e1b 0xc460f83c73fc78fd 0xb1183e0f1cff1e3f

def z120 : W := mkw 0x0420001400500048 0x4108000500140012 0x0020001c00700000 0x00080007001c0000

def z121 : W := mkw 0x2000480495bdbb7d 0x08001201256f6edf 0xc40000000fffffff 0xf100000003ffffff

def z122 : W := mkw 0x0001104920000000 0x0000441248000000 0x1003f803f0000000 0x0400fe00fc000000

def z123 : W := mkw 0x03ecc7b2d58d8b15 0x00fb31ecb56362c5 0x7ffcc7fffd8f8f1e 0xdfff31ffff63e3c7

def z124 : W := mkw 0x07f206b40f5246d8 0x41fc81ad03d491b6 0xffff07fc0fffffff 0xffffc1ff03ffffff

def z125 : W := mkw 0x12b2200000000000 0x04ac880000000000 0x00a3380000000000 0x0028ce0000000000

def z126 : W := mkw 0x07e8c6b40fd906d8 0x41fa31ad03f641b6 0xfffcc7fc0fff8ffe 0xffff31ff03ffe3ff

def z127 : W := mkw 0x014cc32255898315 0x005330c8956260c5 0x435cc7207d83871e 0x50d731c81f60e1c7

def z128 : W := mkw 0x0a9705c300000000 0x02a5c170c0000000 0x3b9f07c380000000 0x0ee7c1f0e0000000

def z129 : W := mkw 0x0000080000202000 0x0000020000080800 0x00a3380002707001 0x0028ce00009c1c00

def z130 : W := mkw 0x97faeeb00feb6000 0x25febbac03fad800 0x3ffffffc0ffff003 0x0fffffff03fffc00

def z131 : W := mkw 0x5169b27960000000 0x145a6c9e58000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z132 : W := mkw 0x0148c22055890215 0x0052308815624085 0x775cc0207d8f801e 0x1dd730081f63e007

def z133 : W := mkw 0x33fbf84db0bc386c 0x0cfefe136c2f0e1b 0xfffff8fff3fc78fd 0xbffffe3ffcff1e3f

def z134 : W := mkw 0x07e000000f400000 0x01f8000003d00000 0x030000000c000000 0x00c0000003000000

def z135 : W := mkw 0x480517fbe0049da0 0x920145fef8012768 0x880007fff0000fe0 0xe20001fffc0003f8

def z136 : W := mkw 0x2149da6df5bd3a7d 0x0852769b7d6f4e9f 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z137 : W := mkw 0x0bdf87e3ca06dda0 0x82f7e1f8f281b768 0xbfdfc7e3fe0fffe3 0xeff7f1f8ff83fff8

def z138 : W := mkw 0x029200000a024000 0x00a4800002809000 0x379f00000e0ff003 0x0de7c0000383fc00

def z139 : W := mkw 0x0000480000a82000 0x00001200002a0800 0x34e3f80003fc7001 0x0d38fe0000ff1c00

def z140 : W := mkw 0xb7fbf84dbfff786c 0x2dfefe136fffde1b 0xfffff8fffffff8ff 0xbffffe3ffffffe3f

def z141 : W := mkw 0x07e004940f5004c8 0x41f8012503d40132 0xa7e000dc0ff000e0 0x29f8003703fc0038

def z142 : W := mkw 0x000cc102d08d8905 0x00033040b4236241 0x101cc003f00f8002 0x04073000fc03e000

def z143 : W := mkw 0x25615a7db5fc3a7c 0x4958569f6d7f0e9f 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z144 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xc0e000fc03f000fc 0x3038003f00fc003f

def z145 : W := mkw 0x000000008a06dda0 0x800000002281b768 0x840000000e0fffe3 0xe10000000383fff8

def z146 : W := mkw 0x2a974dc79abefdec 0x8aa5d371e6afbf7b 0xff9f07c38fffffff 0xffe7c1f0e3ffffff

def z147 : W := mkw 0x97faa0000f434000 0x25fea80003d0d000 0x33fff8000c038002 0x0cfffe000300e000

def z148 : W := mkw 0x97faa6b40f5346d8 0x65fea9ad03d4d1b6 0xeffc07fc0ff38ffe 0xfbff01ff03fce3ff

def z149 : W := mkw 0x0bdfc5c38f8fdda0 0x82f7f170e3e3f768 0xbfdfc7c38f8fffe3 0xeff7f1f0e3e3fff8

def z150 : W := mkw 0x2001104db014186c 0x080044136c05061b 0xc80000fff00008fc 0xb200003ffc00023f

def z151 : W := mkw 0x13faa00000000000 0x04fea80000000000 0x33fff80000000000 0x0cfffe0000000000

def z152 : W := mkw 0x5bfea7b240000000 0x16ffa9ec90000000 0x031c070000000000 0x00c701c000000000

def z153 : W := mkw 0x5bffb7fb6a02c580 0x96ffedfeda80b160 0x3bfffffffc038702 0x4effffffff00e1c0

def z154 : W := mkw 0x7bfffffff0bc386c 0x1efffffffc2f0e1b 0xfffffffff3fc78fd 0xbffffffffcff1e3f

def z155 : W := mkw 0x840000000f434000 0x2100000003d0d000 0x000000000c038002 0x000000000300e000

def z156 : W := mkw 0x5bfff7fb65890000 0x16fffdfed9624000 0x3ffffffffd8f8002 0x0fffffffff63e000

def z157 : W := mkw 0x03e006b000000000 0x00f801ac00000000 0x2be007fc00000000 0x0af801ff00000000

def z158 : W := mkw 0xb7fae8049fff786c 0x2dfeba0127ffde1b 0xf7fff8000ffff8ff 0xbdfffe0003fffe3f

def z159 : W := mkw 0x5ab334d920000000 0x16accd3648000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z160 : W := mkw 0x53e8b6b860000000 0x14fa2dae18000000 0x2be0fffc70000000 0x0af83fff1c000000

def z161 : W := mkw 0x03c006a00f000690 0x00f001a803c001a4 0xefc007e00f800ffc 0xfbf001f803e003ff

def z162 : W := mkw 0x97faec800feb6480 0x25febb2003fad920 0xbfffffc00fffffe3 0xeffffff003fffff8

def z163 : W := mkw 0x03e116f920000000 0x00f845be48000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z164 : W := mkw 0x014cc32255890215 0x005330c895624085 0x7b5cc723f180001c 0x1ed731c8fc600007

def z165 : W := mkw 0x0bdfc7e3df8fdfb5 0x82f7f1f8f7e3f7ed 0xffdfc7e3ff8fffff 0xfff7f1f8ffe3ffff

def z166 : W := mkw 0x054002240f5006d8 0x4150008903d401b6 0xef4007200ff00ffc 0xfbd001c803fc03ff

def z167 : W := mkw 0xb01bf849b0af7824 0x2c06fe126c2bde09 0x101ff803f00ff003 0x0407fe00fc03fc00

def z168 : W := mkw 0x080505c380049da0 0x82014170e0012768 0x880007c380000fe0 0xe20001f0e00003f8

def z169 : W := mkw 0x0a9605820a02c580 0x82a581608280b160 0x379f07000e0ff703 0x4de7c1c00383fdc0

def z170 : W := mkw 0x9fffa5c38f47dda0 0xa7ffe970e3d1f768 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z171 : W := mkw 0x5bffb7fbea06dda0 0x96ffedfefa81b768 0xbffffffffe0fffe3 0xefffffffff83fff8

def z172 : W := mkw 0x0004032240000000 0x000100c890000000 0x08000723f0000000 0x020001c8fc000000

def z173 : W := mkw 0x494d97fb60000000 0x125365fed8000000 0x3b5cc7fff0000000 0x0ed731fffc000000

def z174 : W := mkw 0x9fffeff78ffffff8 0xe7fffbfde3fffffe 0xffffffff8fffffff 0xffffffffe3ffffff

def z175 : W := mkw 0x0000000000000000 0x0000000000000000 0x24e0000003f00000 0x0938000000fc0000

def z176 : W := mkw 0x0000480000a82000 0x00001200002a0800 0x1003f800000c7001 0x0400fe0000031c00

def z177 : W := mkw 0x20011049b0041824 0x080044126c010609 0x00000003f0000000 0x00000000fc000000

def z178 : W := mkw 0x97fae8040ffb66d8 0x65feba0103fed9b6 0xf7fff8000fffffff 0xfdfffe0003ffffff

def z179 : W := mkw 0x2a931ccd2a3274e8 0x8aa4c7334a8c9d3a 0x80a338dc027070e1 0x2028ce37009c1c38

def z180 : W := mkw 0x214dd36ff59d9b7d 0x085374dbfd6766df 0xff5cc7fffd8f8ffe 0xffd731ffff63e3ff

def z181 : W := mkw 0x040000048f56dff8 0xc100000123d5b7fe 0xc40000000fffffff 0xf100000003ffffff

def z182 : W := mkw 0x5fffb7ff6f5006d8 0x57ffedffdbd401b6 0xfffffffffff00ffc 0xfffffffffffc03ff

def z183 : W := mkw 0x029248000aaa6000 0x00a4920002aa9800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z184 : W := mkw 0x480517fb60000000 0x120145fed8000000 0x080007fff0000000 0x020001fffc000000

def z185 : W := mkw 0x200dd94bf0adb925 0x08037652fc2b6e49 0x101ff803f00ff003 0x0407fe00fc03fc00

def z186 : W := mkw 0x901ae80000ab6000 0x2406ba00002ad800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z187 : W := mkw 0x1168a00000000000 0x045a280000000000 0x0060f80000000000 0x00183e0000000000

def z188 : W := mkw 0x97faa0000f434000 0x25fea80003d0d000 0x031c00000c038002 0x00c700000300e000

def z189 : W := mkw 0x581ea10240000000 0x1607a84090000000 0x001c000000000000 0x0007000000000000

def z190 : W := mkw 0x5bffa7f340000000 0x16ffe9fcd0000000 0x3b9f07c380000000 0x0ee7c1f0e0000000

def z191 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0x909f00c3820ff0e3 0x2427c030e083fc38

def z192 : W := mkw 0x080507f780149ff8 0xc20141fde00527fe 0xc80007ff80000ffc 0xf20001ffe00003ff

def z193 : W := mkw 0x0a9605820a02c580 0x82a581608280b160 0xaf9c07c00e038fe2 0xebe701f00380e3f8

def z194 : W := mkw 0x0a9605820a02c580 0x82a581608280b160 0x031c07000c038702 0x40c701c00300e1c0

def z195 : W := mkw 0x2000580c30b8204c 0x080016030c2e0813 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z196 : W := mkw 0x000040009f8fdfb5 0x8000100027e3f7ed 0xc40000000f8fffff 0xf100000003e3ffff

def z197 : W := mkw 0x5bfff7fbf08c0804 0x16fffdfefc230201 0x7ffffffff18c081c 0x9ffffffffc630207

def z198 : W := mkw 0x96b220000a424000 0x25ac880002909000 0x0000000000000000 0x0000000000000000

def z199 : W := mkw 0x96b268000feb6000 0x25ac9a0003fad800 0x04a338000ffff003 0x0128ce0003fffc00

def z200 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xece000fc03fc78fd 0xbb38003f00ff1e3f

def z201 : W := mkw 0x840048000feb6000 0x2100120003fad800 0x040000000ffff003 0x0100000003fffc00

def z202 : W := mkw 0x5bfee7b2d58d8b15 0x16ffb9ecb56362c5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z203 : W := mkw 0x029200008a06dda0 0x80a480002281b768 0xb79f00000e0fffe3 0xede7c0000383fff8

def z204 : W := mkw 0xdffea7b24f434000 0x37ffa9ec93d0d000 0x031c07000c038002 0x00c701c00300e000

def z205 : W := mkw 0x0140022405100258 0x0050008901440096 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z206 : W := mkw 0x0a9605828a06cd80 0x82a58160a281b360 0x3f1c07038c0f8f02 0xcfc701c0e303e3c0

def z207 : W := mkw 0x5168f23875890215 0x145a3c8e1d624085 0x4060f83c7180001c 0x10183e0f1c600007

def z208 : W := mkw 0x9ffbecc10feb74a0 0xa7fefb3043fadd28 0xb7fff8c00ffff0e3 0x2dfffe3003fffc38

def z209 : W := mkw 0x87e04eb40ffb66d8 0x61f813ad03fed9b6 0xefe007fc0fffffff 0xfbf801ff03ffffff

def z210 : W := mkw 0x5bffb7fb65000210 0x16ffedfed9400084 0x7ffffffffd800f1c 0xdfffffffff6003c7

def z211 : W := mkw 0x000cc102d58d8b15 0x00033040b56362c5 0x541cc003fd8f8f1e 0xd5073000ff63e3c7

def z212 : W := mkw 0x2817594bb0aef924 0x8a05d652ec2bbe49 0x101ff803f00ff003 0x0407fe00fc03fc00

def z213 : W := mkw 0x056006b4055006d8 0x415801ad015401b6 0xc86007fc01f00ffc 0xf21801ff007c03ff

def z214 : W := mkw 0x17faa6b40f5006d8 0x45fea9ad03d401b6 0xfffffffc0ff00ffc 0xffffffff03fc03ff

def z215 : W := mkw 0x00040322d0048b15 0x000100c8b40122c5 0x7f1c0723fc0f8f1e 0xdfc701c8ff03e3c7

def z216 : W := mkw 0x0a9715cbaa06dda0 0x82a5c572ea81b768 0xbffffffffe0fffe3 0xefffffffff83fff8

def z217 : W := mkw 0x07e8c0000fc90000 0x01fa300003f24000 0x37fcc0000fff8002 0x0dff300003ffe000

def z218 : W := mkw 0x96b228000a626000 0x25ac8a0002989800 0x37bf38000e7ff003 0x0defce00039ffc00

def z219 : W := mkw 0x581ff14bf08d8905 0x1607fc52fc236241 0x101ff803f00f8002 0x0407fe00fc03e000

def z220 : W := mkw 0x0001104920000000 0x0000441248000000 0x080000fff0000000 0x0200003ffc000000

def z221 : W := mkw 0x0560023405500258 0x4158008d01540096 0x6f60073c0df00f1c 0xdbd801cf037c03c7

def z222 : W := mkw 0x00040322d0048b15 0x000100c8b40122c5 0x48000723f0000f1c 0xd20001c8fc0003c7

def z223 : W := mkw 0x0280048000000000 0x00a0012000000000 0x2b8007c000000000 0x0ae001f000000000

def z224 : W := mkw 0x9420280000602000 0x25080a0000180800 0x0020380000700000 0x00080e00001c0000

def z225 : W := mkw 0x0000400000880000 0x0000100000220000 0x3440c000018c0000 0x0d10300000630000

def z226 : W := mkw 0x9568e80005e92000 0x255a3a00017a4800 0x34e3f80003fc7001 0x0d38fe0000ff1c00

def z227 : W := mkw 0x06a004900a400480 0x41a8012402900120 0x0000000000000000 0x0000000000000000

def z228 : W := mkw 0x5bffb7fbe0048900 0x16ffedfef8012240 0x3ffffffffc0f8f02 0xcfffffffff03e3c0

def z229 : W := mkw 0x9fffefe3dfefffb5 0xa7fffbf8f7fbffed 0xffffffe3ffffffff 0xfffffff8ffffffff

def z230 : W := mkw 0x0148c00005890000 0x0052300001624000 0x375cc0000d8f8002 0x0dd730000363e000

def z231 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xc860f8fff1f008fc 0xb2183e3ffc7c023f

def z232 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x03bf3fdc00000000 0x00efcff700000000

def z233 : W := mkw 0x901aa00000034000 0x2406a8000000d000 0x001c000000038002 0x000700000000e000

def z234 : W := mkw 0x280515cfb0149dec 0x8a014573ec05277b 0xc80007fff0000ffc 0xf20001fffc0003ff

def z235 : W := mkw 0x000401028a06dda0 0x80010040a281b768 0xbf1c07038e0fffe3 0xefc701c0e383fff8

def z236 : W := mkw 0x0a8505c38a049da0 0x82a14170e2812768 0xaf8007c38e000fe0 0xebe001f0e38003f8

def z237 : W := mkw 0x97fbf8492feb6000 0x25fefe124bfad800 0x3ffff8fffffff003 0x0ffffe3ffffffc00

def z238 : W := mkw 0x080104c1000014a0 0x8200413040000528 0x800000c0000000e0 0x2000003000000038

def z239 : W := mkw 0x0000000090040804 0x0000000024010201 0x48000023f000081c 0x92000008fc000207

def z240 : W := mkw 0x014d936b60000000 0x005364dad8000000 0x3bfffffff0000000 0x0efffffffc000000

def z241 : W := mkw 0x06a004940f5006d8 0x41a8012503d401b6 0xc4a000dc0ff00ffc 0xf128003703fc03ff

def z242 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x131cc703fc0f8702 0x44c731c0ff03e1c0

def z243 : W := mkw 0x028004840a1004c8 0x00a0012102840132 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z244 : W := mkw 0x0a9204800a024480 0x82a4812002809120 0x0000000000000000 0x0000000000000000

def z245 : W := mkw 0x2817594fb0bef96c 0x8a05d653ec2fbe5b 0xfcfff8fff3fff8ff 0xbf3ffe3ffcfffe3f

def z246 : W := mkw 0x5bfea7b240000000 0x16ffa9ec90000000 0x2bfc07fc00000000 0x0aff01ff00000000

def z247 : W := mkw 0x000cc322d08d8b15 0x000330c8b42362c5 0x581cc723f00f8f1e 0xd60731c8fc03e3c7

def z248 : W := mkw 0x080505c300000000 0x02014170c0000000 0x080007c380000000 0x020001f0e0000000

def z249 : W := mkw 0x014cc102858d8900 0x00533040a1636240 0x3f5cc7038d8f8f02 0xcfd731c0e363e3c0

def z250 : W := mkw 0x00044102958d8b15 0x00011040a56362c5 0x7f1c07038d8f8f1e 0xdfc701c0e363e3c7

def z251 : W := mkw 0x2000580c30b8204c 0x080016030c2e0813 0x74e3f83c73fc701d 0x1d38fe0f1cff1c07

def z252 : W := mkw 0xa40048049fff786c 0x2900120127ffde1b 0xc40000000ffff8ff 0xb100000003fffe3f

def z253 : W := mkw 0x07e006b00f400000 0x01f801ac03d00000 0x2fe007fc0ff00000 0x0bf801ff03fc0000

def z254 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0x83a007dc0e7007e0 0x60e801f7039c01f8

def z255 : W := mkw 0x0a9705c380048900 0x02a5c170e0012240 0x3f9f07c38c0f8f02 0xcfe7c1f0e303e3c0

def z256 : W := mkw 0x5fffb7ff65500258 0x57ffedffd9540096 0x7bfffffff1f0001c 0x1efffffffc7c0007

def z257 : W := mkw 0xd7fafa386feb6000 0x35febe8e1bfad800 0x37fff83c7ffff003 0x0dfffe0f1ffffc00

def z258 : W := mkw 0x5bffb7fb6a024000 0x16ffedfeda809000 0x3ffffffffe0ff003 0x0fffffffff83fc00

def z259 : W := mkw 0x000006b000000690 0x400001ac000001a4 0x0000070000000700 0x400001c0000001c0

def z260 : W := mkw 0x28055dcfb0bcbdec 0x8a015773ec2f2f7b 0xfce3fffff3fc7ffd 0xff38fffffcff1fff

def z261 : W := mkw 0x0000000005000210 0x0000000001400084 0x440000000d800f1c 0xd1000000036003c7

def z262 : W := mkw 0x97faea205feb6215 0x25feba8817fad885 0x77fff8207ffff01f 0x1dfffe081ffffc07

def z263 : W := mkw 0x029200000a024000 0x00a4800002809000 0x0083000002007001 0x0020c00000801c00

def z264 : W := mkw 0x094dc7e3d58d9fb5 0x825371f8f56367ed 0xff5cc7e3fd8f8ffe 0xffd731f8ff63e3ff

def z265 : W := mkw 0x0a974dc38aaefda0 0x82a5d370e2abbf68 0xbfffffc38fffffe3 0xeffffff0e3fffff8

def z266 : W := mkw 0x0a9304c18a065ca0 0x82a4c13062819728 0xbc8300c3820c78e1 0xaf20c030e0831e38

def z267 : W := mkw 0x2001584db5bdbb7d 0x080056136d6f6edf 0xfce3f8ffffffffff 0xff38fe3fffffffff

def z268 : W := mkw 0x5ab735dbaa06dda0 0x96adcd76ea81b768 0xbfbf3fdf8e0fffe3 0xefefcff7e383fff8

def z269 : W := mkw 0x000cc102d08d8905 0x00033040b4236241 0x3f1cc703fc0f8f02 0xcfc731c0ff03e3c0

def z270 : W := mkw 0x2001104db014186c 0x080044136c05061b 0xf8e3f8fff00008fc 0xbe38fe3ffc00023f

def z271 : W := mkw 0x03dec322df8fcb15 0x00f7b0c8b7e3f2c5 0x7fdfc723ff8fff1f 0xdff7f1c8ffe3ffc7

def z272 : W := mkw 0x0001484180ac3820 0x00005210602b0e08 0xbce3f8c383fc78e1 0xaf38fe30e0ff1e38

def z273 : W := mkw 0x0a9705c30a02c580 0x82a5c170c280b160 0x3b9f07c38c038702 0x4ee7c1f0e300e1c0

def z274 : W := mkw 0x000000000a0254a0 0x8000000002809528 0x80000000020070e1 0x2000000000801c38

def z275 : W := mkw 0x07e006b00f400690 0x41f801ac03d001a4 0x27e007000ff00700 0x49f801c003fc01c0

def z276 : W := mkw 0x07ecc7b2dfcd8f95 0x41fb31ecb7f363e5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z277 : W := mkw 0x1bffa5c300000000 0x06ffe970c0000000 0x3bffffc380000000 0x0efffff0e0000000

def z278 : W := mkw 0x0148c00005890000 0x0052300001624000 0x0040c00001800000 0x0010300000600000

def z279 : W := mkw 0x0a9705c30a0254a0 0x82a5c170c2809528 0xbb9f07c3820070e1 0x2ee7c1f0e0801c38

def z280 : W := mkw 0x0000400015890215 0x0000100005624085 0x400000000180001c 0x1000000000600007

def z281 : W := mkw 0x5bffb7fb6a000480 0x16ffedfeda800120 0xbffffffffe000fe0 0xefffffffff8003f8

def z282 : W := mkw 0x0000000000000000 0x0000000000000000 0x371c00000c0f8002 0x0dc700000303e000

def z283 : W := mkw 0x028000000a000000 0x00a0000002800000 0x278000000e000000 0x09e0000003800000

def z284 : W := mkw 0x0805014380049920 0x82014050e0012648 0x0000000380000000 0x00000000e0000000

def z285 : W := mkw 0x17faa0000f400000 0x05fea80003d00000 0x37fff8000ff00000 0x0dfffe0003fc0000

def z286 : W := mkw 0x080505c38a06dda0 0x82014170e281b768 0x8c0007c38e0fffe3 0xe30001f0e383fff8

def z287 : W := mkw 0x8000480000ab6000 0x20001200002ad800 0x00000000000ff003 0x000000000003fc00

def z288 : W := mkw 0x2001104db014186c 0x080044136c05061b 0xece000fff3f008fc 0xbb38003ffcfc023f

def z289 : W := mkw 0x0008c00050890005 0x0002300014224001 0x0000c00070000000 0x000030001c000000

def z290 : W := mkw 0x2a975dcfb0bc386c 0x0aa5d773ec2f0e1b 0xfffffffff3fc78fd 0xbffffffffcff1e3f

def z291 : W := mkw 0x480517fb60000000 0x120145fed8000000 0x38e3fffff0000000 0x0e38fffffc000000

def z292 : W := mkw 0x0bde87a24f03c791 0x82f7a1e893c0f1e4 0x031c07000c038702 0x40c701c00300e1c0

def z293 : W := mkw 0x214ccb26d5bdbb7d 0x085332c9b56f6edf 0xff5cc723ffffffff 0xffd731c8ffffffff

def z294 : W := mkw 0x040040049fdd8fdd 0x4100100127f763f7 0xc40000000fff8ffe 0xf100000003ffe3ff

def z295 : W := mkw 0x0bdf87e340000000 0x02f7e1f8d0000000 0x3bdfc7e3f0000000 0x0ef7f1f8fc000000

def z296 : W := mkw 0xffffffffffff786c 0x3fffffffffffde1b 0xfffffffffffff8ff 0xbffffffffffffe3f

def z297 : W := mkw 0x97f22eb40f7266d8 0x65fc8bad03dc99b6 0xefe33ffc0ff07ffd 0xfbf8cfff03fc1fff

def z298 : W := mkw 0x0000000080041820 0x0000000020010608 0x84000000020c78e1 0xa100000000831e38

def z299 : W := mkw 0x080507e3d0049fb5 0x820141f8f40127ed 0xc80007e3f0000ffc 0xf20001f8fc0003ff

def z300 : W := mkw 0xdffffffbffefeb15 0x37fffffefffbfac5 0x7fffffffffffff1f 0xdfffffffffffffc7

def z301 : W := mkw 0x000006b000000000 0x000001ac00000000 0x080007fc00000000 0x020001ff00000000

def z302 : W := mkw 0x07e006b405500258 0x41f801ad01540096 0x6be007fc01f0001c 0x1af801ff007c0007

def z303 : W := mkw 0x00000494001004c8 0x4000012500040132 0x800000dc000000e0 0x2000003700000038

def z304 : W := mkw 0x0ff707f38f46dfb0 0xc3fdc1fce3d1b7ec 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z305 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xc70007000ff00ffc 0xf1c001c003fc03ff

def z306 : W := mkw 0x0568c23455d9025d 0x415a308d15764097 0x4060c03c71f0001c 0x1018300f1c7c0007

def z307 : W := mkw 0x9fffe9438feff920 0xa7fffa50e3fbfe48 0x37fff8038ffff003 0x0dfffe00e3fffc00

def z308 : W := mkw 0x0000000000000000 0x0000000000000000 0x34830000020c7001 0x0d20c00000831c00

def z309 : W := mkw 0x8400480005e92000 0x21001200017a4800 0x0000000001f00000 0x00000000007c0000

def z310 : W := mkw 0x5bfbb6f960000000 0x16feedbe58000000 0x00e3f8fc70000000 0x0038fe3f1c000000

def z311 : W := mkw 0x014cc7b6d59d8fdd 0x405331edb56763f7 0xff5cc7fffd8f8ffe 0xffd731ffff63e3ff

def z312 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xcb0007fc0c000ffc 0xf2c001ff030003ff

def z313 : W := mkw 0x4a9717fbea06dda0 0x92a5c5fefa81b768 0xbf9f07fffe0fffe3 0xefe7c1ffff83fff8

def z314 : W := mkw 0x0004010200000000 0x0001004080000000 0x3b1c070380000000 0x0ec701c0e0000000

def z315 : W := mkw 0x0148800005010000 0x0052200001404000 0x031c00000c038002 0x00c700000300e000

def z316 : W := mkw 0x01440322d5048b15 0x005100c8b54122c5 0x6f400723fd800f1c 0xdbd001c8ff6003c7

def z317 : W := mkw 0x07e006b00f400690 0x41f801ac03d001a4 0x6f4007200d800f1c 0xdbd001c8036003c7

def z318 : W := mkw 0x2000080400303068 0x08000201000c0c1a 0x80000000027070e1 0x20000000009c1c38

def z319 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0x888307c382007fe1 0xe220c1f0e0801ff8

def z320 : W := mkw 0x901ee902d0afe905 0x2407ba40b42bfa41 0x101ff803f00ff003 0x0407fe00fc03fc00

def z321 : W := mkw 0x0e9705c78f56dff8 0xc3a5c171e3d5b7fe 0xff9f07c38fffffff 0xffe7c1f0e3ffffff

def z322 : W := mkw 0x5bffb7fbe0049da0 0x96ffedfef8012768 0xbbfffffff0000fe0 0xeefffffffc0003f8

def z323 : W := mkw 0x840048000feb6000 0x2100120003fad800 0x34e3f8000ffff003 0x0d38fe0003fffc00

def z324 : W := mkw 0x27e05ebc3ff826dc 0x49f817af0ffe09b7 0xefe0fffc7ff00ffc 0xfbf83fff1ffc03ff

def z325 : W := mkw 0x040006b40f5006d8 0x410001ad03d401b6 0xcc0007fc0ff00ffc 0xf30001ff03fc03ff

def z326 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xcc0000fff3fc78fd 0xb300003ffcff1e3f

def z327 : W := mkw 0x02a0049000000000 0x00a8012400000000 0x00a000dc00000000 0x0028003700000000

def z328 : W := mkw 0x7bfffffff5bdbb7d 0x1efffffffd6f6edf 0xffffffffffffffff 0xffffffffffffffff

def z329 : W := mkw 0x97fae8009fefeb15 0x25feba0027fbfac5 0x77fff8000fffff1f 0xddfffe0003ffffc7

def z330 : W := mkw 0x0000000090048b15 0x00000000240122c5 0x4000000000000f1c 0xd0000000000003c7

def z331 : W := mkw 0x13fea32240000000 0x04ffa8c890000000 0x3bffff23f0000000 0x0effffc8fc000000

def z332 : W := mkw 0x068004840f5006d8 0x41a0012103d401b6 0xef8007c00ff00ffc 0xfbe001f003fc03ff

def z333 : W := mkw 0x00004000958d8b15 0x00001000256362c5 0x7c40c023fd8f8f1e 0xdf103008ff63e3c7

def z334 : W := mkw 0x0000400010880004 0x0000100004220001 0x4040c0207180001c 0x101030081c600007

def z335 : W := mkw 0x080505c380049da0 0x82014170e0012768 0xbc8307c3820c7fe1 0xef20c1f0e0831ff8

def z336 : W := mkw 0x0eb304d50a5254e8 0xc3acc1354294953a 0x80a300dc027070e1 0x2028c037009c1c38

def z337 : W := mkw 0x0001004180041820 0x0000401060010608 0x10030003800c7001 0x0400c000e0031c00

def z338 : W := mkw 0x040000000f400000 0x0100000003d00000 0x040000000ff00000 0x0100000003fc0000

def z339 : W := mkw 0x97faa6b00f434690 0x65fea9ac03d0d1a4 0x031c07000c038702 0x40c701c00300e1c0

def z340 : W := mkw 0x07e106f58f541ef8 0x41f841bd63d507be 0xffe307ff8ffc7ffd 0xfff8c1ffe3ff1fff

def z341 : W := mkw 0x5bffb7fb6a0254a0 0x96ffedfeda809528 0xbbfffffff20070e1 0x2efffffffc801c38

def z342 : W := mkw 0x07e006b00f400690 0x41f801ac03d001a4 0xaf8007c00e000fe0 0xebe001f0038003f8

def z343 : W := mkw 0x2001584d30b8204c 0x080056134c2e0813 0x78e3f8fff1f0001c 0x1e38fe3ffc7c0007

def z344 : W := mkw 0x0000000080049da0 0x8000000020012768 0x8000000000000fe0 0xe0000000000003f8

def z345 : W := mkw 0x13fee322d58d8b15 0x04ffb8c8b56362c5 0x7fffff23fd8f8f1e 0xdfffffc8ff63e3c7

def z346 : W := mkw 0x2a935ccdbabe7cec 0x8aa4d7336eaf9f3b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z347 : W := mkw 0x97e8e8000fe92000 0x25fa3a0003fa4800 0x27e0f8000ff00000 0x09f83e0003fc0000

def z348 : W := mkw 0x000000008006d920 0x800000002001b648 0x00000000000ff003 0x000000000003fc00

def z349 : W := mkw 0x07e002340f500258 0x41f8008d03d40096 0x67e0003c0ff0001c 0x19f8000f03fc0007

def z350 : W := mkw 0x5bfff7fb75890215 0x16fffdfedd624085 0x7bfffffff180001c 0x1efffffffc600007

def z351 : W := mkw 0x000cc102d08d8905 0x00033040b4236241 0x7c5cc023f18f881e 0x9f173008fc63e207

def z352 : W := mkw 0x014ccb22d5adab15 0x005332c8b56b6ac5 0x7fffff23ffffff1f 0xdfffffc8ffffffc7

def z353 : W := mkw 0x2001104db014186c 0x080044136c05061b 0xfc8300fff20c78fd 0xbf20c03ffc831e3f

def z354 : W := mkw 0xdeb33cd92a626000 0x37accf364a989800 0x00a338dc02707001 0x0028ce37009c1c00

def z355 : W := mkw 0x96b268000aea6000 0x25ac9a0002ba9800 0x34e3f80003fc7001 0x0d38fe0000ff1c00

def z356 : W := mkw 0x014c832245000210 0x005320c891400084 0x7f5cc723fd800f1c 0xdfd731c8ff6003c7

def z357 : W := mkw 0x00044102908c8904 0x00011040a4232241 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z358 : W := mkw 0x0560023405500258 0x4158008d01540096 0xece000fc03f008fc 0xbb38003f00fc023f

def z359 : W := mkw 0x0a96058200000000 0x02a5816080000000 0x031c070000000000 0x00c701c000000000

def z360 : W := mkw 0x0ff707f70f5006d8 0x43fdc1fdc3d401b6 0xffff07ff8ff00ffc 0xffffc1ffe3fc03ff

def z361 : W := mkw 0x00004004909c084c 0x0000100124270213 0xfce0c0fff3fc08fc 0xbf38303ffcff023f

def z362 : W := mkw 0x000006b4001006d8 0x400001ad000401b6 0xece007fc03f00ffc 0xfb3801ff00fc03ff

def z363 : W := mkw 0x9012280000226000 0x24048a0000089800 0x0003380000007001 0x0000ce0000001c00

def z364 : W := mkw 0x7169fa7df0bc386c 0x1c5a7e9f7c2f0e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z365 : W := mkw 0x0001584920a82000 0x00005612482a0800 0x3ce3f8fff3fc7001 0x0f38fe3ffcff1c00

def z366 : W := mkw 0x0148c22055890215 0x0052308815624085 0x6f40c7207d800f1c 0xdbd031c81f6003c7

def z367 : W := mkw 0x5bfff7fbf08d8905 0x16fffdfefc236241 0x3bfffffff00f8002 0x0efffffffc03e000

def z368 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x00e3f80003f07001 0x0038fe0000fc1c00

def z369 : W := mkw 0x2148da2c75b9225d 0x0852368b1d6e4897 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z370 : W := mkw 0x014dd36bf58d8b15 0x005374dafd6362c5 0x7ffffffffd8f8f1e 0xdfffffffff63e3c7

def z371 : W := mkw 0x0a9705c380041820 0x02a5c170e0010608 0xbf9f07c3820c78e1 0xafe7c1f0e0831e38

def z372 : W := mkw 0x0a9fc5c3da8fdda5 0x82a7f170f6a3f769 0xbf9fc7c3fe0fffe3 0xefe7f1f0ff83fff8

def z373 : W := mkw 0x040000040f5006d8 0x4100000103d401b6 0xece000fc0ff00ffc 0xfb38003f03fc03ff

def z374 : W := mkw 0x840008000a626000 0x2100020002989800 0x0000000002707001 0x00000000009c1c00

def z375 : W := mkw 0x27e1584dbffc386c 0x09f856136fff0e1b 0xffe3f8fffffc78fd 0xbff8fe3fffff1e3f

def z376 : W := mkw 0x0000480090ac2804 0x00001200242b0a01 0x7ce3f823f3fc781d 0x9f38fe08fcff1e07

def z377 : W := mkw 0x07f200000f424000 0x01fc800003d09000 0x37ff00000ffff003 0x0dffc00003fffc00

def z378 : W := mkw 0x0000000000000000 0x0000000000000000 0x30e3f80000000000 0x0c38fe0000000000

def z379 : W := mkw 0x5bfffffb60a82000 0x16fffffed82a0800 0x3ffffffff3fc7001 0x0ffffffffcff1c00

def z380 : W := mkw 0x5eb334dd2a5004c8 0x57accd374a940132 0x80a338dc027000e0 0x2028ce37009c0038

def z381 : W := mkw 0x5ab334d92a0254a0 0x96accd364a809528 0x80a338dc020070e1 0x2028ce3700801c38

def z382 : W := mkw 0x5813304920000000 0x1604cc1248000000 0x0003380000000000 0x0000ce0000000000

def z383 : W := mkw 0x2001504db09c186c 0x080054136c27061b 0xfc40c0fff18c08fc 0xbf10303ffc63023f

def z384 : W := mkw 0x13faa6b000000000 0x04fea9ac00000000 0x3bfffffc00000000 0x0effffff00000000

def z385 : W := mkw 0x014dc363d58d9b35 0x005370d8f56366cd 0xffdfc7e3ff8fffff 0xfff7f1f8ffe3ffff

def z386 : W := mkw 0x0400000405500258 0x4100000101540096 0x4000000001f0001c 0x10000000007c0007

def z387 : W := mkw 0x0000000000000000 0x0000000000000000 0x3840c023f0000000 0x0e103008fc000000

def z388 : W := mkw 0x07e046b49fdd8fdd 0x41f811ad27f763f7 0xefe007fc0fff8ffe 0xfbf801ff03ffe3ff

def z389 : W := mkw 0x2001184db034386c 0x080046136c0d0e1b 0xc8a338fff27078fd 0xb228ce3ffc9c1e3f

def z390 : W := mkw 0x014c832245018311 0x005320c8914060c4 0x6f5c07200d838f1e 0xdbd701c80360e3c7

def z391 : W := mkw 0x200dd94ff0bdb96d 0x08037653fc2f6e5b 0xfcfff8fff3fff8ff 0xbf3ffe3ffcfffe3f

def z392 : W := mkw 0x97faa0000f434000 0x25fea80003d0d000 0x379f00000e0ff003 0x0de7c0000383fc00

def z393 : W := mkw 0x0560023005400210 0x4158008c01500084 0x0000000000000000 0x0000000000000000

def z394 : W := mkw 0x0ff607b60f52c7d8 0xc3fd81ed83d4b1f6 0xeffc07fc0ff38ffe 0xfbff01ff03fce3ff

def z395 : W := mkw 0x0292000000000000 0x00a4800000000000 0x339f000000000000 0x0ce7c00000000000

def z396 : W := mkw 0x27e11efd2f7036f8 0x49f847bf4bdc0dbe 0xefe33ffc0ff07ffd 0xfbf8cfff03fc1fff

def z397 : W := mkw 0x5bffb7fbe0041820 0x16ffedfef8010608 0xbffffffff20c78e1 0xaffffffffc831e38

def z398 : W := mkw 0x8e974dc38feffda0 0xa3a5d370e3fbff68 0xbf9f07c38fffffe3 0xefe7c1f0e3fffff8

def z399 : W := mkw 0x0001104920000000 0x0000441248000000 0x00a338dc00000000 0x0028ce3700000000

def z400 : W := mkw 0x97faea340ffb6258 0x65feba8d03fed896 0x77fff83c0ffff01f 0x1dfffe0f03fffc07

def z401 : W := mkw 0x5bffb7fbf0048b15 0x16ffedfefc0122c5 0x7bfffffff0000f1c 0xdefffffffc0003c7

def z402 : W := mkw 0xb568f80c35f9204c 0x2d5a3e030d7e4813 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z403 : W := mkw 0x2001584d20b83068 0x08005613482e0c1a 0xb4e3f8dc03fc70e1 0x2d38fe3700ff1c38

def z404 : W := mkw 0x5a9fb5cbea06dda0 0x96a7ed72fa81b768 0xbf9fffc3fe0fffe3 0xefe7fff0ff83fff8

def z405 : W := mkw 0x07e8c6b45fd906dd 0x41fa31ad17f641b7 0xefe0c7fc7ff00ffc 0xfbf831ff1ffc03ff

def z406 : W := mkw 0x5ab735db20000000 0x16adcd76c8000000 0x3bbf3fdf80000000 0x0eefcff7e0000000

def z407 : W := mkw 0x0ff707f78f56dff8 0xc3fdc1fde3d5b7fe 0xffff07ff8fffffff 0xffffc1ffe3ffffff

def z408 : W := mkw 0x03e006b005000210 0x00f801ac01400084 0x6fe007fc0d800f1c 0xdbf801ff036003c7

def z409 : W := mkw 0x214cdb2ef5bdab5d 0x085336cbbd6f6ad7 0x7f7cff3ffdff8f1e 0xdfdf3fcfff7fe3c7

def z410 : W := mkw 0x9568e8000feb6000 0x255a3a0003fad800 0x0460f8000ffff003 0x01183e0003fffc00

def z411 : W := mkw 0x93fae80000ab6000 0x24feba00002ad800 0x33fff800000ff003 0x0cfffe000003fc00

def z412 : W := mkw 0xd81ff94b60ab6000 0x3607fe52d82ad800 0x101ff803f00ff003 0x0407fe00fc03fc00

def z413 : W := mkw 0x20055b6ff0bcbb7d 0x080156dbfc2f2edf 0xfce3fffff3fc7ffd 0xff38fffffcff1fff

def z414 : W := mkw 0x5bfea7b24a02c580 0x96ffa9ec9280b160 0x031c07000c038702 0x40c701c00300e1c0

def z415 : W := mkw 0x869248000feb6000 0x21a4920003fad800 0x379f00000ffff003 0x0de7c00003fffc00

def z416 : W := mkw 0x5bf336f920000000 0x16fccdbe48000000 0x2be33ffc00000000 0x0af8cfff00000000

def z417 : W := mkw 0x014c8322d0048b15 0x005320c8b40122c5 0x7b5cc723f0000f1c 0xded731c8fc0003c7

def z418 : W := mkw 0x13faa0000a024000 0x04fea80002809000 0x37fff8000e0ff003 0x0dfffe000383fc00

def z419 : W := mkw 0x27e116fdbf541efc 0x49f845bf6fd507bf 0xefe007fffff00ffc 0xfbf801fffffc03ff

def z420 : W := mkw 0x5bffb7ff601006d8 0x56ffedffd80401b6 0xfbfffffff0000ffc 0xfefffffffc0003ff

def z421 : W := mkw 0x0817014300000000 0x0205c050c0000000 0x101f000380000000 0x0407c000e0000000

def z422 : W := mkw 0x97fae80005e92000 0x25feba00017a4800 0x33fff80001f00000 0x0cfffe00007c0000

def z423 : W := mkw 0x03e006b400100048 0x00f801ad00040012 0xefe007fc03f008fc 0xbbf801ff00fc023f

def z424 : W := mkw 0x20015849b0ac3824 0x080056126c2b0e09 0x7c43f823f18c781d 0x9f10fe08fc631e07

def z425 : W := mkw 0x0000023400100258 0x4000008d00040096 0x4000003c0000001c 0x1000000f00000007

def z426 : W := mkw 0x0005014380049920 0x00014050e0012648 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z427 : W := mkw 0x0004010280048900 0x00010040a0012240 0x101c0003800f8002 0x04070000e003e000

def z428 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x131ff8000c0ff003 0x04c7fe000303fc00

def z429 : W := mkw 0x981fe94380aff920 0xa607fa50e02bfe48 0x101ff803800ff003 0x0407fe00e003fc00

def z430 : W := mkw 0x4a9717fb60000000 0x12a5c5fed8000000 0x3b9f07fff0000000 0x0ee7c1fffc000000

def z431 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x071c00000ffff003 0x01c7000003fffc00

def z432 : W := mkw 0xdffeefb24feb6000 0x37ffbbec93fad800 0x37ffff000ffff003 0x0dffffc003fffc00

def z433 : W := mkw 0x2401584dbffc3efc 0x490056136fff0fbf 0xfce3f8fffffc7ffd 0xff38fe3fffff1fff

def z434 : W := mkw 0xdffbfcd92feb6000 0x37feff364bfad800 0x37fff8dc0ffff003 0x0dfffe3703fffc00

def z435 : W := mkw 0x0004032240008311 0x000100c8900020c4 0x0000070000000700 0x400001c0000001c0

def z436 : W := mkw 0x07ecc322dfcd8b15 0x01fb30c8b7f362c5 0x7ffcc723ffff8f1e 0xdfff31c8ffffe3c7

def z437 : W := mkw 0x915eeb22d5afeb15 0x2457bac8b56bfac5 0x7f5fff23fd8fff1f 0xdfd7ffc8ff63ffc7

def z438 : W := mkw 0x0140022005000210 0x0050008801400084 0x030007000c000700 0x40c001c0030001c0

def z439 : W := mkw 0x97fae0000fcb4000 0x25feb80003f2d000 0x375cc0000d8f8002 0x0dd730000363e000

def z440 : W := mkw 0x13fbb04920000000 0x04feec1248000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z441 : W := mkw 0x0000022000000210 0x0000008800000084 0x4800072000000f1c 0xd20001c8000003c7

def z442 : W := mkw 0x0a9304c100000000 0x02a4c13040000000 0x008300c000000000 0x0020c03000000000

def z443 : W := mkw 0x200116fdb0141efc 0x480045bf6c0507bf 0xc80007fff0000ffc 0xf20001fffc0003ff

def z444 : W := mkw 0x581fb7fb60000000 0x1607edfed8000000 0x181ffffff0000000 0x0607fffffc000000

def z445 : W := mkw 0x06a000000a400000 0x01a8000002900000 0x00a0000002700000 0x00280000009c0000

def z446 : W := mkw 0x00000004001006d8 0x40000001000401b6 0xc000000000000ffc 0xf0000000000003ff

def z447 : W := mkw 0x07e116fd2f5006d8 0x41f845bf4bd401b6 0xffe3fffffff00ffc 0xfff8fffffffc03ff

def z448 : W := mkw 0x0001004100001020 0x0000401040000408 0x808300c0020070e1 0x2020c03000801c38

def z449 : W := mkw 0x781ff94ff0bc386c 0x1e07fe53fc2f0e1b 0xfcfff8fff3fc78fd 0xbf3ffe3ffcff1e3f

def z450 : W := mkw 0x029204800a024480 0x00a4812002809120 0xbf9f07c00e0fffe3 0xefe7c1f00383fff8

def z451 : W := mkw 0x014c8322c5058b11 0x005320c8b14162c4 0x3f1c07038c0f8f02 0xcfc701c0e303e3c0

def z452 : W := mkw 0x7bffffff70b8204c 0x1effffffdc2e0813 0x7bfffffff1f0001c 0x1efffffffc7c0007

def z453 : W := mkw 0x0000000000000000 0x0000000000000000 0x2f0007000c000f00 0xcbc001c0030003c0

def z454 : W := mkw 0x97feeb224feb6000 0x25ffbac893fad800 0x3fffff23fffff003 0x0fffffc8fffffc00

def z455 : W := mkw 0x20015849b0ac3824 0x080056126c2b0e09 0x38e3f8fff00c7001 0x0e38fe3ffc031c00

def z456 : W := mkw 0x03ec87b240000000 0x00fb21ec90000000 0x3bfcc7fff0000000 0x0eff31fffc000000

def z457 : W := mkw 0x014c832240000000 0x005320c890000000 0x031c070000000000 0x00c701c000000000

def z458 : W := mkw 0x0bdfc7e3d58d8b15 0x02f7f1f8f56362c5 0x7fdfc7e3fd8f8f1e 0xdff7f1f8ff63e3c7

def z459 : W := mkw 0x014cc32245890000 0x005330c891624000 0x3f5cc723fd8f8002 0x0fd731c8ff63e000

def z460 : W := mkw 0x5fffb7ff6a5004c8 0x57ffedffda940132 0xbbfffffff27000e0 0x2efffffffc9c0038

def z461 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xd803f8fff00c78fd 0xb600fe3ffc031e3f

def z462 : W := mkw 0x9568e80005e92000 0x255a3a00017a4800 0x377cf8000dff8002 0x0ddf3e00037fe000

def z463 : W := mkw 0x0ff607b20f42c790 0xc3fd81ec83d0b1e4 0x031c07000c038702 0x40c701c00300e1c0

def z464 : W := mkw 0x5168a23040000000 0x145a288c10000000 0x0000000000000000 0x0000000000000000

def z465 : W := mkw 0xdffffffb65e92000 0x37fffffed97a4800 0x3bfffffff1f00000 0x0efffffffc7c0000

def z466 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xf4e3f80003fc78fd 0xbd38fe0000ff1e3f

def z467 : W := mkw 0x26a15cddbafc3cec 0x49a857376ebf0f3b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z468 : W := mkw 0x07e407b68f548fd8 0x41f901eda3d523f6 0xfffc07ff8fff8ffe 0xffff01ffe3ffe3ff

def z469 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x131fff03f0000000 0x04c7ffc0fc000000

def z470 : W := mkw 0x014cc322df8fdfb5 0x805330c8b7e3f7ed 0xff5cc723ff8fffff 0xffd731c8ffe3ffff

def z471 : W := mkw 0x029200000a024000 0x00a4800002809000 0x031c00000c038002 0x00c700000300e000

def z472 : W := mkw 0x5bfea7b240000000 0x16ffa9ec90000000 0x3b5cc723f0000000 0x0ed731c8fc000000

def z473 : W := mkw 0x0a9304c18a06dda0 0x82a4c1306281b768 0x848300c00e0fffe3 0xe120c0300383fff8

def z474 : W := mkw 0x9eb72dc38a66fda0 0xa7adcb70e299bf68 0xbfbf3fc38e7fffe3 0xefefcff0e39ffff8

def z475 : W := mkw 0x7bffb7fff014186c 0x1effedfffc05061b 0xfbfffffff00008fc 0xbefffffffc00023f

def z476 : W := mkw 0x0148822045010211 0x0052208811404084 0x0000000000000000 0x0000000000000000

def z477 : W := mkw 0x0804058200008580 0x8201016080002160 0x0000070000000700 0x400001c0000001c0

def z478 : W := mkw 0x2149d84db5bd386c 0x085276136d6f4e1b 0xfffff8fffffff8ff 0xbffffe3ffffffe3f

def z479 : W := mkw 0x0000048000000480 0x0000012000000120 0x880007c000000fe0 0xe20001f0000003f8

def z480 : W := mkw 0x07e006b00f400690 0x41f801ac03d001a4 0x2be007fc0c000700 0x4af801ff030001c0

def z481 : W := mkw 0x97faa8000a626000 0x25feaa0002989800 0x33fff80002707001 0x0cfffe00009c1c00

def z482 : W := mkw 0x68055ffff0bc386c 0x1a0157fffc2f0e1b 0xfce3fffff3fc78fd 0xbf38fffffcff1e3f

def z483 : W := mkw 0x0000000400100048 0x0000000100040012 0xc80000fc000008fc 0xb200003f0000023f

def z484 : W := mkw 0x13fae80000a82000 0x04feba00002a0800 0x37fff80003fc7001 0x0dfffe0000ff1c00

def z485 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x505cc023f18f801e 0x14173008fc63e007

def z486 : W := mkw 0x480517fbf0048b15 0x120145fefc0122c5 0x480007fff0000f1c 0xd20001fffc0003c7

def z487 : W := mkw 0x0fffc7f7dfdfdffd 0xc3fff1fdf7f7f7ff 0xffffc7ffffffffff 0xfffff1ffffffffff

def z488 : W := mkw 0x0eb705d78a56dde8 0xc3adc175e295b77a 0xbfbf07df8e7fffe3 0xefefc1f7e39ffff8

def z489 : W := mkw 0x13fae00005890000 0x04feb80001624000 0x37fff8000d8f8002 0x0dfffe000363e000

def z490 : W := mkw 0x581fb14b60000000 0x1607ec52d8000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z491 : W := mkw 0x014cc102d58d8905 0x00533040b5636241 0x375cc003fd8f8002 0x0dd73000ff63e000

def z492 : W := mkw 0x0000480000a82000 0x00001200002a0800 0x0400000003fc7001 0x0100000000ff1c00

def z493 : W := mkw 0x25605a3c35f8225c 0x4958168f0d7e0897 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z494 : W := mkw 0x0ff705c38f46dda0 0x83fdc170e3d1b768 0xbfff07c38fffffe3 0xefffc1f0e3fffff8

def z495 : W := mkw 0x9ffea5820f43c580 0xa7ffa96083d0f160 0x031c07000c038702 0x40c701c00300e1c0

def z496 : W := mkw 0x0148c000958d0804 0x0052300025634201 0x7f5cc023fd8f881e 0x9fd73008ff63e207

def z497 : W := mkw 0x21415a6db5bc3a7c 0x0850569b6d6f0e9f 0xffe3fffffffc7ffd 0xfff8ffffffff1fff

def z498 : W := mkw 0x5bfeb7ba60000000 0x16ffadee98000000 0x037cff3c70000000 0x00df3fcf1c000000

def z499 : W := mkw 0xd568fa3865e92000 0x355a3e8e197a4800 0x0060f83c71f00000 0x00183e0f1c7c0000

def z500 : W := mkw 0x014cc326d59d8b5d 0x005330c9b56762d7 0xfffcc7ffffff8ffe 0xffff31ffffffe3ff

def z501 : W := mkw 0x2000580cb0bc284c 0x080016032c2f0a13 0x7c60f83ff1fc081c 0x9f183e0ffc7f0207

def z502 : W := mkw 0x0a9707f78a16dff8 0xc2a5c1fde285b7fe 0xff9f07ff8e0fffff 0xffe7c1ffe383ffff

def z503 : W := mkw 0x2000100c3010004c 0x080004030c040013 0x4000003c7000001c 0x1000000f1c000007

def z504 : W := mkw 0x97faa8000f636000 0x25feaa0003d8d800 0x03bf38000e73f003 0x00efce00039cfc00

def z505 : W := mkw 0x000000000a000480 0x0000000002800120 0x840000000e000fe0 0xe1000000038003f8

def z506 : W := mkw 0x680517fff014186c 0x1a0145fffc05061b 0xc80007fff00008fc 0xb20001fffc00023f

def z507 : W := mkw 0x0bd707e38f06dfb0 0x82f5c1f8e3c1b7ec 0xffdf07e38f8fffff 0xfff7c1f8e3e3ffff

def z508 : W := mkw 0x200048049abefdec 0x8800120126afbf7b 0xc40000000fffffff 0xf100000003ffffff

def z509 : W := mkw 0x97fee9028fefe900 0x25ffba40a3fbfa40 0x3fffff038fffff03 0xcfffffc0e3ffffc0

def z510 : W := mkw 0x07e002200f400210 0x01f8008803d00084 0x6fe007200ff00f1c 0xdbf801c803fc03c7

def z511 : W := mkw 0x5a9fb5cb60000000 0x16a7ed72d8000000 0x3b9fffc3f0000000 0x0ee7fff0fc000000

def z512 : W := mkw 0x03e0000000000000 0x00f8000000000000 0x23e0000000000000 0x08f8000000000000

def z513 : W := mkw 0x4805114b60000000 0x12014452d8000000 0x00000003f0000000 0x00000000fc000000

def z514 : W := mkw 0x000000000a024000 0x0000000002809000 0x040000000e0ff003 0x010000000383fc00

def z515 : W := mkw 0x7168fa3c70b8204c 0x1c5a3e8f1c2e0813 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z516 : W := mkw 0x014cc322d08d8905 0x005330c8b4236241 0x3b5cc723f00f8002 0x0ed731c8fc03e000

def z517 : W := mkw 0x07e004800f400480 0x01f8012003d00120 0xafe007c00ff00fe0 0xebf801f003fc03f8

def z518 : W := mkw 0x97feefb6dfffefdd 0x65ffbbedb7fffbf7 0xffffffffffffffff 0xffffffffffffffff

def z519 : W := mkw 0x5bfea7b245018311 0x16ffa9ec914060c4 0x031c07000c038702 0x40c701c00300e1c0

def z520 : W := mkw 0x014006b4051006d8 0x405001ad014401b6 0xef4007fc0d800ffc 0xfbd001ff036003ff

def z521 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0x5063f83ff1fc701d 0x1418fe0ffc7f1c07

def z522 : W := mkw 0x5bffb14b60000000 0x16ffec52d8000000 0x33fff803f0000000 0x0cfffe00fc000000

def z523 : W := mkw 0x97faa0000f434000 0x25fea80003d0d000 0x27fc00000ff38002 0x09ff000003fce000

def z524 : W := mkw 0x0148822040000000 0x0052208810000000 0x0040c02070000000 0x001030081c000000

def z525 : W := mkw 0x0140000005000000 0x0050000001400000 0x274000000d800000 0x09d0000003600000

def z526 : W := mkw 0x0000022050000215 0x0000008814000085 0x400000207000001c 0x100000081c000007

def z527 : W := mkw 0xb7fffb6ffffffb7d 0x2dfffedbfffffedf 0xffffffffffffffff 0xffffffffffffffff

def z528 : W := mkw 0x480517ff601006d8 0x520145ffd80401b6 0xc80007fff0000ffc 0xf20001fffc0003ff

def z529 : W := mkw 0x0000000000000000 0x0000000000000000 0x6c4000200180081c 0x9b10000800600207

def z530 : W := mkw 0x0bf707f38a06dda0 0x82fdc1fce281b768 0xbfff07ff8e0fffe3 0xefffc1ffe383fff8

def z531 : W := mkw 0xb01bf84db0bf786c 0x2c06fe136c2fde1b 0xfcfff8fff3fff8ff 0xbf3ffe3ffcfffe3f

def z532 : W := mkw 0x081701438006d920 0x8205c050e001b648 0x3f1f07038c0fff03 0xcfc7c1c0e303ffc0

def z533 : W := mkw 0x0000400005890000 0x0000100001624000 0x040000000d8f8002 0x010000000363e000

def z534 : W := mkw 0x23e15efdb0bc386c 0x08f857bf6c2f0e1b 0xffe3fffff3fc78fd 0xbff8fffffcff1e3f

def z535 : W := mkw 0x2a971dcfaa36fde8 0x8aa5c773ea8dbf7a 0xbfbf3fdf8e7fffe3 0xefefcff7e39ffff8

def z536 : W := mkw 0x0a9745c39f8fdfb5 0x82a5d170e7e3f7ed 0xff9f07c38f8fffff 0xffe7c1f0e3e3ffff

def z537 : W := mkw 0x029300418a065820 0x00a4c01062819608 0xbf9f00c38e0ff8e3 0xafe7c030e383fe38

def z538 : W := mkw 0x7ffffffffffc3efc 0x5fffffffffff0fbf 0xfffffffffffc7ffd 0xffffffffffff1fff

def z539 : W := mkw 0x0a9705c30a000480 0x02a5c170c2800120 0xbf9f07c38e000fe0 0xefe7c1f0e38003f8

def z540 : W := mkw 0x5ffea7b64f5006d8 0x57ffa9ed93d401b6 0xeffc07fc0ff00ffc 0xfbff01ff03fc03ff

def z541 : W := mkw 0x014c8322d5058b15 0x005320c8b54162c5 0x4b1c0723fc038f1e 0xd2c701c8ff00e3c7

def z542 : W := mkw 0x0a9705c380049da0 0x82a5c170e0012768 0xbb9f07c380000fe0 0xeee7c1f0e00003f8

def z543 : W := mkw 0x0a9705c78a16dde8 0x82a5c171e285b77a 0xffff07ff8fffffff 0xffffc1ffe3ffffff

def z544 : W := mkw 0x040000000f400690 0x4100000003d001a4 0x000000000c000700 0x40000000030001c0

def z545 : W := mkw 0x4be517fb60000000 0x12f945fed8000000 0x2be007fff0000000 0x0af801fffc000000

def z546 : W := mkw 0x0001104d20100048 0x0000441348040012 0xfce3f8fff3f008fc 0xbf38fe3ffcfc023f

def z547 : W := mkw 0x9a9fedc38aaffda0 0xa6a7fb70e2abff68 0xbf9fffc38e0fffe3 0xefe7fff0e383fff8

def z548 : W := mkw 0x000000000a02c580 0x800000000280b160 0x000000000c038702 0x400000000300e1c0

def z549 : W := mkw 0x200000049014186c 0x080000012405061b 0xc0000000000008fc 0xb00000000000023f

def z550 : W := mkw 0x0813004100025020 0x8204c01040009408 0x0003000000007001 0x0000c00000001c00

def z551 : W := mkw 0x5fffb7ffef56dff8 0xd7ffedfffbd5b7fe 0xffffffffffffffff 0xffffffffffffffff

def z552 : W := mkw 0x87e048000feb6000 0x21f8120003fad800 0x27e000000ffff003 0x09f8000003fffc00

def z553 : W := mkw 0x57e8b6bc6f5006d8 0x55fa2daf1bd401b6 0xefe0fffc7ff00ffc 0xfbf83fff1ffc03ff

def z554 : W := mkw 0x2a9715cfba16ddec 0x8aa5c573ee85b77b 0xff9f07fffe0fffff 0xffe7c1ffff83ffff

def z555 : W := mkw 0x00004000908c0804 0x0000100024230201 0x1000c003f00c0000 0x04003000fc030000

def z556 : W := mkw 0x028006b40a1006d8 0x40a001ad028401b6 0xef8007fc0e000ffc 0xfbe001ff038003ff

def z557 : W := mkw 0xb6b3784dbafe786c 0x2dacde136ebf9e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z558 : W := mkw 0x0000000400100048 0x0000000100040012 0x4060003c01f0001c 0x1018000f007c0007

def z559 : W := mkw 0x0560000005400000 0x0158000001500000 0x0060000001f00000 0x00180000007c0000

def z560 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x471c07000d8f8f1e 0xd1c701c00363e3c7

def z561 : W := mkw 0xbffffdcfbffffdec 0xafffff73efffff7b 0xffffffffffffffff 0xffffffffffffffff

def z562 : W := mkw 0x581fb14be006d920 0x9607ec52f801b648 0x101ff803f00ff003 0x0407fe00fc03fc00

def z563 : W := mkw 0x915ae80005ab6000 0x2456ba00016ad800 0x375ff8000d8ff003 0x0dd7fe000363fc00

def z564 : W := mkw 0x00015049b08c0804 0x000054126c230201 0x7ce3f8fff18c081c 0x9f38fe3ffc630207

def z565 : W := mkw 0x480407b240000000 0x120101ec90000000 0x0000070000000000 0x000001c000000000

def z566 : W := mkw 0x03dac0000f8b4000 0x00f6b00003e2d000 0x37dfc0000f8ff003 0x0df7f00003e3fc00

def z567 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x037cf8000df38002 0x00df3e00037ce000

def z568 : W := mkw 0xb6b3384d2a727068 0x2dacce134a9c9c1a 0x80a338dc027070e1 0x2028ce37009c1c38

def z569 : W := mkw 0x5bfea7b240000000 0x16ffa9ec90000000 0x33ffff0000000000 0x0cffffc000000000

def z570 : W := mkw 0x0000000080048900 0x0000000020012240 0x040000000c0f8f02 0xc10000000303e3c0

def z571 : W := mkw 0x029601028a06c900 0x00a58040a281b240 0x3f9f07038e0fff03 0xcfe7c1c0e383ffc0

def z572 : W := mkw 0x2000580c30b8204c 0x080016030c2e0813 0xece0f8fc73f008fc 0xbb383e3f1cfc023f

def z573 : W := mkw 0x8548c8000feb6000 0x2152320003fad800 0x375cc0000ffff003 0x0dd7300003fffc00

def z574 : W := mkw 0x054cc326dfdd8fdd 0x415330c9b7f763f7 0xff5cc723ffff8ffe 0xffd731c8ffffe3ff

def z575 : W := mkw 0x0a9304c10a0254a0 0x82a4c13042809528 0xb79f00c00e0ff0e3 0x2de7c0300383fc38

def z576 : W := mkw 0xb7fbfefdbfff7efc 0x6dfeffbf6fffdfbf 0xffffffffffffffff 0xffffffffffffffff

def z577 : W := mkw 0xb7faf80c3ffb604c 0x2dfebe030ffed813 0x77fff83c7ffff01f 0x1dfffe0f1ffffc07

def z578 : W := mkw 0x07e000040f500048 0x01f8000103d40012 0xefe000fc0ff008fc 0xbbf8003f03fc023f

def z579 : W := mkw 0x0a9705c30a024000 0x02a5c170c2809000 0x3f9f07c38e0ff003 0x0fe7c1f0e383fc00

def z580 : W := mkw 0x0a9745c39a8edda4 0x82a5d170e6a3b769 0xffdfc7e3ff8fffff 0xfff7f1f8ffe3ffff

def z581 : W := mkw 0x00004000908d8905 0x0000100024236241 0x00000000000f8002 0x000000000003e000

def z582 : W := mkw 0x081fc143d08fd925 0x8207f050f423f649 0x101fc003f00ff003 0x0407f000fc03fc00

def z583 : W := mkw 0x0000480400b82048 0x00001201002e0812 0xfce3f8fc03fc78fd 0xbf38fe3f00ff1e3f

def z584 : W := mkw 0x781ff94bf0ac3824 0x1e07fe52fc2b0e09 0x101ff803f00c7001 0x0407fe00fc031c00

def z585 : W := mkw 0x9568ea2055e92215 0x255a3a88157a4885 0x4060f82071f0001c 0x10183e081c7c0007

def z586 : W := mkw 0x07e04eb40ff826d8 0x41f813ad03fe09b6 0xffe3fffc0ffc7ffd 0xfff8ffff03ff1fff

def z587 : W := mkw 0x03e006b00a000480 0x00f801ac02800120 0xafe007fc0e000fe0 0xebf801ff038003f8

def z588 : W := mkw 0x07e000040f5006d8 0x41f8000103d401b6 0xe7e000000ff00ffc 0xf9f8000003fc03ff

def z589 : W := mkw 0x081701438a06dda0 0x8205c050e281b768 0x941f00038e0fffe3 0xe507c000e383fff8

def z590 : W := mkw 0x840048008feffda0 0xa100120023fbff68 0x840000000fffffe3 0xe100000003fffff8

def z591 : W := mkw 0x97e8eeb40ff926d8 0x65fa3bad03fe49b6 0xefe0fffc0ff00ffc 0xfbf83fff03fc03ff

def z592 : W := mkw 0x028405828a048d80 0x00a10160a2812360 0xbf9c07c38e0f8fe2 0xefe701f0e383e3f8

def z593 : W := mkw 0x0004010280048900 0x00010040a0012240 0x0800070380000f00 0xc20001c0e00003c0

def z594 : W := mkw 0x20015efdb0bc3efc 0x480057bf6c2f0fbf 0xfce3fffff3fc7ffd 0xff38fffffcff1fff

def z595 : W := mkw 0x26a11cdd2a7034e8 0x49a847374a9c0d3a 0x80a338dc027070e1 0x2028ce37009c1c38

def z596 : W := mkw 0x07e006b48f56dff8 0xc1f801ad23d5b7fe 0xefe007fc0fffffff 0xfbf801ff03ffffff

def z597 : W := mkw 0x97fee322dfcfcb15 0x25ffb8c8b7f3f2c5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z598 : W := mkw 0x854ccb22dfefeb15 0x215332c8b7fbfac5 0x7f5cc723ffffff1f 0xdfd731c8ffffffc7

def z599 : W := mkw 0x5ffff7ffffdd8fdd 0x57fffdfffff763f7 0xffffffffffff8ffe 0xffffffffffffe3ff

def z600 : W := mkw 0x2001184d20303068 0x08004613480c0c1a 0xece338fc03f078fd 0xbb38ce3f00fc1e3f

def z601 : W := mkw 0x97fee902dfefe905 0x25ffba40b7fbfa41 0x37fff803fffff003 0x0dfffe00fffffc00

def z602 : W := mkw 0x03e006b000000000 0x00f801ac00000000 0x0300070000000000 0x00c001c000000000

def z603 : W := mkw 0x595ff36bf58d8b15 0x1657fcdafd6362c5 0x7f5fff23fd8f8f1e 0xdfd7ffc8ff63e3c7

def z604 : W := mkw 0x2001184da0343868 0x08004613680d0e1a 0xbca338df827c78e1 0xaf28ce37e09f1e38

def z605 : W := mkw 0x7bffbfff60303068 0x1effefffd80c0c1a 0xbbfffffff27070e1 0x2efffffffc9c1c38

def z606 : W := mkw 0x214ddb6ff0bc386c 0x085376dbfc2f0e1b 0xfffffffff3fc78fd 0xbffffffffcff1e3f

def z607 : W := mkw 0x0a9701438a06d920 0x82a5c050e281b648 0x379f00038e0ff003 0x0de7c000e383fc00

def z608 : W := mkw 0x97fea3224f43c311 0x25ffa8c893d0f0c4 0x031c07000c038702 0x40c701c00300e1c0

def z609 : W := mkw 0x056cc336d5dd8b5d 0x415b30cdb57762d7 0x7f7cc73ffdff8f1e 0xdfdf31cfff7fe3c7

def z610 : W := mkw 0x96b22c940a7264c8 0x65ac8b25029c9932 0x80a338dc027070e1 0x2028ce37009c1c38

def z611 : W := mkw 0x0bdec7a2df8fcf95 0x82f7b1e8b7e3f3e5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z612 : W := mkw 0x2001484590bc386c 0x08005211642f0e1b 0xfc8300c383fc78fd 0xbf20c030e0ff1e3f

def z613 : W := mkw 0x2293584dbabe786c 0x08a4d6136eaf9e1b 0xfffff8fffffff8ff 0xbffffe3ffffffe3f

def z614 : W := mkw 0x2000180c20302048 0x08000603080c0812 0x0020381c00700000 0x00080e07001c0000

def z615 : W := mkw 0x0148800000000000 0x0052200000000000 0x335cc00000000000 0x0cd7300000000000

def z616 : W := mkw 0xdbfffffb60ab6000 0x36fffffed82ad800 0x3bfffffff00ff003 0x0efffffffc03fc00

def z617 : W := mkw 0x22815ccdbabc3cec 0x08a057336eaf0f3b 0xffe3fffffffc7ffd 0xfff8ffffffff1fff

def z618 : W := mkw 0xdfffffff6ffb66d8 0x77ffffffdbfed9b6 0xffffffffffffffff 0xffffffffffffffff

def z619 : W := mkw 0x2000480410b8204c 0x08001201042e0813 0x4000000001f0001c 0x10000000007c0007

def z620 : W := mkw 0x0008c00000890000 0x0002300000224000 0x101cc000000f8002 0x040730000003e000

def z621 : W := mkw 0x97f228000f626000 0x25fc8a0003d89800 0x27e338000ff07001 0x09f8ce0003fc1c00

def z622 : W := mkw 0x028004800a000480 0x00a0012002800120 0x030007000c000700 0x40c001c0030001c0

def z623 : W := mkw 0x00044322d08c8b15 0x000110c8b42322c5 0x7c40c723f18c0f1c 0xdf1031c8fc6303c7

def z624 : W := mkw 0x480114d920000000 0x1200453648000000 0x000000dc00000000 0x0000003700000000

def z625 : W := mkw 0x01404220958c0a14 0x0050108825630285 0x7f40c723fd8c0f1c 0xdfd031c8ff6303c7

def z626 : W := mkw 0x0fe507f78f549ff8 0xc3f941fde3d527fe 0xefe007ff8ff00ffc 0xfbf801ffe3fc03ff

def z627 : W := mkw 0x5bfbb4d920000000 0x16feed3648000000 0x33fff8dc00000000 0x0cfffe3700000000

def z628 : W := mkw 0x0148c220d58d8b15 0x00523088356362c5 0x4440c0207d8f8f1e 0xd11030081f63e3c7

def z629 : W := mkw 0x9fffedc30feb6000 0x27fffb70c3fad800 0x3fffffc38ffff003 0x0ffffff0e3fffc00

def z630 : W := mkw 0x00014041908c1824 0x0000501064230609 0xfcc3c0e3f38c78fd 0xbf30f038fce31e3f

def z631 : W := mkw 0x97fbe8418fef7820 0x25fefa1063fbde08 0xbffff8c38ffff8e3 0xaffffe30e3fffe38

def z632 : W := mkw 0x5020301820000000 0x14080c0608000000 0x0020381c00000000 0x00080e0700000000

def z633 : W := mkw 0x0a9705c30a02d5a0 0x82a5c170c280b568 0x839f07c00e03f7e3 0x60e7c1f00380fdf8

def z634 : W := mkw 0x0000000400100048 0x0000000100040012 0xc400000003f008fc 0xb100000000fc023f

def z635 : W := mkw 0x2001104d20101068 0x080044134804041a 0x800000dc000000e0 0x2000003700000038

def z636 : W := mkw 0x07ec87b64f5006d8 0x41fb21ed93d401b6 0xfffcc7fffff00ffc 0xffff31fffffc03ff

def z637 : W := mkw 0x0bf707f300000000 0x02fdc1fcc0000000 0x3bff07ff80000000 0x0effc1ffe0000000

def z638 : W := mkw 0x03e006b4001006d8 0x40f801ad000401b6 0xebe007fc00000ffc 0xfaf801ff000003ff

def z639 : W := mkw 0x5bfff7fbff8fdfb5 0x96fffdfeffe3f7ed 0xffffffffff8fffff 0xffffffffffe3ffff

def z640 : W := mkw 0x5ff336fd2f5006d8 0x57fccdbf4bd401b6 0xefe33ffc0ff00ffc 0xfbf8cfff03fc03ff

def z641 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0x131f07038c0ff703 0x44c7c1c0e303fdc0

def z642 : W := mkw 0x014cc322d08c0804 0x005330c8b4230201 0x7f5cc723f18c081c 0x9fd731c8fc630207

def z643 : W := mkw 0x0160023000000000 0x0058008c00000000 0x0060003c00000000 0x0018000f00000000

def z644 : W := mkw 0x06a004940a5004c8 0x41a8012502940132 0xece000fc03f008fc 0xbb38003f00fc023f

def z645 : W := mkw 0x0144032285048b10 0x005100c8a14122c4 0x7f5c07238d8f8f1e 0xdfd701c8e363e3c7

def z646 : W := mkw 0x20015849b0ac3824 0x080056126c2b0e09 0xbc83f8c3f20c78e1 0xaf20fe30fc831e38

def z647 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0x8b1c07c38c038fe2 0xe2c701f0e300e3f8

def z648 : W := mkw 0x07ec87b24f418791 0x41fb21ec93d061e4 0x031c07000c038702 0x40c701c00300e1c0

def z649 : W := mkw 0x07e006b40a5004c8 0x41f801ad02940132 0xabe007fc027000e0 0x2af801ff009c0038

def z650 : W := mkw 0x9008e80000a92000 0x24023a00002a4800 0x0000f80000000000 0x00003e0000000000

def z651 : W := mkw 0x01404220958d8b15 0x00501088256362c5 0x6f4007200d8f8f1e 0xdbd001c80363e3c7

def z652 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x4840c723f1800f1c 0xd21031c8fc6003c7

def z653 : W := mkw 0x97faec940ffb64c8 0x65febb2503fed932 0xb7fff8dc0ffff0e3 0x2dfffe3703fffc38

def z654 : W := mkw 0x5ab737fb60000000 0x16adcdfed8000000 0x08a33ffff0000000 0x0228cffffc000000

def z655 : W := mkw 0x2000580830a82004 0x080016020c2a0801 0x0000f80070000000 0x00003e001c000000

def z656 : W := mkw 0x07e048000fe82000 0x01f8120003fa0800 0x37e3f8000ffc7001 0x0df8fe0003ff1c00

def z657 : W := mkw 0x0148c220d58d0a15 0x0052308835634285 0x7c40c023f18c081c 0x9f103008fc630207

def z658 : W := mkw 0x014c8322c0048900 0x005320c8b0012240 0x3f5cc723fc0f8f02 0xcfd731c8ff03e3c0

def z659 : W := mkw 0x080505c380049da0 0x82014170e0012768 0xbf1c07c38c0f8fe2 0xefc701f0e303e3f8

def z660 : W := mkw 0x97feeb224febe311 0x25ffbac893faf8c4 0x37ffff000ffff703 0x4dffffc003fffdc0

def z661 : W := mkw 0xb7fbf84d2ffb7068 0x2dfefe134bfedc1a 0xb7fff8dc0ffff0e3 0x2dfffe3703fffc38

def z662 : W := mkw 0x840048009fefeb15 0x2100120027fbfac5 0x440000000fffff1f 0xd100000003ffffc7

def z663 : W := mkw 0x214ddb6bf5adbb35 0x085376dafd6b6ecd 0x7f5fff23fd8fff1f 0xdfd7ffc8ff63ffc7

def z664 : W := mkw 0x0140022005000210 0x0050008801400084 0x404000200180001c 0x1010000800600007

def z665 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xc4a338dc03fc78fd 0xb128ce3700ff1e3f

def z666 : W := mkw 0xb7fbf849bfef7824 0x2dfefe126ffbde09 0x37fff803fffff003 0x0dfffe00fffffc00

def z667 : W := mkw 0x4000123860000000 0x1000048e18000000 0x0000003c70000000 0x0000000f1c000000

def z668 : W := mkw 0x7ab33cdd20303068 0x1eaccf37480c0c1a 0x80a338dc027070e1 0x2028ce37009c1c38

def z669 : W := mkw 0x0a9707e3da06dfb5 0x82a5c1f8f681b7ed 0xff9f07e3fe0fffff 0xffe7c1f8ff83ffff

def z670 : W := mkw 0x028004808a06dda0 0x80a001202281b768 0xaf8007c00e0fffe3 0xebe001f00383fff8

def z671 : W := mkw 0x53fab23860000000 0x14feac8e18000000 0x33fff83c70000000 0x0cfffe0f1c000000

def z672 : W := mkw 0x000407b6d0148fdd 0x400101edb40523f7 0xc80007fff0000ffc 0xf20001fffc0003ff

def z673 : W := mkw 0x07e407b6df548fdd 0x41f901edb7d523f7 0xefe007fffff00ffc 0xfbf801fffffc03ff

def z674 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0x4360073c0df0071c 0x50d801cf037c01c7

def z675 : W := mkw 0xdffffffbefeffda0 0xb7fffffefbfbff68 0xbfffffffffffffe3 0xeffffffffffffff8

def z676 : W := mkw 0x0a9304c10a0254a0 0x82a4c13042809528 0xaf8307c00e007fe1 0xebe0c1f003801ff8

def z677 : W := mkw 0x0012000000024000 0x0004800000009000 0x101f0000000ff003 0x0407c0000003fc00

def z678 : W := mkw 0x5ffea7b24f400690 0x57ffa9ec93d001a4 0x031c07000c000700 0x40c701c0030001c0

def z679 : W := mkw 0xdfffbffb6a626000 0x37ffeffeda989800 0x3bfffffff2707001 0x0efffffffc9c1c00

def z680 : W := mkw 0x014cc32245898311 0x005330c8916260c4 0x375cc7000d8f8702 0x4dd731c00363e1c0

def z681 : W := mkw 0x00040102d0048905 0x00010040b4012241 0x00000003f0000000 0x00000000fc000000

def z682 : W := mkw 0x2001184d20303068 0x08004613480c0c1a 0xb8e3f8fff27070e1 0x2e38fe3ffc9c1c38

def z683 : W := mkw 0x5bffa7f3ca06dda0 0x96ffe9fcf281b768 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z684 : W := mkw 0x028104c18a041ca0 0x00a0413062810728 0xbf8307c38e0c7fe1 0xefe0c1f0e3831ff8

def z685 : W := mkw 0x0148c22005890210 0x0052308801624084 0x7f5cc7200d8f8f1e 0xdfd731c80363e3c7

def z686 : W := mkw 0x27eddffffffdbffd 0x49fb77ffffff6fff 0xffffffffffffffff 0xffffffffffffffff

def z687 : W := mkw 0x2001184920203020 0x0800461248080c08 0x0003380000007001 0x0000ce0000001c00

def z688 : W := mkw 0x081601020002c100 0x820580408000b040 0x001c000000038002 0x000700000000e000

def z689 : W := mkw 0xb569f84db5fd386c 0x2d5a7e136d7f4e1b 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z690 : W := mkw 0x2005594fb0bcb96c 0x08015653ec2f2e5b 0xffffffffffffffff 0xffffffffffffffff

def z691 : W := mkw 0x840048040ffb66d8 0x6100120103fed9b6 0xc40000000fffffff 0xf100000003ffffff

def z692 : W := mkw 0x0ff306f50f5256f8 0xc3fcc1bd43d495be 0xefe307fc0ff07ffd 0xfbf8c1ff03fc1fff

def z693 : W := mkw 0x97fae8040ffb6048 0x25feba0103fed812 0xfffff8fc0ffff8ff 0xbffffe3f03fffe3f

def z694 : W := mkw 0x595fb36b60000000 0x1657ecdad8000000 0x3b5fff23f0000000 0x0ed7ffc8fc000000

def z695 : W := mkw 0x081701438006d920 0x8205c050e001b648 0xbc9f00c3820ff8e3 0xaf27c030e083fe38

def z696 : W := mkw 0x000100418a06dda0 0x800040106281b768 0xbc8300c38e0fffe3 0xef20c030e383fff8

def z697 : W := mkw 0x0140022000000000 0x0050008800000000 0x2b40072000000000 0x0ad001c800000000

def z698 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xfc40c023f3fc78fd 0xbf103008fcff1e3f

def z699 : W := mkw 0x9ffeed820febe580 0xa7ffbb6083faf960 0x37ffff000ffff703 0x4dffffc003fffdc0

def z700 : W := mkw 0x97fae8009fef6804 0x25feba0027fbda01 0x7ffff823fffff81f 0x9ffffe08fffffe07

def z701 : W := mkw 0x97fae8008feffda0 0xa5feba0023fbff68 0xb7fff8000fffffe3 0xedfffe0003fffff8

def z702 : W := mkw 0x5bffb7ff60100048 0x16ffedffd8040012 0xfffffffff3f008fc 0xbffffffffcfc023f

def z703 : W := mkw 0x0001004580141868 0x000040116005061a 0xfce300ff83fc78fd 0xbf38c03fe0ff1e3f

def z704 : W := mkw 0xdffff94b6feb6000 0x37fffe52dbfad800 0x37fff803fffff003 0x0dfffe00fffffc00

def z705 : W := mkw 0x20015849b0ac3824 0x080056126c2b0e09 0x34e3f803f3fc7001 0x0d38fe00fcff1c00

def z706 : W := mkw 0x494dd7fbf58d8b15 0x125375fefd6362c5 0x7f5cc7fffd8f8f1e 0xdfd731ffff63e3c7

def z707 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x10fff8fff0000000 0x043ffe3ffc000000

def z708 : W := mkw 0x0001104920000000 0x0000441248000000 0x7ce3f8fff180081c 0x9f38fe3ffc600207

def z709 : W := mkw 0x06a004940a5004c8 0x41a8012502940132 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z710 : W := mkw 0x53feb33a60000000 0x14ffacce98000000 0x3bffff3ff0000000 0x0effffcffc000000

def z711 : W := mkw 0x7bfeefb6d0bc386c 0x1effbbedb42f0e1b 0xc71c070003fc78fd 0xb1c701c000ff1e3f

def z712 : W := mkw 0x5ff226b40f5006d8 0x57fc89ad03d401b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z713 : W := mkw 0xdfffb7fb6a424000 0x37ffedfeda909000 0x3bfffffff0000000 0x0efffffffc000000

def z714 : W := mkw 0x06a006b40a5006d8 0x41a801ad029401b6 0xece007fc03f00ffc 0xfb3801ff00fc03ff

def z715 : W := mkw 0x200048049abe786c 0x0800120126af9e1b 0xc40000000ffff8ff 0xb100000003fffe3f

def z716 : W := mkw 0x97faeeb00feb6690 0x65febbac03fad9a4 0x3ffffffc0ffff703 0x4fffffff03fffdc0

def z717 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x13bfffdff0000000 0x04effff7fc000000

def z718 : W := mkw 0x0a9304c10a0254a0 0x82a4c13042809528 0xbf9f07c00e0fffe3 0xefe7c1f00383fff8

def z719 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xfffff8fffffff8ff 0xbffffe3ffffffe3f

def z720 : W := mkw 0x0149926960000000 0x0052649a58000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z721 : W := mkw 0xa40048049ffffb7d 0x2900120127fffedf 0xc40000000fffffff 0xf100000003ffffff

def z722 : W := mkw 0x03dac8000fab6000 0x00f6b20003ead800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z723 : W := mkw 0x5bffb7fb6a000480 0x16ffedfeda800120 0xbbfffffff20000e0 0x2efffffffc800038

def z724 : W := mkw 0x214ccb22d5adbb35 0x085332c8b56b6ecd 0x7f5cc723fd8fff1f 0xdfd731c8ff63ffc7

def z725 : W := mkw 0x029204808a06dda0 0x80a481202281b768 0xbf9f07c00e0fffe3 0xefe7c1f00383fff8

def z726 : W := mkw 0x869248000feb6000 0x21a4920003fad800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z727 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x08e3fffff0000000 0x0238fffffc000000

def z728 : W := mkw 0x0ff206b40f5246d8 0xc3fc81ad03d491b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z729 : W := mkw 0x13ffb36b60000000 0x04ffecdad8000000 0x3bfffffff0000000 0x0efffffffc000000

def z730 : W := mkw 0x96b62b22da66eb15 0x25ad8ac8b699bac5 0x48a33f23f2707f1d 0xd228cfc8fc9c1fc7

def z731 : W := mkw 0x0a9705c30a024480 0x02a5c170c2809120 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z732 : W := mkw 0xdfffb7fb65410000 0x37ffedfed9504000 0x3bfffffff0000000 0x0efffffffc000000

def z733 : W := mkw 0x5168b238ea06dda0 0x945a2c8e3a81b768 0x8460f83c7e0fffe3 0xe1183e0f1f83fff8

def z734 : W := mkw 0x2a934cc59abe7cec 0x8aa4d33166af9f3b 0xc48300c003fc78fd 0xb120c03000ff1e3f

def z735 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x3ffffffff20c7001 0x0ffffffffc831c00

def z736 : W := mkw 0x5fffb7fb6f400690 0x57ffedfedbd001a4 0x7ffffffffd800f1c 0xdfffffffff6003c7

def z737 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x7ffcc7fffd8f8f1e 0xdfff31ffff63e3c7

def z738 : W := mkw 0x929ae8000aab6000 0x24a6ba0002aad800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z739 : W := mkw 0x014c8322d5058b15 0x005320c8b54162c5 0x7f1c0723fc0f8f1e 0xdfc701c8ff03e3c7

def z740 : W := mkw 0x03e006b4001006d8 0x40f801ad000401b6 0xefe007fc03f00ffc 0xfbf801ff00fc03ff

def z741 : W := mkw 0x5bffb37b60000000 0x16ffecded8000000 0x33fff83ff0000000 0x0cfffe0ffc000000

def z742 : W := mkw 0x53ecb7ba60000000 0x14fb2dee98000000 0x3bfcfffff0000000 0x0eff3ffffc000000

def z743 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x1b1ffffff0000000 0x06c7fffffc000000

def z744 : W := mkw 0x17e8a6b40f5006d8 0x45fa29ad03d401b6 0xefe0fffc0ff00ffc 0xfbf83fff03fc03ff

def z745 : W := mkw 0x957ae80005eb6000 0x255eba00017ad800 0x377ff8000dfff003 0x0ddffe00037ffc00

def z746 : W := mkw 0x583fb15b60000000 0x160fec56d8000000 0x103ff81ff0000000 0x040ffe07fc000000

def z747 : W := mkw 0xdeb33cdd2a7264c8 0x77accf374a9c9932 0x80a338dc027070e1 0x2028ce37009c1c38

def z748 : W := mkw 0x0bdbc6e15f8b56b5 0x82f6f1b857e2d5ad 0xc0c3c0e0738070fd 0x3030f0381ce01c3f

def z749 : W := mkw 0x03e1104920000000 0x00f8441248000000 0x3be3f8fff0000000 0x0ef8fe3ffc000000

def z750 : W := mkw 0x22804c849abc3cec 0x08a0132126af0f3b 0xef8007c00ffc7ffd 0xfbe001f003ff1fff

def z751 : W := mkw 0x000501438a06dda0 0x80014050e281b768 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z752 : W := mkw 0xdfffb7fb6f43c311 0x37ffedfedbd0f0c4 0x3bfffffffc038702 0x4effffffff00e1c0

def z753 : W := mkw 0x901ae80000ab6000 0x2406ba00002ad800 0x107ff80001fff003 0x041ffe00007ffc00

def z754 : W := mkw 0x96bae8000feb6000 0x25aeba0003fad800 0x14bff8000ffff003 0x052ffe0003fffc00

def z755 : W := mkw 0x781ff94bf0adb925 0x1e07fe52fc2b6e49 0x101ff803f00ff003 0x0407fe00fc03fc00

def z756 : W := mkw 0x07e002240f500258 0x01f8008903d40096 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z757 : W := mkw 0x5fffb7fb65400000 0x17ffedfed9500000 0x3bfffffff1f00000 0x0efffffffc7c0000

def z758 : W := mkw 0x27e15ef9bfec3eb4 0x49f857be6ffb0fad 0x1303ff03fc0c7701 0x44c0ffc0ff031dc0

def z759 : W := mkw 0x2a964d869abefdec 0x8aa59361a6afbf7b 0xc71c07000fffffff 0xf1c701c003ffffff

def z760 : W := mkw 0x17faa6b40f5246d8 0x45fea9ad03d491b6 0xfffffffc0fffffff 0xffffffff03ffffff

def z761 : W := mkw 0x014c8322d5058b15 0x005320c8b54162c5 0x7b5cc723fc038f1e 0xded731c8ff00e3c7

def z762 : W := mkw 0x0148c220958d0a14 0x0052308825634285 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z763 : W := mkw 0x5c1fb14f6f5006d8 0x5707ec53dbd401b6 0xd41ff803fff00ffc 0xf507fe00fffc03ff

def z764 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xec40002003fc78fd 0xbb10000800ff1e3f

def z765 : W := mkw 0x0bdf97eb60000000 0x02f7e5fad8000000 0x3bfffffff0000000 0x0efffffffc000000

def z766 : W := mkw 0x029601028a06dda0 0x80a58040a281b768 0xbf9f07038e0fffe3 0xefe7c1c0e383fff8

def z767 : W := mkw 0x2005594bf0acb925 0x08015652fc2b2e49 0x1003f803f00c7001 0x0400fe00fc031c00

def z768 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xec8000c003fc78fd 0xbb20003000ff1e3f

def z769 : W := mkw 0x5bffb7fb6f03c791 0x96ffedfedbc0f1e4 0x3bfffffffc038702 0x4effffffff00e1c0

def z770 : W := mkw 0x5bffb7fb60000210 0x16ffedfed8000084 0x7bfffffff0000f1c 0xdefffffffc0003c7

def z771 : W := mkw 0x27e048049ffc386c 0x09f8120127ff0e1b 0xe7e000000ffc78fd 0xb9f8000003ff1e3f

def z772 : W := mkw 0x4a9717fb60000000 0x12a5c5fed8000000 0x3bfffffff0000000 0x0efffffffc000000

def z773 : W := mkw 0x280517eff0149ffd 0x8a0145fbfc0527ff 0xc80007fff0000ffc 0xf20001fffc0003ff

def z774 : W := mkw 0x01444322958c8b14 0x005110c8a56322c5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z775 : W := mkw 0x13fae80005a92000 0x04feba00016a4800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z776 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x3ffffffff3f00000 0x0ffffffffcfc0000

def z777 : W := mkw 0x5bedb7fb60000000 0x16fb6dfed8000000 0x2be0fffff0000000 0x0af83ffffc000000

def z778 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x10fff80003fff003 0x043ffe0000fffc00

def z779 : W := mkw 0x0d7703778556db78 0xc35dc0dde155b6de 0x507f003f81fff01f 0x141fc00fe07ffc07

def z780 : W := mkw 0x2001484590bc386c 0x08005211642f0e1b 0xc48300c003fc78fd 0xb120c03000ff1e3f

def z781 : W := mkw 0x901aeeb400bb66d8 0x6406bbad002ed9b6 0xd81ffffc000fffff 0xf607ffff0003ffff

def z782 : W := mkw 0x9d6dedc385edbda0 0xa75b7b70e17b6f68 0x8860ffc381f00fe0 0xe2183ff0e07c03f8

def z783 : W := mkw 0x0001104920000000 0x0000441248000000 0x10a3f8dff0000000 0x0428fe37fc000000

def z784 : W := mkw 0xcc055ffb6feb6000 0x330157fedbfad800 0x0c0007fffffff003 0x030001fffffffc00

def z785 : W := mkw 0x5fffb7fb6f400000 0x17ffedfedbd00000 0x3bfffffffc000000 0x0effffffff000000

def z786 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x7fdfc723ff8fff1f 0xdff7f1c8ffe3ffc7

def z787 : W := mkw 0x2a965d8e3abae5cc 0x8aa597638eaeb973 0x437cff3c7df3871e 0x50df3fcf1f7ce1c7

def z788 : W := mkw 0x029208000a226000 0x00a4820002889800 0x37bf38000e7ff003 0x0defce00039ffc00

def z789 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0xbfff07ff8e0fffe3 0xefffc1ffe383fff8

def z790 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0x80000000027c70e1 0x20000000009f1c38

def z791 : W := mkw 0x57e8a6b44f5006d8 0x55fa29ad13d401b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z792 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xc7a007dc0ff00ffc 0xf1e801f703fc03ff

def z793 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x07bf38000ffff003 0x01efce0003fffc00

def z794 : W := mkw 0x5bffb7fb6a02c580 0x96ffedfeda80b160 0xbffffffffe038fe2 0xefffffffff80e3f8

def z795 : W := mkw 0x5bffb7fb6a000000 0x16ffedfeda800000 0x3ffffffffe000000 0x0fffffffff800000

def z796 : W := mkw 0x00044322d08c8b15 0x000110c8b42322c5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z797 : W := mkw 0x028114c92a000480 0x00a045324a800120 0xbfe3fffffe000fe0 0xeff8ffffff8003f8

def z798 : W := mkw 0x0eb705c38a46dda0 0x83adc170e291b768 0xbfbf07c38e7fffe3 0xefefc1f0e39ffff8

def z799 : W := mkw 0x101bb04920000000 0x0406ec1248000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z800 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xc000000001f008fc 0xb0000000007c023f

def z801 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xffe0c7fffff00ffc 0xfff831fffffc03ff

def z802 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x171ff8000ffff003 0x05c7fe0003fffc00

def z803 : W := mkw 0x5bffb7fb6a024000 0x16ffedfeda809000 0x3bfffffffc038002 0x0effffffff00e000

def z804 : W := mkw 0x0a9605828a06dda0 0x82a58160a281b768 0xaf9c07c00e0fffe3 0xebe701f00383fff8

def z805 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x7fffff23fd8f8f1e 0xdfffffc8ff63e3c7

def z806 : W := mkw 0x5ab374d9b58d8b15 0x16acdd366d6362c5 0x44a338dc0d8f8f1e 0xd128ce370363e3c7

def z807 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xe4e0000003fc78fd 0xb938000000ff1e3f

def z808 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0x971f07038e0fffe3 0xe5c7c1c0e383fff8

def z809 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0xbfffffc38e0fffe3 0xeffffff0e383fff8

def z810 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xffe3fffffffc7ffd 0xfff8ffffffff1fff

def z811 : W := mkw 0x5fffb7fb6f400210 0x17ffedfedbd00084 0x7ffffffffff00f1c 0xdffffffffffc03c7

def z812 : W := mkw 0x014cc102958d8904 0x00533040a5636241 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z813 : W := mkw 0x17faa6b40f5006d8 0x45fea9ad03d401b6 0xeffc07fc0ff00ffc 0xfbff01ff03fc03ff

def z814 : W := mkw 0x2005114ff014996d 0x08014453fc05265b 0xc80000fff00008fc 0xb200003ffc00023f

def z815 : W := mkw 0x97faeeb00feb6210 0x25febbac03fad884 0x7ffffffc0fffff1f 0xdfffffff03ffffc7

def z816 : W := mkw 0x029304c18a065ca0 0x00a4c13062819728 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z817 : W := mkw 0x116ce322d58d8b15 0x045b38c8b56362c5 0x7f7cff23fd8f8f1e 0xdfdf3fc8ff63e3c7

def z818 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0x939f07c38e0ff7e3 0x64e7c1f0e383fdf8

def z819 : W := mkw 0x0161127920000000 0x0058449e48000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z820 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x3ffffffffc0f8002 0x0fffffffff03e000

def z821 : W := mkw 0x97faea204feb6000 0x25feba8813fad800 0x37fff8207ffff003 0x0dfffe081ffffc00

def z822 : W := mkw 0x03e006b405100258 0x00f801ad01440096 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z823 : W := mkw 0x680517fff0149b7d 0x1a0145fffc0526df 0xc80007fff0000ffc 0xf20001fffc0003ff

def z824 : W := mkw 0x781ff94bf0aef924 0x9e07fe52fc2bbe49 0x101ff803f00ff003 0x0407fe00fc03fc00

def z825 : W := mkw 0x014c8322d5058b15 0x005320c8b54162c5 0x6f5c0723fd838f1e 0xdbd701c8ff60e3c7

def z826 : W := mkw 0x4a9715cbea06dda0 0x92a5c572fa81b768 0xbf9f07c3fe0fffe3 0xefe7c1f0ff83fff8

def z827 : W := mkw 0x214d9b6f6531b379 0x085366dbd94c6cde 0x83bf3fdc0e73f7e3 0x60efcff7039cfdf8

def z828 : W := mkw 0x0a9705c3da06dda5 0x82a5c170f681b769 0xbf9f07c3fe0fffe3 0xefe7c1f0ff83fff8

def z829 : W := mkw 0x07e886b40f5106d8 0x41fa21ad03d441b6 0xeffc07fc0ff38ffe 0xfbff01ff03fce3ff

def z830 : W := mkw 0x957ae8000feb6000 0x255eba0003fad800 0x147ff8000ffff003 0x051ffe0003fffc00

def z831 : W := mkw 0x0001104da0141868 0x000044136805061a 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z832 : W := mkw 0x028505c38a049da0 0x00a14170e2812768 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z833 : W := mkw 0x8548c8000feb6000 0x2152320003fad800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z834 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x0b7cfffff0000000 0x02df3ffffc000000

def z835 : W := mkw 0x97fae8005feb6005 0x25feba0017fad801 0x37fff8007ffff003 0x0dfffe001ffffc00

def z836 : W := mkw 0x597fb37b60000000 0x165fecded8000000 0x3b7fff3ff0000000 0x0edfffcffc000000

def z837 : W := mkw 0xa40048049afe786c 0x2900120126bf9e1b 0xc400000003fc78fd 0xb100000000ff1e3f

def z838 : W := mkw 0x97fbb0492f434000 0x25feec124bd0d000 0x3bfff8fffc038002 0x0efffe3fff00e000

def z839 : W := mkw 0x597fb37b60000000 0x165fecded8000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z840 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0x879f07c00e0fffe3 0xe1e7c1f00383fff8

def z841 : W := mkw 0x5ab735dbaa06dda0 0x96adcd76ea81b768 0xbffffffffe0fffe3 0xefffffffff83fff8

def z842 : W := mkw 0x0141126925000210 0x0050449a49400084 0x7fe3fffffd800f1c 0xdff8ffffff6003c7

def z843 : W := mkw 0x13fea7b240000000 0x04ffa9ec90000000 0x3bfffffff0000000 0x0efffffffc000000

def z844 : W := mkw 0x0a9705c380049920 0x02a5c170e0012648 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z845 : W := mkw 0x2000480495bd386c 0x08001201256f4e1b 0xc40000000ffff8ff 0xb100000003fffe3f

def z846 : W := mkw 0x5ab334d920000000 0x16accd3648000000 0x10a3f8dff0000000 0x0428fe37fc000000

def z847 : W := mkw 0x17f226b40f5006d8 0x45fc89ad03d401b6 0xefe33ffc0ff00ffc 0xfbf8cfff03fc03ff

def z848 : W := mkw 0x0004010290048904 0x00010040a4012241 0x7f1c0723fc0f8f1e 0xdfc701c8ff03e3c7

def z849 : W := mkw 0x028405828a06dda0 0x80a10160a281b768 0xbf9c07c38e0fffe3 0xefe701f0e383fff8

def z850 : W := mkw 0x014ccb22d5adab15 0x005332c8b56b6ac5 0x7f7cff23fdff8f1e 0xdfdf3fc8ff7fe3c7

def z851 : W := mkw 0x5fffb7fb6f418791 0x57ffedfedbd061e4 0x3bfffffffc038702 0x4effffffff00e1c0

def z852 : W := mkw 0x0eb705d38a46dda0 0xc3adc174e291b768 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z853 : W := mkw 0x5bffb7fb6a02c580 0x96ffedfeda80b160 0x3ffffffffe0ff703 0x4fffffffff83fdc0

def z854 : W := mkw 0x96bae8000aeb6000 0x25aeba0002bad800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z855 : W := mkw 0x5ffea7b24f42c790 0xd7ffa9ec93d0b1e4 0x031c07000c038702 0x40c701c00300e1c0

def z856 : W := mkw 0x97e8a6b40f5106d8 0x65fa29ad03d441b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z857 : W := mkw 0x97fea7b24f43c791 0x65ffa9ec93d0f1e4 0x031c07000c038702 0x40c701c00300e1c0

def z858 : W := mkw 0x0000480000a82000 0x00001200002a0800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z859 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0x4000000001fc701d 0x10000000007f1c07

def z860 : W := mkw 0x5bffb5db60000000 0x16ffed76d8000000 0x33fff8dff0000000 0x0cfffe37fc000000

def z861 : W := mkw 0x0001104920000000 0x0000441248000000 0x3ce3f8fff3f00000 0x0f38fe3ffcfc0000

def z862 : W := mkw 0x5169b27960000000 0x145a6c9e58000000 0x1063f83ff0000000 0x0418fe0ffc000000

def z863 : W := mkw 0x97faec800feb6480 0x25febb2003fad920 0xb7fff8c00ffff0e3 0x2dfffe3003fffc38

def z864 : W := mkw 0x2005114fb014996c 0x08014453ec05265b 0xc80007fff0000ffc 0xf20001fffc0003ff

def z865 : W := mkw 0x07e886b40f5006d8 0x41fa21ad03d401b6 0xfffcc7fc0ff00ffc 0xffff31ff03fc03ff

def z866 : W := mkw 0x5bffb7fb60025020 0x96ffedfed8009408 0x3bfffffff0007001 0x0efffffffc001c00

def z867 : W := mkw 0x5bffb7fb6f000690 0x16ffedfedbc001a4 0xffffffffff800ffc 0xffffffffffe003ff

def z868 : W := mkw 0x5bffb7fb60024000 0x16ffedfed8009000 0x3bfffffff00ff003 0x0efffffffc03fc00

def z869 : W := mkw 0x000116f920000000 0x000045be48000000 0x38e3fffff0000000 0x0e38fffffc000000

def z870 : W := mkw 0x5bffb7fb6a024480 0x16ffedfeda809120 0xbffffffffe0fffe3 0xefffffffff83fff8

def z871 : W := mkw 0x5ab737fb60000000 0x16adcdfed8000000 0x38e3fffff0000000 0x0e38fffffc000000

def z872 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xcb6007fc0df00ffc 0xf2d801ff037c03ff

def z873 : W := mkw 0x014cc32255898315 0x005330c8956260c5 0x7b5cc723fd83871e 0x5ed731c8ff60e1c7

def z874 : W := mkw 0x5bffb7fb65000000 0x16ffedfed9400000 0x3ffffffffd800000 0x0fffffffff600000

def z875 : W := mkw 0x2001184d20303068 0x08004613480c0c1a 0xfce3f8fff3f078fd 0xbf38fe3ffcfc1e3f

def z876 : W := mkw 0x054002240f5006d8 0x4150008903d401b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z877 : W := mkw 0x07f248000fea6000 0x01fc920003fa9800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z878 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xc8e3f8fff3f078fd 0xb238fe3ffcfc1e3f

def z879 : W := mkw 0x914ceb22d5adab15 0x24533ac8b56b6ac5 0x7f5cff23fd8f8f1e 0xdfd73fc8ff63e3c7

def z880 : W := mkw 0x0a9715cbaa06dda0 0x82a5c572ea81b768 0xbf9f07fffe0fffe3 0xefe7c1ffff83fff8

def z881 : W := mkw 0x5bffb7fb60000480 0x16ffedfed8000120 0xbbfffffff0000fe0 0xeefffffffc0003f8

def z882 : W := mkw 0x080515cb20000000 0x02014572c8000000 0x38e3fffff0000000 0x0e38fffffc000000

def z883 : W := mkw 0x240048049afc3cec 0x4900120126bf0f3b 0xc400000003fc78fd 0xb100000000ff1e3f

def z884 : W := mkw 0x00044322d58d8b15 0x000110c8b56362c5 0x7f1c0723fd8f8f1e 0xdfc701c8ff63e3c7

def z885 : W := mkw 0x2001584d30b8306c 0x080056134c2e0c1b 0xf8e3f8fff3f070fd 0x3e38fe3ffcfc1c3f

def z886 : W := mkw 0x0560023405500258 0x4158008d01540096 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z887 : W := mkw 0x07e8c8000fe92000 0x01fa320003fa4800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z888 : W := mkw 0x00044102958d8b15 0x00011040a56362c5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z889 : W := mkw 0x029605828a06cd80 0x00a58160a281b360 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z890 : W := mkw 0x0000100820000000 0x0000040208000000 0x3860f83ff0000000 0x0e183e0ffc000000

def z891 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0xbffff8c00ffff8e3 0xaffffe3003fffe38

def z892 : W := mkw 0x0a9715cbaa06dda0 0x82a5c572ea81b768 0xbf9fffc3fe0fffe3 0xefe7fff0ff83fff8

def z893 : W := mkw 0x4001127960000000 0x1000449e58000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z894 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xcf0007fc0ff00ffc 0xf3c001ff03fc03ff

def z895 : W := mkw 0x7168fa3c75b9225d 0x1c5a3e8f1d6e4897 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z896 : W := mkw 0x840048049fffefdd 0x6100120127fffbf7 0xc40000000fffffff 0xf100000003ffffff

def z897 : W := mkw 0x5bffb7fb60018101 0x16ffedfed8006040 0x3bfffffff0038002 0x0efffffffc00e000

def z898 : W := mkw 0x5fffb7fb6f42c790 0xd7ffedfedbd0b1e4 0x3bfffffffc038702 0x4effffffff00e1c0

def z899 : W := mkw 0x0001584d20b82048 0x00005613482e0812 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z900 : W := mkw 0x0ab705d38a06dda0 0x82adc174e281b768 0xbfbf07df8e0fffe3 0xefefc1f7e383fff8

def z901 : W := mkw 0x280517ffb0149ffc 0xca0145ffec0527ff 0xc80007fff0000ffc 0xf20001fffc0003ff

def z902 : W := mkw 0xb7fae8049fff786c 0x2dfeba0127ffde1b 0xc71c00000ffff8ff 0xb1c7000003fffe3f

def z903 : W := mkw 0x5fffb7fb6f424000 0x17ffedfedbd09000 0x3ffffffffffff003 0x0ffffffffffffc00

def z904 : W := mkw 0x0008c80000a92000 0x00023200002a4800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z905 : W := mkw 0x200048049abc3cec 0x0800120126af0f3b 0xc40000000ffc7ffd 0xf100000003ff1fff

def z906 : W := mkw 0x2eb31cdd2a7274e8 0xcbacc7374a9c9d3a 0x80a338dc027070e1 0x2028ce37009c1c38

def z907 : W := mkw 0x07e116f92f400690 0x41f845be4bd001a4 0x3be3fffffc000700 0x4ef8ffffff0001c0

def z908 : W := mkw 0x0a9605828a06dda0 0x82a58160a281b768 0xbf1c07038e0fffe3 0xefc701c0e383fff8

def z909 : W := mkw 0x12b3304920000000 0x04accc1248000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z910 : W := mkw 0x96b228000a626000 0x25ac8a0002989800 0x10bf3800027ff003 0x042fce00009ffc00

def z911 : W := mkw 0x5bf336f920000000 0x16fccdbe48000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z912 : W := mkw 0x5ab735db20000000 0x16adcd76c8000000 0x3bfffffff0000000 0x0efffffffc000000

def z913 : W := mkw 0xdfffb7fb6f434000 0x37ffedfedbd0d000 0x3ffffffffff38002 0x0ffffffffffce000

def z914 : W := mkw 0xd568fa3c65f92258 0x755a3e8f197e4896 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z915 : W := mkw 0x02a114d920000000 0x00a8453648000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z916 : W := mkw 0x97faeeb00feb6690 0x65febbac03fad9a4 0x7fffff200fffff1f 0xdfffffc803ffffc7

def z917 : W := mkw 0x014c932a60000000 0x005324ca98000000 0x3b7cff3ff0000000 0x0edf3fcffc000000

def z918 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xffe3fffc0ff00ffc 0xfff8ffff03fc03ff

def z919 : W := mkw 0x5fffb7fb65400210 0x57ffedfed9500084 0x3bfffffff0000000 0x0efffffffc000000

def z920 : W := mkw 0x014cc322d58d9b35 0x005330c8b56366cd 0xff5cc723ff8fffff 0xffd731c8ffe3ffff

def z921 : W := mkw 0x0a9605828a06dda0 0x82a58160a281b768 0xb79f07000e0fffe3 0xede7c1c00383fff8

def z922 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x7ffffffff180081c 0x9ffffffffc600207

def z923 : W := mkw 0x0a9705c39a06dda4 0x82a5c170e681b769 0xff9f07e3fe0fffff 0xffe7c1f8ff83ffff

def z924 : W := mkw 0x5fffb7fb6f400480 0x17ffedfedbd00120 0xbffffffffff00fe0 0xeffffffffffc03f8

def z925 : W := mkw 0x056006b4055006d8 0x415801ad015401b6 0xece007fc03f00ffc 0xfb3801ff00fc03ff

def z926 : W := mkw 0x0293104920000000 0x00a4c41248000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z927 : W := mkw 0x03c006a40f1006d8 0x00f001a903c401b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z928 : W := mkw 0x07f206b40f5246d8 0x41fc81ad03d491b6 0xefe307fc0ff07ffd 0xfbf8c1ff03fc1fff

def z929 : W := mkw 0x957ae80005eb6000 0x255eba00017ad800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z930 : W := mkw 0x9eb725c38a46dda0 0xa7adc970e291b768 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z931 : W := mkw 0x016cc332d58d8b15 0x005b30ccb56362c5 0x7f7cc73ffd8f8f1e 0xdfdf31cfff63e3c7

def z932 : W := mkw 0x53e9b6f960000000 0x14fa6dbe58000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z933 : W := mkw 0x07e006b40f5246d8 0x41f801ad03d491b6 0xefe007fc0fffffff 0xfbf801ff03ffffff

def z934 : W := mkw 0x0005136b60000000 0x000144dad8000000 0x38e3fffff0000000 0x0e38fffffc000000

def z935 : W := mkw 0x581fb14b60000000 0x1607ec52d8000000 0x107ff83ff0000000 0x041ffe0ffc000000

def z936 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x3ffffffffc000f00 0xcfffffffff0003c0

def z937 : W := mkw 0x96b268000feb6000 0x25ac9a0003fad800 0x37bf38000ffff003 0x0defce0003fffc00

def z938 : W := mkw 0x0001104920000000 0x0000441248000000 0x1803f8fff0000000 0x0600fe3ffc000000

def z939 : W := mkw 0x97faa6b40f5346d8 0x65fea9ad03d4d1b6 0xffff07fc0fffffff 0xffffc1ff03ffffff

def z940 : W := mkw 0x00000484001004c8 0x0000012100040132 0xece007fc03f00ffc 0xfb3801ff00fc03ff

def z941 : W := mkw 0x2805594bb0acb924 0x8a015652ec2b2e49 0x1003f803f00c7001 0x0400fe00fc031c00

def z942 : W := mkw 0x0149904920000000 0x0052641248000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z943 : W := mkw 0x580db7fb60000000 0x16036dfed8000000 0x0800fffff0000000 0x02003ffffc000000

def z944 : W := mkw 0x2000480490bcb96c 0x08001201242f2e5b 0xc40000000fffffff 0xf100000003ffffff

def z945 : W := mkw 0x4a9715dbaa06dda0 0x92a5c576ea81b768 0xbf9f07df8e0fffe3 0xefe7c1f7e383fff8

def z946 : W := mkw 0x0a9605820a02c580 0x82a581608280b160 0xbf9f07c00e0fffe3 0xefe7c1f00383fff8

def z947 : W := mkw 0x014cc32245890210 0x005330c891624084 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z948 : W := mkw 0xb7fbb04dbf57586c 0x2dfeec136fd5d61b 0xcb1c00fffc0388fe 0xb2c7003fff00e23f

def z949 : W := mkw 0x07f206b40f5246d8 0x41fc81ad03d491b6 0xeffc07fc0ff38ffe 0xfbff01ff03fce3ff

def z950 : W := mkw 0x21404a2495bc3a7c 0x08501289256f0e9f 0xef4007200ffc7ffd 0xfbd001c803ff1fff

def z951 : W := mkw 0x5ab725d38a06dda0 0x96adc974e281b768 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z952 : W := mkw 0xa40048049ffffdec 0xa900120127ffff7b 0xc40000000fffffff 0xf100000003ffffff

def z953 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x13bff8000e7ff003 0x04effe00039ffc00

def z954 : W := mkw 0x581fb14b60000000 0x1607ec52d8000000 0x181ff8fff0000000 0x0607fe3ffc000000

def z955 : W := mkw 0x000cc102d08d8905 0x00033040b4236241 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z956 : W := mkw 0x000006b4001006d8 0x400001ad000401b6 0xc86007fc01f00ffc 0xf21801ff007c03ff

def z957 : W := mkw 0x06acc596dadd8dcd 0x41ab3165b6b76373 0x90bcc0dff27f80e2 0x242f3037fc9fe038

def z958 : W := mkw 0x07e886b44f5106d9 0x41fa21ad13d441b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z959 : W := mkw 0x5bffb7fb65010000 0x16ffedfed9404000 0x3bfffffffc038002 0x0effffffff00e000

def z960 : W := mkw 0x5bffb7fb60008100 0x16ffedfed8002040 0x3bfffffffc038702 0x4effffffff00e1c0

def z961 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0xbfdfc7e3fe0fffe3 0xeff7f1f8ff83fff8

def z962 : W := mkw 0x000cc322d08d8b15 0x000330c8b42362c5 0x7f1cc723fc0f8f1e 0xdfc731c8ff03e3c7

def z963 : W := mkw 0x901ae80000ab6000 0x2406ba00002ad800 0x141ff80003fff003 0x0507fe0000fffc00

def z964 : W := mkw 0xbeb33ccd2a7274e8 0xafaccf334a9c9d3a 0x80a338dc027070e1 0x2028ce37009c1c38

def z965 : W := mkw 0x5bfeb7ba60000000 0x16ffadee98000000 0x3b7cff3ff0000000 0x0edf3fcffc000000

def z966 : W := mkw 0x200048049abe7cec 0x8800120126af9f3b 0xc400000003fc78fd 0xb100000000ff1e3f

def z967 : W := mkw 0x97fae8000feb6480 0x25feba0003fad920 0xb7fff8000fffffe3 0xedfffe0003fffff8

def z968 : W := mkw 0x0012480000aa6000 0x00049200002a9800 0x34fff80003fff003 0x0d3ffe0000fffc00

def z969 : W := mkw 0x27e04eb49ffc3efc 0x49f813ad27ff0fbf 0xc70007000ffc7ffd 0xf1c001c003ff1fff

def z970 : W := mkw 0x480114d920000000 0x1200453648000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z971 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x7ffcc723ffff8f1e 0xdfff31c8ffffe3c7

def z972 : W := mkw 0x97faa6b40f5346d8 0x65fea9ad03d4d1b6 0xfffffffc0ff38ffe 0xffffffff03fce3ff

def z973 : W := mkw 0x028114c920000000 0x00a0453248000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z974 : W := mkw 0x480517fb60000000 0x120145fed8000000 0x1803fffff0000000 0x0600fffffc000000

def z975 : W := mkw 0x516ce332d58d8b15 0x145b38ccb56362c5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z976 : W := mkw 0xdfffb7fb6f43c580 0xb7ffedfedbd0f160 0x3bfffffffc038702 0x4effffffff00e1c0

def z977 : W := mkw 0xdffaec900feb6000 0x37febb2403fad800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z978 : W := mkw 0x1ab725c38a06dda0 0x86adc970e281b768 0xbfbf3fc38e0fffe3 0xefefcff0e383fff8

def z979 : W := mkw 0x068004840f5006d8 0x41a0012103d401b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z980 : W := mkw 0x200048049fbffffd 0x8800120127efffff 0xc40000000fffffff 0xf100000003ffffff

def z981 : W := mkw 0x97faea300feb6000 0x25feba8c03fad800 0x37fff83c0ffff003 0x0dfffe0f03fffc00

def z982 : W := mkw 0xb6b33cdd2a7274e8 0x6daccf374a9c9d3a 0x80a338dc027070e1 0x2028ce37009c1c38

def z983 : W := mkw 0x028006b40a1006d8 0x40a001ad028401b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z984 : W := mkw 0x040006b4055006d8 0x410001ad015401b6 0xc80007fc01f00ffc 0xf20001ff007c03ff

def z985 : W := mkw 0x5bffb7fb6a000480 0x16ffedfeda800120 0x3bfffffffc000700 0x4effffffff0001c0

def z986 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0xbfff07c38fffffe3 0xefffc1f0e3fffff8

def z987 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0x8f1c07c38e0fffe3 0xe3c701f0e383fff8

def z988 : W := mkw 0x494d97fb60000000 0x125365fed8000000 0x3bfffffff0000000 0x0efffffffc000000

def z989 : W := mkw 0x97faea200feb6210 0x25feba8803fad884 0x77fff8200ffff01f 0x1dfffe0803fffc07

def z990 : W := mkw 0x2000480490bdb96d 0x08001201242f6e5b 0xc400000003fff8ff 0xb100000000fffe3f

def z991 : W := mkw 0x5bffb7fb6a024480 0x96ffedfeda809120 0x3bfffffff0000000 0x0efffffffc000000

def z992 : W := mkw 0x029701438a06d920 0x00a5c050e281b648 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z993 : W := mkw 0x5a9fb7fb60000000 0x16a7edfed8000000 0x3b9ffffff0000000 0x0ee7fffffc000000

def z994 : W := mkw 0x956ce322d5cd8b15 0x255b38c8b57362c5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z995 : W := mkw 0x0817114b20000000 0x0205c452c8000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z996 : W := mkw 0x2001584db0bc386c 0x080056136c2f0e1b 0xd0e3f8fff3fc70fd 0x3438fe3ffcff1c3f

def z997 : W := mkw 0x2001584db0bcb96c 0x080056136c2f2e5b 0xfce3f8ffffffffff 0xff38fe3fffffffff

def z998 : W := mkw 0x5bffb7fb600014a0 0x96ffedfed8000528 0xbbfffffff00000e0 0x2efffffffc000038

def z999 : W := mkw 0x0001104920000000 0x0000441248000000 0x1063f83ff0000000 0x0418fe0ffc000000

def z1000 : W := mkw 0x5a9735cbaa06dda0 0x96a5cd72ea81b768 0xbf9f3fc38e0fffe3 0xefe7cff0e383fff8

def z1001 : W := mkw 0x06a004940f5006d8 0x41a8012503d401b6 0xefa007dc0ff00ffc 0xfbe801f703fc03ff

def z1002 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x3ffff823fffff003 0x0ffffe08fffffc00

def z1003 : W := mkw 0x97fae8000feb6690 0x65feba0003fad9a4 0x37fff8000ffff703 0x4dfffe0003fffdc0

def z1004 : W := mkw 0x596db37b60000000 0x165b6cded8000000 0x0060f83ff0000000 0x00183e0ffc000000

def z1005 : W := mkw 0x2148ca2455b9225d 0x08523289156e4897 0x4040c02071f0001c 0x101030081c7c0007

def z1006 : W := mkw 0x941ae8000feb6000 0x2506ba0003fad800 0x34fff8000ffff003 0x0d3ffe0003fffc00

def z1007 : W := mkw 0x97fae8001feb6215 0x25feba0007fad885 0x77fff8000ffff01f 0x1dfffe0003fffc07

def z1008 : W := mkw 0x0a9314c920000000 0x02a4c53248000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1009 : W := mkw 0x941ae8000aeb6000 0x2506ba0002bad800 0x101ff800027ff003 0x0407fe00009ffc00

def z1010 : W := mkw 0x2000480490bef96c 0x88001201242fbe5b 0xc400000003fff8ff 0xb100000000fffe3f

def z1011 : W := mkw 0x5bffb7fb60000690 0x56ffedfed80001a4 0x3bfffffff0000700 0x4efffffffc0001c0

def z1012 : W := mkw 0x956ceb22d5edab15 0x255b3ac8b57b6ac5 0x7fffff23ffffff1f 0xdfffffc8ffffffc7

def z1013 : W := mkw 0x014ccb22d5adab15 0x005332c8b56b6ac5 0x7f5cc723ffffff1f 0xdfd731c8ffffffc7

def z1014 : W := mkw 0x014d936b65018311 0x005364dad94060c4 0x3bfffffffc038702 0x4effffffff00e1c0

def z1015 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0xffdf07e38f8fffff 0xfff7c1f8e3e3ffff

def z1016 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x571cc703fd8f8f1e 0xd5c731c0ff63e3c7

def z1017 : W := mkw 0x5a9fb5cb60000000 0x16a7ed72d8000000 0x3bfffffff0000000 0x0efffffffc000000

def z1018 : W := mkw 0x93fae80000ab6000 0x24feba00002ad800 0x37fff80003fff003 0x0dfffe0000fffc00

def z1019 : W := mkw 0x2000480495bc3a7c 0x08001201256f0e9f 0xc40000000ffc7ffd 0xf100000003ff1fff

def z1020 : W := mkw 0x03e006b40a1004c8 0x00f801ad02840132 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z1021 : W := mkw 0x4805114b60000000 0x12014452d8000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1022 : W := mkw 0x014006b4051006d8 0x405001ad014401b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z1023 : W := mkw 0x13fbb6f920000000 0x04feedbe48000000 0x3bfffffff0000000 0x0efffffffc000000

def z1024 : W := mkw 0x581fb5db60000000 0x1607ed76d8000000 0x101ff8dff0000000 0x0407fe37fc000000

def z1025 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0xffdcc7e3ff8f8ffe 0xfff731f8ffe3e3ff

def z1026 : W := mkw 0x97faea200feb6210 0x25feba8803fad884 0x37ffff000ffff703 0x4dffffc003fffdc0

def z1027 : W := mkw 0x200517fff0149ffd 0x480145fffc0527ff 0xc80007fff0000ffc 0xf20001fffc0003ff

def z1028 : W := mkw 0x081701438006d920 0x8205c050e001b648 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z1029 : W := mkw 0x0005114b20000000 0x00014452c8000000 0x3bfffffff0000000 0x0efffffffc000000

def z1030 : W := mkw 0x5bffb7fb6a0254a0 0x96ffedfeda809528 0xbffffffffe0ff0e3 0x2fffffffff83fc38

def z1031 : W := mkw 0xa40048049fff7efc 0x6900120127ffdfbf 0xc40000000fffffff 0xf100000003ffffff

def z1032 : W := mkw 0x7ab33cdd2a3274e8 0x9eaccf374a8c9d3a 0x80a338dc027070e1 0x2028ce37009c1c38

def z1033 : W := mkw 0x96bae8000aeb6000 0x25aeba0002bad800 0x37bff8000e7ff003 0x0deffe00039ffc00

def z1034 : W := mkw 0x5bffb7fb6a0254a0 0x96ffedfeda809528 0xbffffffffe007fe1 0xefffffffff801ff8

def z1035 : W := mkw 0x2805114fb014996c 0x8a014453ec05265b 0xc80000fff00008fc 0xb200003ffc00023f

def z1036 : W := mkw 0x0001104920001020 0x0000441248000408 0xb8e3f8fff20070e1 0x2e38fe3ffc801c38

def z1037 : W := mkw 0x0a9705c30a02d5a0 0x82a5c170c280b568 0xb79f07c00e0ff7e3 0x6de7c1f00383fdf8

def z1038 : W := mkw 0x01440322d5048b15 0x005100c8b54122c5 0x7f5c0723fd8f8f1e 0xdfd701c8ff63e3c7

def z1039 : W := mkw 0x000cc102d58d8b15 0x00033040b56362c5 0x7f1cc703fd8f8f1e 0xdfc731c0ff63e3c7

def z1040 : W := mkw 0x97faec900feb6000 0x25febb2403fad800 0x37fff8dc0ffff003 0x0dfffe3703fffc00

def z1041 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x3ffff8fc0ffff003 0x0ffffe3f03fffc00

def z1042 : W := mkw 0x5bffb7fb65018311 0x16ffedfed94060c4 0x7ffffffffd838f1e 0xdfffffffff60e3c7

def z1043 : W := mkw 0x581fb37b60000000 0x1607ecded8000000 0x101ff83ff0000000 0x0407fe0ffc000000

def z1044 : W := mkw 0x5abfb7fb60000000 0x16afedfed8000000 0x18bffffff0000000 0x062ffffffc000000

def z1045 : W := mkw 0x0001104920000000 0x0000441248000000 0x0860f8fff0000000 0x02183e3ffc000000

def z1046 : W := mkw 0x2001584db0bdb96d 0x080056136c2f6e5b 0xfce3f8fff3fff8ff 0xbf38fe3ffcfffe3f

def z1047 : W := mkw 0x943ae80000eb6000 0x250eba00003ad800 0x103ff800007ff003 0x040ffe00001ffc00

def z1048 : W := mkw 0x2000480490bc3efc 0x48001201242f0fbf 0xc400000003fc7ffd 0xf100000000ff1fff

def z1049 : W := mkw 0x07e110492f400000 0x01f844124bd00000 0x3fe3f8fffff00000 0x0ff8fe3ffffc0000

def z1050 : W := mkw 0xa000480490bf786c 0x28001201242fde1b 0xc400000003fff8ff 0xb100000000fffe3f

def z1051 : W := mkw 0x680517fff0149dec 0x9a0145fffc05277b 0xc80007fff0000ffc 0xf20001fffc0003ff

def z1052 : W := mkw 0x0a9314c92a0254a0 0x82a4c5324a809528 0xb8e3f8fff20070e1 0x2e38fe3ffc801c38

def z1053 : W := mkw 0x280515cfa0149de8 0x8a014573e805277a 0x880007df80000fe0 0xe20001f7e00003f8

def z1054 : W := mkw 0x014c832245018311 0x005320c8914060c4 0x7f5cc723fd838f1e 0xdfd731c8ff60e3c7

def z1055 : W := mkw 0x040006b40f5006d8 0x410001ad03d401b6 0xece007fc0ff00ffc 0xfb3801ff03fc03ff

def z1056 : W := mkw 0x5fffb7fb6f400690 0x57ffedfedbd001a4 0x3ffffffffff00700 0x4ffffffffffc01c0

def z1057 : W := mkw 0x97fae8000aeb6000 0x25feba0002bad800 0x33fff800027ff003 0x0cfffe00009ffc00

def z1058 : W := mkw 0x96b268000aea6000 0x25ac9a0002ba9800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1059 : W := mkw 0x2a9314cd2a1254e8 0x8aa4c5334a84953a 0x808300dc020070e1 0x2020c03700801c38

def z1060 : W := mkw 0xdfffb7fb6f434690 0x77ffedfedbd0d1a4 0x3bfffffffc038702 0x4effffffff00e1c0

def z1061 : W := mkw 0x5021305920000000 0x14084c1648000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1062 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x137ff8000dfff003 0x04dffe00037ffc00

def z1063 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x4f1c0723fd8f8f1e 0xd3c701c8ff63e3c7

def z1064 : W := mkw 0x97faea200feb6000 0x25feba8803fad800 0x3fffff200ffff003 0x0fffffc803fffc00

def z1065 : W := mkw 0x081705c38006dda0 0x8205c170e001b768 0xbf1f07c38c0fffe3 0xefc7c1f0e303fff8

def z1066 : W := mkw 0x2000480490bc284c 0x08001201242f0a13 0x4400000001fc081c 0x91000000007f0207

def z1067 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x7ffff8200ffff81f 0x9ffffe0803fffe07

def z1068 : W := mkw 0x581fb7fb60000000 0x1607edfed8000000 0x38fffffff0000000 0x0e3ffffffc000000

def z1069 : W := mkw 0x2000480495bd3a7d 0x08001201256f4e9f 0xc400000003fc78fd 0xb100000000ff1e3f

def z1070 : W := mkw 0x240048049ffc386c 0x0900120127ff0e1b 0xc40000000ffc78fd 0xb100000003ff1e3f

def z1071 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xc0000000000c78fd 0xb000000000031e3f

def z1072 : W := mkw 0x97faec800feb6480 0x25febb2003fad920 0x37ffff000ffff703 0x4dffffc003fffdc0

def z1073 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x5b1cc723fc0f8f1e 0xd6c731c8ff03e3c7

def z1074 : W := mkw 0x056006b40f5006d8 0x415801ad03d401b6 0xcc6007fc0ff00ffc 0xf31801ff03fc03ff

def z1075 : W := mkw 0x0000022400100258 0x0000008900040096 0xece007fc03f00ffc 0xfb3801ff00fc03ff

def z1076 : W := mkw 0x581fb14b60000000 0x1607ec52d8000000 0x10bff8dff0000000 0x042ffe37fc000000

def z1077 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x535cc723fd8f871e 0x54d731c8ff63e1c7

def z1078 : W := mkw 0x0bf717fb20000000 0x02fdc5fec8000000 0x3bfffffff0000000 0x0efffffffc000000

def z1079 : W := mkw 0x97faea205feb6215 0x25feba8817fad885 0x7fffff207fffff1f 0xdfffffc81fffffc7

def z1080 : W := mkw 0xdbffb7fb60034000 0x36ffedfed800d000 0x3bfffffff0038002 0x0efffffffc00e000

def z1081 : W := mkw 0x97faa8000f636000 0x25feaa0003d8d800 0x37bf38000e7ff003 0x0defce00039ffc00

def z1082 : W := mkw 0x516db37b60000000 0x145b6cded8000000 0x3bfffffff0000000 0x0efffffffc000000

def z1083 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0x137fff3ff0000000 0x04dfffcffc000000

def z1084 : W := mkw 0x5fffb7fb6a400480 0x57ffedfeda900120 0x3bfffffff0000000 0x0efffffffc000000

def z1085 : W := mkw 0x5bffb7fb60001020 0x16ffedfed8000408 0xbbfffffff20070e1 0x2efffffffc801c38

def z1086 : W := mkw 0x2000480495bdab5d 0x08001201256f6ad7 0x440000000dff8f1e 0xd1000000037fe3c7

def z1087 : W := mkw 0x0004010280049920 0x00010040a0012648 0xbf1c07038e0fffe3 0xefc701c0e383fff8

def z1088 : W := mkw 0x0141126920000000 0x0050449a48000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z1089 : W := mkw 0x1bffb5cb20000000 0x06ffed72c8000000 0x3bfffffff0000000 0x0efffffffc000000

def z1090 : W := mkw 0x2000480490bc386c 0x08001201242f0e1b 0xf483000003fc78fd 0xbd20c00000ff1e3f

def z1091 : W := mkw 0x2400480495fc3a7c 0x49001201257f0e9f 0xc400000003fc78fd 0xb100000000ff1e3f

def z1092 : W := mkw 0x0001104920000000 0x0000441248000000 0xbce3f8fff20008e0 0xaf38fe3ffc800238

def z1093 : W := mkw 0x07e006b4055006d8 0x41f801ad015401b6 0xebe007fc01f00ffc 0xfaf801ff007c03ff

def z1094 : W := mkw 0x000006b4001006d8 0x400001ad000401b6 0xcc0007fc03f00ffc 0xf30001ff00fc03ff

def z1095 : W := mkw 0x5169b27960000000 0x145a6c9e58000000 0x0860f8fff0000000 0x02183e3ffc000000

def z1096 : W := mkw 0x5bfbb4d920000000 0x16feed3648000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z1097 : W := mkw 0x97f228000f626000 0x25fc8a0003d89800 0x37ff38000ffff003 0x0dffce0003fffc00

def z1098 : W := mkw 0x080505c380049da0 0x82014170e0012768 0xbf9f07c38e0fffe3 0xefe7c1f0e383fff8

def z1099 : W := mkw 0x5fffb7fb6f400690 0x57ffedfedbd001a4 0xbffffffffe000fe0 0xefffffffff8003f8

def z1100 : W := mkw 0x07e886b44f5006d8 0x41fa21ad13d401b6 0xefe0c7fc7ff00ffc 0xfbf831ff1ffc03ff

def z1101 : W := mkw 0x014c8322c5048b10 0x005320c8b14122c4 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z1102 : W := mkw 0x5bffb7fb6002c100 0x96ffedfed800b040 0x3bfffffff0038002 0x0efffffffc00e000

def z1103 : W := mkw 0x0a9715cb2a02c580 0x82a5c572ca80b160 0x3bfffffffc038702 0x4effffffff00e1c0

def z1104 : W := mkw 0x97faeeb00feb6480 0x25febbac03fad920 0xbffffffc0fffffe3 0xefffffff03fffff8

def z1105 : W := mkw 0x081701438a06dda0 0x8205c050e281b768 0xbf1f07038e0fffe3 0xefc7c1c0e383fff8

def z1106 : W := mkw 0x97fae8000feb6000 0x25feba0003fad800 0x3fffff000fffff03 0xcfffffc003ffffc0

def z1107 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xc8e007fc03f00ffc 0xf23801ff00fc03ff

def z1108 : W := mkw 0x596db7fb60000000 0x165b6dfed8000000 0x38e3fffff0000000 0x0e38fffffc000000

def z1109 : W := mkw 0x97faeea00feb6690 0x25febba803fad9a4 0xffffffe00fffffff 0xfffffff803ffffff

def z1110 : W := mkw 0x97faea204feb6211 0x25feba8813fad884 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1111 : W := mkw 0x969ae8000feb6000 0x25a6ba0003fad800 0x379ff8000ffff003 0x0de7fe0003fffc00

def z1112 : W := mkw 0xdffea7b24f434690 0x77ffa9ec93d0d1a4 0x031c07000c038702 0x40c701c00300e1c0

def z1113 : W := mkw 0x97faeeb00feb6690 0x65febbac03fad9a4 0xbfffffc00fffffe3 0xeffffff003fffff8

def z1114 : W := mkw 0x5168b23860000000 0x145a2c8e18000000 0x3860f83ff0000000 0x0e183e0ffc000000

def z1115 : W := mkw 0x595fb7fb60000000 0x1657edfed8000000 0x3b5ffffff0000000 0x0ed7fffffc000000

def z1116 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xffe307fc0ffc7ffd 0xfff8c1ff03ff1fff

def z1117 : W := mkw 0x97faec800feb6000 0x25febb2003fad800 0x3fffffc00ffff003 0x0ffffff003fffc00

def z1118 : W := mkw 0x854ccb22d5edab15 0x215332c8b57b6ac5 0x7f5cc723fdff8f1e 0xdfd731c8ff7fe3c7

def z1119 : W := mkw 0xb81ff94bb0aff924 0xae07fe52ec2bfe49 0x101ff803f00ff003 0x0407fe00fc03fc00

def z1120 : W := mkw 0x941ae80005eb6000 0x2506ba00017ad800 0x101ff80001fff003 0x0407fe00007ffc00

def z1121 : W := mkw 0xb01ff94bf0aff925 0x2c07fe52fc2bfe49 0x101ff803f00ff003 0x0407fe00fc03fc00

def z1122 : W := mkw 0x056cc332d5cd8b15 0x415b30ccb57362c5 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z1123 : W := mkw 0x97faea300feb6210 0x65feba8c03fad884 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1124 : W := mkw 0x2a9715cbba06dda4 0x8aa5c572ee81b769 0xbf9f07c3fe0fffe3 0xefe7c1f0ff83fff8

def z1125 : W := mkw 0x014ccb22d5adab15 0x005332c8b56b6ac5 0x7f5fff23fd8fff1f 0xdfd7ffc8ff63ffc7

def z1126 : W := mkw 0x014c8322d0048b15 0x005320c8b40122c5 0x7f5cc723fc0f8f1e 0xdfd731c8ff03e3c7

def z1127 : W := mkw 0x240048049ffdbffd 0x4900120127ff6fff 0xc40000000fffffff 0xf100000003ffffff

def z1128 : W := mkw 0x03ed97fb60000000 0x00fb65fed8000000 0x3bfffffff0000000 0x0efffffffc000000

def z1129 : W := mkw 0x5bffb7fb65010211 0x16ffedfed9404084 0x3bfffffff0000000 0x0efffffffc000000

def z1130 : W := mkw 0xb568fa2c75f9225d 0x2d5a3e8b1d7e4897 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z1131 : W := mkw 0x901ae80000ab6000 0x2406ba00002ad800 0x10bff800027ff003 0x042ffe00009ffc00

def z1132 : W := mkw 0x07f206b40f5006d8 0x41fc81ad03d401b6 0xffff07fc0ff00ffc 0xffffc1ff03fc03ff

def z1133 : W := mkw 0x5bffb7fb60008311 0x16ffedfed80020c4 0x3bfffffff0000700 0x4efffffffc0001c0

def z1134 : W := mkw 0x029310492a024000 0x00a4c4124a809000 0x3ffff8fffe0ff003 0x0ffffe3fff83fc00

def z1135 : W := mkw 0x5eb334dd2a5254e8 0xd7accd374a94953a 0x80a338dc027070e1 0x2028ce37009c1c38

def z1136 : W := mkw 0x229248049abe786c 0x08a4920126af9e1b 0xf79f00000ffff8ff 0xbde7c00003fffe3f

def z1137 : W := mkw 0x9568ea3455f9225d 0x655a3a8d157e4897 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z1138 : W := mkw 0x5bffb14b60000000 0x16ffec52d8000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z1139 : W := mkw 0x13fae8000aaa6000 0x04feba0002aa9800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1140 : W := mkw 0x07e006b40f5006d8 0x41f801ad03d401b6 0xfffc07fc0fff8ffe 0xffff01ff03ffe3ff

def z1141 : W := mkw 0x53fbb27960000000 0x14feec9e58000000 0x3bfff8fff0000000 0x0efffe3ffc000000

def z1142 : W := mkw 0x9ffaec800feb6480 0xa7febb2003fad920 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1143 : W := mkw 0x5813304920000000 0x1604cc1248000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1144 : W := mkw 0x281fd94bf0aff925 0x8a07f652fc2bfe49 0x101ff803f00ff003 0x0407fe00fc03fc00

def z1145 : W := mkw 0x2568da3c75f9225d 0x495a368f1d7e4897 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z1146 : W := mkw 0x516cb33a60000000 0x145b2cce98000000 0x107cf83ff0000000 0x041f3e0ffc000000

def z1147 : W := mkw 0x07e004840f5004c8 0x01f8012103d40132 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z1148 : W := mkw 0xb568fa3c35f9225c 0x6d5a3e8f0d7e4897 0x4060f83c71f0001c 0x10183e0f1c7c0007

def z1149 : W := mkw 0x97f226b40f5246d8 0x65fc89ad03d491b6 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z1150 : W := mkw 0x014cc322d58d8b15 0x005330c8b56362c5 0x4b5cc723fd838f1e 0xd2d731c8ff60e3c7

def z1151 : W := mkw 0x5fffb7fb6a400000 0x17ffedfeda900000 0x3bfffffff2700000 0x0efffffffc9c0000

def z1152 : W := mkw 0x056cc322d5cd8b15 0x015b30c8b57362c5 0x7f7cc723fdff8f1e 0xdfdf31c8ff7fe3c7

def z1153 : W := mkw 0x516cb33a60000000 0x145b2cce98000000 0x0860ff3ff0000000 0x02183fcffc000000

def z1154 : W := mkw 0x595fb36b60000000 0x1657ecdad8000000 0x3bfffffff0000000 0x0efffffffc000000

def z1155 : W := mkw 0x97faec900feb6480 0x65febb2403fad920 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1156 : W := mkw 0x5009b04960000000 0x14026c1258000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1157 : W := mkw 0x4be517fb60000000 0x12f945fed8000000 0x3be3fffff0000000 0x0ef8fffffc000000

def z1158 : W := mkw 0x87e006b40f5346d8 0x61f801ad03d4d1b6 0xefe007fc0ff38ffe 0xfbf801ff03fce3ff

def z1159 : W := mkw 0x000d914b60000000 0x00036452d8000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z1160 : W := mkw 0x2005594bb0acb924 0x08015652ec2b2e49 0x101ff803f00ff003 0x0407fe00fc03fc00

def z1161 : W := mkw 0x9568e80005e92000 0x255a3a00017a4800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1162 : W := mkw 0x000401028a06dda0 0x80010040a281b768 0x871c07000e0fffe3 0xe1c701c00383fff8

def z1163 : W := mkw 0x0a9705c38a06dda0 0x82a5c170e281b768 0x9b1f07c38c0fffe3 0xe6c7c1f0e303fff8

def z1164 : W := mkw 0x0001104920000000 0x0000441248000000 0x3ce3f8fff20c7001 0x0f38fe3ffc831c00

def z1165 : W := mkw 0x97fae8000feb6210 0x25feba0003fad884 0x77fff8000fffff1f 0xddfffe0003ffffc7

def z1166 : W := mkw 0x5bffb7fb60000000 0x16ffedfed8000000 0xbffffffff20008e0 0xaffffffffc800238

def z1167 : W := mkw 0x5bffb7fb60008580 0x96ffedfed8002160 0x3bfffffff0000700 0x4efffffffc0001c0

def z1168 : W := mkw 0x597fb7fb60000000 0x165fedfed8000000 0x187ffffff0000000 0x061ffffffc000000

def z1169 : W := mkw 0x068006b40f5006d8 0x41a001ad03d401b6 0xef8007fc0ff00ffc 0xfbe001ff03fc03ff

def z1170 : W := mkw 0x214ccb26d5bdbb7d 0x085332c9b56f6edf 0xc71c07000fffffff 0xf1c701c003ffffff

def z1171 : W := mkw 0x5abfb5db60000000 0x16afed76d8000000 0x38fff8fff0000000 0x0e3ffe3ffc000000

def z1172 : W := mkw 0x0000480490bc284c 0x00001201242f0a13 0xfce3f8fff3fc78fd 0xbf38fe3ffcff1e3f

def z1173 : W := mkw 0x5bfbb6f960000000 0x16feedbe58000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1174 : W := mkw 0x97fae80005eb6000 0x25feba00017ad800 0x33fff80001fff003 0x0cfffe00007ffc00

def z1175 : W := mkw 0x5bffb7fb65000210 0x16ffedfed9400084 0x7bfffffff180001c 0x1efffffffc600007

def z1176 : W := mkw 0x5abfb5db60000000 0x16afed76d8000000 0x3bbfffdff0000000 0x0eeffff7fc000000

def z1177 : W := mkw 0x0000000400100048 0x0000000100040012 0xefe007fc0ff00ffc 0xfbf801ff03fc03ff

def z1178 : W := mkw 0x080505c38a06dda0 0x82014170e281b768 0xbf1c07c38e0fffe3 0xefc701f0e383fff8

def z1179 : W := mkw 0x056006b4055006d8 0x415801ad015401b6 0xef6007fc0df00ffc 0xfbd801ff037c03ff

def z1180 : W := mkw 0x054006b40f5006d8 0x415001ad03d401b6 0xef4007fc0ff00ffc 0xfbd001ff03fc03ff

def z1181 : W := mkw 0x1169b04920000000 0x045a6c1248000000 0x38e3f8fff0000000 0x0e38fe3ffc000000

def z1182 : W := mkw 0x915ae80005ab6000 0x2456ba00016ad800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1183 : W := mkw 0x480517ffe0149ff8 0xd20145fff80527fe 0xc80007fff0000ffc 0xf20001fffc0003ff

def z1184 : W := mkw 0x00040322d0048b15 0x000100c8b40122c5 0x4b1c0723fc038f1e 0xd2c701c8ff00e3c7

def z1185 : W := mkw 0x955ae8000feb6000 0x2556ba0003fad800 0x375ff8000ffff003 0x0dd7fe0003fffc00

def z1186 : W := mkw 0x2000480490bcbb7d 0x08001201242f2edf 0xc400000003fc7ffd 0xf100000000ff1fff

def z1187 : W := mkw 0x06a006b40f5006d8 0x41a801ad03d401b6 0xcca007fc0ff00ffc 0xf32801ff03fc03ff

def z1188 : W := mkw 0x97faa8000a626000 0x25feaa0002989800 0x37fff8000e7ff003 0x0dfffe00039ffc00

def z1189 : W := mkw 0x5bffb7fb6a02d5a0 0x96ffedfeda80b568 0xbbfffffffe03f7e3 0x6effffffff80fdf8

def z1190 : W := mkw 0xd7faea304feb6000 0x35feba8c13fad800 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1191 : W := mkw 0xdfffb7fb6f434000 0x37ffedfedbd0d000 0x3ffffffffe0ff003 0x0fffffffff83fc00

def z1192 : W := mkw 0x97faeeb00feb6000 0x25febbac03fad800 0x37ffff000ffff003 0x0dffffc003fffc00

def z1193 : W := mkw 0xa400480495fd386c 0x29001201257f4e1b 0xc400000003fc78fd 0xb100000000ff1e3f

def z1194 : W := mkw 0x5bffb7fb65000210 0x16ffedfed9400084 0x3bfffffffc000700 0x4effffffff0001c0

def z1195 : W := mkw 0x17faa0000f424000 0x05fea80003d09000 0x37fff8000ffff003 0x0dfffe0003fffc00

def z1196 : W := mkw 0x014cc322d08c8904 0x005330c8b4232241 0x7f5cc723fd8f8f1e 0xdfd731c8ff63e3c7

def z1197 : W := mkw 0x0a9715cbaa06dda0 0x82a5c572ea81b768 0xbfbf3fdf8e0fffe3 0xefefcff7e383fff8

def z1198 : W := mkw 0x240048049ffefffc 0xc900120127ffbfff 0xc40000000fffffff 0xf100000003ffffff

def z1199 : W := mkw 0x480517fb60000000 0x120145fed8000000 0x0860fffff0000000 0x02183ffffc000000

def z1200 : W := mkw 0x97fae8001feb6004 0x25feba0007fad801 0x77fff8207ffff01f 0x1dfffe081ffffc07

def z1201 : W := mkw 0x5bffb7fb6a024000 0x16ffedfeda809000 0x3bfffffff2007001 0x0efffffffc801c00

def z1202 : W := mkw 0x2000480490bcbdec 0x88001201242f2f7b 0xc400000003fc7ffd 0xf100000000ff1fff

def z1203 : W := mkw 0x596db7fb60000000 0x165b6dfed8000000 0x3b7cfffff0000000 0x0edf3ffffc000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z4,z7,z8,z6]),(0,[z9,z0,z1,z2,z4,z7,z6])],[(0,[z0,z10,z1,z2,z4,z7,z6]),(0,[z11,z0,z1,z2,z4,z7,z6]),(0,[z12,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z13,z7,z6]),(0,[z0,z1,z2,z4,z14,z7,z6]),(0,[z0,z1,z2,z15,z4,z7,z6]),(0,[z0,z1,z2,z16,z4,z7,z6])],[(0,[z17,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z18,z7,z6]),(0,[z0,z19,z1,z2,z4,z7,z6]),(1,[z0,z1,z2,z4,z20,z6]),(0,[z0,z1,z2,z4,z7,z21,z6])],[(0,[z0,z1,z2,z22,z4,z7,z6]),(0,[z23,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z24]),(0,[z0,z25,z1,z2,z4,z26,z6]),(0,[z0,z1,z2,z4,z27,z7,z6])],[(0,[z28,z0,z1,z29,z4,z7,z6]),(0,[z0,z1,z30,z2,z4,z7,z6]),(0,[z31,z0,z1,z2,z32,z7,z6]),(0,[z0,z33,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z34,z7,z6]),(0,[z35,z0,z2,z36,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z37])],[(1,[z38,z0,z1,z2,z4,z7]),(0,[z0,z1,z39,z2,z4,z7,z6]),(0,[z0,z1,z40,z2,z4,z7,z6]),(1,[z0,z1,z2,z4,z6,z37]),(0,[z41,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z42,z7,z6]),(0,[z0,z43,z1,z2,z4,z7,z6]),(0,[z28,z0,z1,z2,z4,z7,z6]),(0,[z44,z1,z2,z4,z7,z6,z45]),(0,[z0,z46,z1,z4,z7,z47,z6]),(0,[z48,z0,z1,z4,z49,z7,z6]),(0,[z0,z50,z1,z2,z4,z7,z6]),(0,[z51,z52,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z53,z4,z7,z6])],[(0,[z0,z54,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z55,z7,z6]),(0,[z0,z46,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z56]),(0,[z1,z2,z4,z7,z47,z57,z6])]],
   [[(0,[z58,z0,z1,z2,z4,z7,z6]),(0,[z0,z59,z1,z2,z4,z7,z6]),(0,[z0,z60,z1,z2,z4,z61,z6]),(0,[z0,z1,z62,z2,z4,z7,z6])],[(0,[z63,z0,z64,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z65,z7,z6]),(1,[z0,z1,z66,z4,z7,z6])],[(0,[z67,z0,z1,z2,z3,z4,z6]),(1,[z31,z1,z2,z32,z7,z6]),(0,[z44,z0,z1,z2,z68,z7,z6]),(0,[z69,z0,z1,z2,z4,z70,z6]),(0,[z71,z52,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z72,z7,z6])],[(0,[z0,z73,z1,z2,z4,z74,z6])],[(1,[z0,z1,z2,z4,z75,z6]),(0,[z44,z0,z1,z2,z4,z76,z6]),(0,[z0,z1,z2,z4,z7,z77,z6]),(0,[z0,z1,z2,z78,z4,z7,z6]),(0,[z0,z1,z4,z7,z79,z6,z80]),(0,[z81,z0,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z47,z6])],[(0,[z0,z1,z2,z4,z7,z5,z80]),(0,[z0,z46,z1,z2,z4,z7,z82]),(0,[z0,z1,z83,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z84,z7,z6])],[(0,[z0,z1,z2,z85,z4,z7,z6]),(1,[z0,z1,z2,z4,z86,z7]),(0,[z0,z1,z2,z4,z86,z32,z7]),(0,[z52,z0,z1,z64,z2,z4,z6]),(0,[z0,z1,z2,z4,z87,z7,z6]),(1,[z0,z1,z4,z7,z79,z6]),(0,[z52,z52,z0,z1,z2,z4,z6])],[(0,[z88,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z89,z4,z7,z6]),(0,[z90,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z91,z4,z49,z6]),(1,[z0,z1,z2,z3,z4,z6]),(0,[z92,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z93])]],
   [[(0,[z0,z1,z2,z4,z7,z94,z93]),(0,[z95,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z96,z6])],[(0,[z97,z0,z1,z2,z4,z7,z98]),(0,[z0,z1,z99,z2,z3,z4,z6]),(0,[z52,z0,z1,z2,z4,z100,z6]),(0,[z0,z1,z2,z4,z7,z101,z6]),(1,[z0,z1,z2,z4,z7,z102]),(0,[z52,z0,z1,z2,z4,z6,z80]),(0,[z0,z1,z2,z3,z4,z103,z6]),(1,[z0,z1,z2,z4,z104,z6]),(0,[z0,z1,z2,z4,z105,z7,z6]),(0,[z0,z1,z2,z4,z106,z7,z6])],[(1,[z97,z99,z2,z4,z7,z6]),(0,[z107,z0,z1,z2,z4,z7,z6]),(0,[z108,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z109])],[(0,[z0,z1,z2,z4,z110,z7,z6]),(0,[z0,z1,z2,z4,z7,z111,z6]),(0,[z112,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z6,z113]),(0,[z0,z1,z2,z114,z4,z7,z6])],[(0,[z115,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z7,z6,z116]),(0,[z117,z0,z1,z2,z4,z70,z6]),(0,[z0,z46,z118,z2,z4,z7,z6]),(0,[z0,z1,z2,z119,z4,z7,z6])],[(0,[z0,z120,z1,z2,z4,z7,z6]),(0,[z69,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z121,z4,z6]),(0,[z0,z118,z1,z2,z3,z4,z6]),(0,[z122,z0,z1,z2,z4,z7,z6]),(0,[z0,z123,z1,z2,z4,z7,z6]),(1,[z0,z124,z2,z4,z7,z6])]],
   [[(0,[z44,z1,z2,z68,z4,z7,z6]),(0,[z0,z1,z2,z125,z4,z7,z6]),(0,[z0,z1,z126,z2,z4,z7,z6]),(0,[z127,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z128,z2,z4,z7,z6])],[(0,[z129,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z130]),(0,[z0,z1,z2,z4,z131,z7,z6]),(0,[z132,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z133,z7,z6])],[(0,[z0,z134,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z61,z7,z6]),(0,[z0,z1,z2,z4,z135,z7,z6])],[(0,[z0,z1,z2,z4,z136,z7,z6]),(0,[z0,z1,z2,z137,z4,z7,z6]),(0,[z0,z46,z138,z1,z4,z7,z6]),(0,[z139,z0,z1,z2,z7,z6,z140])],[(0,[z0,z141,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z94,z6]),(0,[z0,z1,z4,z7,z47,z6,z113])],[(0,[z0,z0,z1,z2,z4,z7,z6]),(0,[z142,z97,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z143,z7,z6]),(0,[z0,z1,z2,z3,z4,z4,z6])],[(0,[z63,z142,z0,z2,z4,z7,z6]),(0,[z0,z144,z1,z2,z4,z7,z6]),(0,[z31,z1,z2,z4,z32,z7,z6]),(1,[z0,z60,z2,z4,z61,z6]),(0,[z0,z1,z2,z4,z49,z7,z6]),(0,[z145,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z146,z7,z6])],[(0,[z0,z1,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z147,z6]),(0,[z0,z1,z2,z4,z7,z148,z6])]],
   [[(0,[z0,z1,z2,z149,z4,z7,z6]),(0,[z0,z138,z1,z2,z150,z4,z7]),(0,[z52,z0,z1,z2,z151,z4,z6]),(0,[z0,z1,z2,z3,z152,z7,z6])],[(0,[z117,z0,z1,z2,z3,z4,z6]),(0,[z0,z46,z1,z2,z4,z20,z6]),(0,[z0,z25,z1,z2,z4,z7,z94]),(0,[z0,z1,z2,z4,z7,z153,z6]),(0,[z0,z1,z2,z152,z7,z154,z6]),(0,[z0,z1,z2,z4,z7,z155,z6])],[(0,[z0,z1,z2,z4,z7,z156,z6]),(0,[z0,z1,z2,z3,z4,z6,z45]),(0,[z0,z157,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z4,z153,z6]),(0,[z0,z1,z2,z3,z4,z6,z158])],[(0,[z31,z44,z1,z2,z4,z7,z6]),(1,[z0,z1,z2,z4,z159,z6]),(0,[z0,z1,z2,z4,z160,z7,z6]),(0,[z139,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z150,z4,z7,z140])],[(0,[z0,z161,z1,z2,z4,z7,z6]),(1,[z0,z1,z2,z4,z7,z162]),(0,[z0,z163,z1,z2,z4,z13,z6]),(0,[z164,z0,z1,z2,z4,z7,z6])],[(0,[z67,z0,z1,z165,z4,z7,z6]),(0,[z0,z1,z2,z121,z4,z32,z6]),(0,[z0,z166,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z167])],[(0,[z67,z0,z1,z2,z4,z7,z6]),(0,[z0,z64,z2,z36,z4,z7,z6]),(0,[z145,z0,z1,z128,z4,z7,z6]),(0,[z0,z1,z168,z2,z150,z4,z7]),(0,[z0,z1,z169,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z170])],[(0,[z52,z0,z1,z99,z2,z4,z6]),(0,[z31,z28,z1,z2,z4,z7,z6]),(0,[z67,z0,z1,z4,z7,z171,z6]),(0,[z172,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z173,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z174]),(0,[z175,z0,z1,z2,z4,z7,z6]),(0,[z176,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z177,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z178]),(0,[z1,z2,z4,z179,z49,z7,z6]),(0,[z0,z1,z2,z3,z4,z146,z6]),(0,[z0,z1,z2,z4,z180,z7,z6])]],
   [[(0,[z0,z10,z1,z2,z3,z4,z6]),(0,[z0,z181,z1,z2,z4,z7,z6]),(0,[z0,z2,z4,z61,z7,z182,z6]),(1,[z0,z183,z1,z2,z4,z7]),(0,[z12,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z184,z7,z6])],[(0,[z0,z2,z4,z185,z32,z7,z6]),(0,[z63,z0,z46,z2,z4,z7,z6]),(1,[z0,z163,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z7,z186,z6]),(0,[z0,z1,z2,z187,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z188,z6])],[(0,[z0,z1,z2,z4,z7,z7,z6]),(1,[z63,z0,z2,z13,z7,z6]),(0,[z0,z1,z2,z4,z189,z7,z6]),(0,[z0,z1,z2,z4,z190,z7,z6])],[(0,[z97,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z191,z2,z4,z7,z6]),(0,[z0,z1,z192,z2,z4,z7,z6]),(0,[z0,z1,z193,z2,z4,z7,z6]),(0,[z0,z1,z194,z2,z195,z7,z6]),(0,[z92,z0,z1,z2,z4,z7,z6])],[(0,[z196,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z197,z6]),(0,[z0,z1,z2,z4,z7,z198,z6]),(1,[z44,z1,z2,z68,z7,z6]),(0,[z0,z1,z2,z4,z7,z199,z6]),(0,[z0,z1,z2,z200,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z6,z93]),(0,[z0,z1,z2,z3,z4,z201,z6]),(0,[z0,z1,z2,z4,z202,z7,z6]),(1,[z0,z1,z2,z151,z4,z93]),(0,[z0,z203,z1,z2,z4,z7,z6])],[(0,[z28,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z7,z6,z204])],[(0,[z205,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z206,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z207,z7,z6]),(0,[z0,z46,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z4,z7,z6,z208]),(0,[z0,z1,z2,z4,z7,z209,z6])]],
   [[(0,[z0,z1,z2,z4,z7,z210,z6]),(0,[z0,z1,z2,z4,z7,z98,z6]),(0,[z211,z0,z1,z2,z4,z7,z6]),(0,[z0,z2,z4,z212,z49,z7,z6]),(0,[z52,z0,z1,z2,z4,z6,z113])],[(1,[z0,z1,z2,z4,z210,z6]),(1,[z0,z1,z2,z4,z7,z82]),(0,[z0,z138,z213,z2,z4,z7,z6]),(1,[z139,z0,z1,z2,z7,z140]),(0,[z0,z2,z151,z214,z4,z7,z6])],[(0,[z0,z118,z1,z4,z7,z47,z6]),(0,[z215,z1,z2,z4,z7,z47,z6]),(0,[z52,z0,z1,z216,z4,z7,z6])],[(0,[z0,z1,z217,z2,z4,z7,z6]),(0,[z67,z0,z1,z2,z4,z7,z218]),(0,[z0,z1,z2,z4,z219,z7,z6]),(0,[z0,z118,z1,z2,z4,z7,z6]),(0,[z220,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z78,z3,z4,z6])],[(0,[z0,z221,z1,z2,z4,z7,z6]),(0,[z222,z44,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z5,z6]),(0,[z0,z223,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z171,z6])],[(0,[z0,z1,z2,z4,z7,z224,z6]),(0,[z225,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z61,z70,z6]),(0,[z0,z2,z36,z4,z7,z6,z80]),(0,[z0,z1,z2,z4,z7,z102,z6]),(0,[z0,z1,z2,z4,z7,z226,z6])],[(0,[z0,z227,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z228,z6]),(0,[z0,z1,z2,z4,z7,z6,z229]),(0,[z222,z230,z1,z2,z4,z7,z6]),(0,[z0,z25,z2,z4,z7,z6,z80]),(0,[z48,z0,z1,z2,z49,z7,z6]),(0,[z0,z1,z2,z231,z4,z7,z6])],[(0,[z0,z1,z2,z4,z4,z7,z6]),(0,[z0,z1,z2,z4,z232,z7,z6]),(0,[z0,z1,z2,z3,z4,z100,z6]),(0,[z0,z1,z2,z4,z7,z233,z6]),(0,[z0,z1,z2,z4,z234,z49,z7])]],
   [[(1,[z0,z1,z2,z4,z7,z218]),(0,[z235,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z150,z4,z7,z80]),(0,[z0,z1,z236,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z6,z237]),(0,[z0,z1,z2,z7,z188,z6,z140])],[(0,[z97,z0,z99,z2,z4,z7,z6]),(0,[z0,z1,z238,z2,z4,z7,z6]),(0,[z239,z0,z1,z2,z4,z7,z6]),(1,[z0,z240,z1,z2,z4,z6]),(0,[z0,z241,z1,z2,z4,z7,z6]),(0,[z242,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z201,z80]),(1,[z0,z243,z2,z4,z7,z6])],[(0,[z0,z1,z244,z2,z4,z7,z6]),(0,[z52,z0,z1,z29,z2,z4,z6]),(0,[z0,z1,z2,z4,z245,z7,z6]),(0,[z0,z1,z2,z4,z246,z7,z6]),(0,[z0,z60,z2,z4,z61,z7,z6]),(0,[z247,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z195,z4,z7,z6]),(0,[z0,z1,z248,z2,z4,z7,z6]),(0,[z249,z0,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z4,z6])],[(0,[z97,z1,z99,z2,z4,z7,z6]),(1,[z222,z1,z2,z4,z7,z5]),(0,[z250,z0,z1,z2,z4,z7,z6]),(0,[z0,z138,z1,z2,z4,z7,z47]),(0,[z0,z1,z2,z251,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z252]),(0,[z0,z253,z1,z2,z4,z7,z6])],[(0,[z0,z254,z1,z2,z4,z7,z6]),(0,[z0,z1,z255,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z256,z6]),(0,[z0,z1,z2,z4,z7,z6,z257]),(0,[z0,z1,z2,z4,z7,z258,z6])],[(0,[z230,z0,z1,z2,z4,z7,z45]),(0,[z259,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z36,z4,z6]),(0,[z145,z0,z1,z194,z4,z7,z6]),(1,[z0,z1,z2,z4,z258,z6]),(0,[z0,z1,z2,z4,z260,z7,z6])],[(0,[z261,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z262]),(0,[z0,z263,z1,z2,z4,z7,z6]),(0,[z0,z1,z264,z2,z4,z7,z6]),(0,[z0,z1,z2,z265,z4,z7,z6])],[(0,[z0,z1,z266,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z267,z7,z6]),(0,[z0,z1,z2,z4,z268,z7,z6]),(0,[z52,z0,z1,z2,z4,z6,z45]),(0,[z269,z0,z1,z2,z4,z7,z6]),(0,[z0,z60,z1,z2,z4,z7,z6]),(0,[z0,z157,z1,z2,z4,z7,z130]),(0,[z0,z1,z2,z4,z7,z47,z80]),(0,[z0,z1,z128,z2,z3,z4,z6]),(0,[z139,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z270,z4,z7,z6])]],
   [[(0,[z0,z271,z1,z2,z4,z7,z6]),(0,[z272,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z273,z2,z3,z4,z6])],[(0,[z97,z0,z1,z2,z4,z42,z6]),(0,[z274,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z13,z6]),(0,[z0,z275,z1,z2,z4,z7,z6])],[(0,[z0,z46,z2,z36,z4,z7,z6]),(0,[z0,z1,z276,z2,z4,z7,z6]),(1,[z0,z1,z2,z4,z7,z186]),(0,[z0,z1,z2,z277,z4,z7,z6]),(0,[z52,z0,z1,z2,z150,z4,z6]),(0,[z0,z1,z2,z151,z4,z6,z93])],[(0,[z278,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z279,z2,z4,z7,z6]),(0,[z0,z46,z1,z2,z4,z7,z162]),(0,[z0,z1,z2,z4,z7,z26,z6]),(0,[z35,z0,z1,z2,z4,z7,z94]),(0,[z0,z1,z2,z4,z184,z103,z6])],[(0,[z280,z0,z1,z2,z4,z7,z6]),(1,[z0,z1,z2,z4,z281,z6]),(0,[z0,z1,z2,z4,z103,z182,z6]),(1,[z0,z1,z2,z4,z26,z6])],[(0,[z282,z0,z1,z2,z4,z7,z6]),(0,[z1,z2,z68,z4,z32,z7,z6])],[(0,[z0,z283,z1,z2,z4,z7,z6]),(0,[z0,z1,z284,z2,z4,z7,z6]),(0,[z0,z1,z2,z285,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z188,z6]),(0,[z0,z1,z286,z2,z4,z7,z6])],[(0,[z52,z0,z10,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z7,z287,z6]),(0,[z0,z1,z2,z288,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z113]),(0,[z139,z0,z1,z2,z150,z7,z6])]],
   [[(0,[z289,z0,z1,z2,z4,z7,z6]),(0,[z28,z0,z1,z165,z4,z7,z6]),(0,[z222,z0,z1,z2,z4,z7,z5]),(1,[z0,z1,z2,z4,z234,z7]),(0,[z0,z1,z2,z4,z290,z7,z6]),(0,[z0,z1,z2,z4,z291,z7,z6])],[(0,[z0,z1,z2,z292,z4,z7,z6]),(0,[z0,z1,z195,z4,z49,z7,z6]),(0,[z52,z0,z1,z2,z4,z201,z6]),(0,[z0,z1,z2,z4,z293,z7,z6]),(0,[z0,z1,z2,z150,z4,z7,z188])],[(0,[z0,z294,z1,z2,z4,z7,z6]),(0,[z28,z0,z1,z4,z7,z171,z6]),(0,[z0,z1,z2,z295,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z79,z6]),(0,[z35,z52,z0,z1,z2,z4,z6]),(0,[z52,z0,z1,z2,z3,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z296])],[(0,[z0,z1,z2,z4,z70,z182,z6]),(0,[z0,z1,z2,z4,z7,z297,z6]),(0,[z298,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z299,z2,z4,z7,z6]),(0,[z222,z1,z29,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z300]),(0,[z301,z0,z1,z2,z4,z7,z6]),(0,[z0,z302,z1,z2,z4,z7,z6])],[(0,[z303,z0,z1,z2,z4,z7,z6]),(0,[z69,z0,z1,z2,z4,z103,z6]),(0,[z0,z1,z2,z304,z4,z7,z6]),(0,[z0,z183,z1,z2,z4,z7,z6]),(0,[z52,z0,z305,z1,z2,z4,z6]),(0,[z88,z52,z0,z1,z2,z4,z6])],[(0,[z0,z306,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z307]),(0,[z308,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z4,z103,z7,z171,z6]),(0,[z0,z1,z2,z4,z7,z309,z6]),(0,[z0,z1,z124,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z310,z7,z6]),(0,[z1,z2,z4,z7,z5,z6,z45]),(0,[z0,z311,z1,z2,z4,z7,z6]),(0,[z48,z0,z1,z2,z4,z7,z6]),(0,[z0,z312,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z313,z7,z6])]],
   [[(0,[z314,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z171,z6,z93])],[(0,[z230,z0,z1,z2,z4,z7,z5]),(0,[z52,z0,z1,z2,z4,z171,z6]),(0,[z112,z52,z0,z1,z2,z4,z6])],[(0,[z97,z0,z1,z2,z3,z4,z6]),(0,[z48,z0,z1,z194,z4,z7,z6])],[(0,[z48,z67,z0,z1,z4,z7,z6]),(0,[z315,z0,z1,z2,z4,z7,z6]),(0,[z316,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z147,z6])],[(0,[z0,z317,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z318,z3,z4,z6])],[(0,[z0,z73,z1,z2,z3,z4,z6]),(0,[z52,z0,z157,z1,z2,z4,z6]),(0,[z145,z0,z1,z2,z4,z103,z6]),(0,[z122,z52,z0,z1,z2,z4,z6])],[(0,[z0,z1,z319,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z45]),(0,[z0,z1,z2,z4,z7,z320,z6]),(0,[z0,z1,z2,z321,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z61,z6]),(0,[z0,z1,z2,z4,z7,z322,z6]),(0,[z0,z1,z2,z4,z7,z6,z158]),(0,[z0,z1,z2,z4,z7,z323,z6]),(0,[z0,z1,z2,z4,z7,z6,z140])],[(0,[z0,z1,z2,z4,z324,z7,z6]),(0,[z0,z325,z2,z151,z4,z7,z6]),(0,[z0,z1,z2,z326,z4,z7,z6])]],
   [[(0,[z0,z327,z1,z2,z4,z7,z6]),(1,[z0,z2,z4,z185,z7,z6]),(0,[z0,z1,z2,z4,z7,z328,z6]),(0,[z0,z1,z2,z4,z7,z6,z329]),(0,[z330,z0,z1,z2,z4,z7,z6]),(0,[z117,z0,z1,z2,z4,z103,z6]),(0,[z0,z1,z2,z331,z4,z7,z6]),(0,[z0,z1,z2,z4,z61,z171,z6]),(0,[z0,z332,z1,z2,z4,z7,z6]),(0,[z333,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z64,z2,z3,z4,z6])],[(0,[z334,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z36,z4,z7,z6]),(0,[z52,z0,z1,z2,z36,z4,z6]),(0,[z0,z1,z2,z4,z212,z7,z6]),(0,[z0,z1,z335,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z188,z6,z37])],[(0,[z0,z1,z2,z4,z61,z100,z6]),(0,[z0,z1,z2,z336,z4,z7,z6]),(0,[z337,z0,z1,z2,z4,z7,z6]),(0,[z0,z338,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z339,z6]),(0,[z0,z1,z340,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z7,z341,z6]),(0,[z0,z1,z2,z4,z103,z61,z6]),(0,[z0,z342,z1,z2,z4,z7,z6]),(0,[z0,z1,z128,z4,z7,z171,z6]),(0,[z0,z1,z2,z343,z4,z7,z6]),(0,[z344,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z273,z2,z4,z7,z6]),(0,[z0,z1,z2,z345,z4,z7,z6])],[(0,[z0,z1,z2,z4,z346,z7,z6]),(1,[z0,z1,z2,z4,z341,z6]),(0,[z0,z1,z2,z4,z7,z347,z6]),(1,[z0,z1,z2,z4,z14,z6]),(0,[z52,z0,z1,z66,z2,z4,z6])],[(0,[z348,z0,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z13,z6]),(0,[z0,z349,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z7,z350,z6]),(0,[z31,z0,z1,z2,z4,z7,z6]),(0,[z351,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z105,z6]),(0,[z0,z352,z1,z2,z4,z7,z6])]],
   [[(0,[z0,z1,z2,z353,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z201,z6]),(0,[z0,z1,z2,z4,z7,z6,z354])],[(0,[z0,z1,z2,z4,z7,z355,z6]),(0,[z356,z0,z1,z2,z4,z7,z6]),(1,[z35,z0,z2,z4,z7,z94]),(1,[z357,z1,z2,z4,z7,z6]),(0,[z0,z358,z1,z2,z4,z7,z6]),(0,[z0,z1,z359,z2,z4,z7,z6]),(0,[z0,z1,z2,z360,z4,z7,z6])],[(0,[z361,z0,z1,z2,z4,z7,z6]),(0,[z362,z0,z2,z4,z7,z188,z6])],[(0,[z0,z1,z2,z4,z7,z363,z6]),(0,[z0,z46,z1,z2,z4,z281,z6]),(0,[z52,z0,z73,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z7,z364,z6]),(0,[z365,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z3,z4,z32,z6]),(0,[z366,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z182,z6])],[(0,[z0,z1,z2,z4,z7,z367,z6]),(0,[z0,z1,z2,z4,z7,z368,z6]),(1,[z0,z1,z4,z369,z7,z6])],[(0,[z97,z0,z2,z36,z4,z7,z6]),(0,[z0,z60,z1,z2,z3,z4,z6]),(1,[z0,z2,z4,z212,z7,z6]),(0,[z145,z0,z1,z4,z103,z7,z6]),(0,[z0,z1,z2,z4,z7,z47,z6]),(0,[z52,z0,z370,z1,z2,z4,z6]),(0,[z0,z1,z371,z2,z4,z7,z6])],[(0,[z10,z1,z99,z2,z4,z7,z6]),(0,[z0,z1,z2,z372,z4,z7,z6]),(0,[z0,z1,z2,z2,z4,z7,z6]),(0,[z0,z373,z1,z2,z4,z7,z6])]],
   [[(0,[z0,z1,z2,z4,z7,z374,z6]),(0,[z0,z1,z2,z4,z375,z7,z6]),(0,[z0,z1,z2,z4,z7,z171,z6]),(0,[z0,z1,z2,z3,z150,z4,z6])],[(0,[z52,z97,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z7,z76,z6]),(0,[z376,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z377,z2,z4,z7,z6]),(0,[z0,z73,z2,z36,z4,z7,z6]),(1,[z52,z0,z1,z216,z4,z6]),(1,[z52,z0,z1,z2,z4,z6]),(0,[z378,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z379,z6])],[(1,[z0,z1,z2,z4,z76,z6]),(0,[z0,z1,z2,z4,z7,z380,z6]),(0,[z0,z1,z2,z4,z381,z7,z6])],[(1,[z0,z1,z2,z4,z7,z116]),(0,[z0,z1,z2,z4,z382,z7,z6]),(0,[z0,z1,z2,z4,z7,z100,z6]),(0,[z235,z0,z1,z4,z70,z7,z6]),(0,[z0,z1,z2,z383,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z80]),(0,[z0,z1,z2,z384,z4,z7,z6]),(0,[z0,z385,z1,z2,z4,z7,z6])],[(0,[z0,z386,z1,z2,z4,z7,z6])],[(0,[z387,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z388,z2,z4,z7,z6]),(1,[z352,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z75,z7,z6]),(0,[z0,z1,z2,z389,z4,z7,z6]),(0,[z390,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z391,z7,z6]),(1,[z0,z1,z2,z4,z7,z130]),(0,[z0,z1,z2,z4,z7,z392,z6]),(0,[z52,z0,z1,z168,z2,z4,z6]),(0,[z52,z0,z1,z2,z7,z154,z6]),(0,[z0,z1,z2,z3,z4,z293,z6])]],
   [[(0,[z0,z1,z2,z318,z4,z7,z6]),(0,[z69,z0,z1,z2,z4,z171,z6]),(0,[z0,z1,z2,z4,z100,z182,z6]),(0,[z222,z0,z1,z2,z4,z7,z6]),(0,[z0,z393,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z394,z4,z7,z6]),(0,[z0,z395,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z396,z7,z6]),(0,[z0,z73,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z397,z6]),(0,[z0,z1,z2,z4,z7,z398,z6])],[(0,[z44,z0,z1,z2,z32,z7,z6]),(0,[z222,z1,z2,z4,z32,z7,z6]),(0,[z399,z0,z1,z2,z4,z7,z6]),(1,[z230,z1,z2,z4,z7,z45]),(0,[z0,z1,z2,z4,z7,z6,z400]),(0,[z298,z0,z1,z2,z3,z4,z6])],[(0,[z69,z0,z1,z2,z4,z100,z6]),(0,[z0,z1,z2,z4,z7,z401,z6]),(0,[z0,z370,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z402])],[(0,[z97,z0,z1,z2,z4,z210,z6]),(0,[z0,z1,z2,z121,z4,z7,z6]),(0,[z0,z1,z2,z403,z4,z7,z6]),(0,[z0,z1,z2,z4,z404,z7,z6])],[(0,[z0,z1,z405,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z406,z7,z6]),(0,[z0,z1,z64,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z407,z4,z6]),(1,[z0,z1,z2,z4,z131,z6])],[(0,[z0,z408,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z61,z6,z93]),(0,[z139,z0,z1,z2,z4,z7,z94]),(0,[z48,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z409,z7,z6]),(0,[z0,z1,z128,z2,z4,z103,z6]),(0,[z139,z0,z1,z168,z2,z4,z7])],[(0,[z222,z0,z1,z2,z4,z7,z45])]],
   [[(0,[z0,z1,z194,z195,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z410,z6]),(0,[z145,z0,z1,z2,z4,z171,z6]),(0,[z145,z52,z0,z1,z2,z4,z6])],[(0,[z230,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z411,z6]),(0,[z35,z0,z60,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z412])],[(0,[z0,z1,z2,z4,z413,z7,z6]),(0,[z0,z1,z2,z4,z414,z7,z6]),(0,[z0,z1,z2,z4,z7,z415,z6])],[(0,[z0,z1,z2,z4,z416,z7,z6]),(0,[z117,z0,z1,z2,z4,z171,z6]),(0,[z117,z52,z0,z1,z2,z4,z6]),(0,[z417,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z3,z4,z61,z6]),(0,[z0,z1,z2,z418,z4,z7,z6])],[(0,[z63,z0,z1,z2,z13,z7,z6]),(0,[z139,z52,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z419,z7,z6])],[(0,[z117,z0,z1,z2,z4,z100,z6])],[(0,[z28,z67,z1,z2,z4,z7,z6]),(0,[z0,z118,z2,z4,z7,z6,z80]),(0,[z0,z1,z2,z4,z7,z420,z6]),(0,[z52,z0,z1,z2,z216,z4,z6])]],
   [[(0,[z69,z1,z2,z4,z7,z100,z6]),(0,[z0,z1,z421,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z422,z6])],[(0,[z28,z222,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z32,z6]),(0,[z52,z0,z1,z2,z4,z182,z6]),(0,[z0,z423,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z184,z6]),(0,[z139,z352,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z424,z4,z7,z6]),(0,[z28,z1,z2,z4,z7,z6,z45]),(0,[z0,z1,z2,z4,z86,z7,z6]),(0,[z0,z46,z1,z407,z4,z7,z6]),(0,[z425,z0,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z194,z2,z4,z6])],[(0,[z52,z67,z0,z1,z2,z4,z6]),(0,[z38,z0,z1,z2,z4,z7,z6]),(1,[z0,z1,z168,z4,z7,z47])],[(0,[z142,z0,z10,z2,z4,z7,z6]),(0,[z426,z0,z1,z2,z4,z7,z6]),(0,[z52,z69,z0,z1,z2,z4,z6]),(0,[z0,z1,z168,z2,z4,z7,z47])],[(0,[z427,z0,z1,z2,z4,z7,z6]),(0,[z52,z222,z0,z1,z2,z4,z6]),(1,[z0,z118,z64,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z428,z6]),(0,[z35,z0,z2,z4,z7,z182,z6]),(0,[z0,z1,z4,z49,z7,z171,z6]),(0,[z0,z1,z2,z4,z7,z6,z429]),(0,[z0,z1,z2,z4,z430,z7,z6]),(0,[z52,z0,z1,z2,z4,z431,z6])],[(0,[z31,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z7,z281,z6]),(0,[z0,z1,z2,z4,z7,z6,z432]),(0,[z0,z1,z2,z4,z7,z6,z93])],[(0,[z0,z1,z2,z4,z433,z7,z6])]],
   [[(0,[z0,z1,z2,z4,z7,z6,z434]),(0,[z0,z2,z4,z7,z94,z6,z80]),(0,[z0,z1,z2,z4,z234,z7,z6]),(0,[z0,z138,z1,z2,z4,z7,z113]),(0,[z0,z1,z2,z151,z4,z7,z201])],[(0,[z142,z0,z99,z2,z4,z7,z6]),(0,[z435,z0,z1,z2,z4,z7,z6]),(0,[z0,z118,z64,z2,z4,z7,z6]),(0,[z0,z1,z436,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z437,z6]),(0,[z0,z1,z194,z2,z3,z4,z6]),(1,[z0,z213,z2,z4,z7,z6])],[(0,[z438,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z439,z6]),(0,[z0,z1,z2,z440,z4,z7,z6])],[(0,[z441,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z442,z2,z4,z7,z6]),(0,[z0,z1,z2,z443,z4,z7,z6]),(0,[z0,z60,z2,z4,z7,z6,z80]),(1,[z0,z1,z2,z4,z444,z6])],[(0,[z0,z445,z1,z2,z4,z7,z6]),(0,[z35,z0,z2,z407,z4,z7,z6]),(0,[z446,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z194,z2,z49,z7,z6]),(0,[z52,z0,z1,z447,z2,z4,z6])],[(0,[z145,z28,z0,z1,z4,z7,z6]),(0,[z0,z1,z2,z165,z3,z4,z6]),(0,[z448,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z159,z7,z6]),(0,[z0,z25,z1,z2,z4,z444,z6]),(1,[z0,z1,z216,z4,z7,z6])],[(0,[z0,z1,z168,z2,z4,z7,z113])],[(0,[z0,z1,z2,z4,z185,z7,z6]),(0,[z52,z0,z118,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z14,z13,z6]),(0,[z0,z1,z2,z4,z7,z449,z6]),(1,[z0,z450,z1,z4,z7,z6]),(0,[z451,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z452,z6]),(0,[z0,z1,z2,z4,z201,z6,z93])]],
   [[(0,[z453,z0,z1,z2,z4,z7,z6]),(1,[z142,z10,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z454]),(0,[z0,z1,z2,z455,z4,z7,z6]),(0,[z0,z325,z1,z2,z4,z7,z6])],[(0,[z0,z456,z1,z2,z4,z7,z6]),(0,[z457,z0,z1,z2,z4,z7,z6]),(0,[z0,z73,z1,z2,z36,z7,z6]),(0,[z0,z1,z2,z458,z4,z7,z6]),(0,[z459,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z7,z460,z6]),(0,[z28,z1,z2,z165,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z6]),(0,[z0,z1,z2,z461,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z237])],[(0,[z0,z1,z2,z4,z7,z462,z6]),(0,[z0,z1,z2,z463,z4,z7,z6]),(0,[z0,z1,z2,z4,z464,z7,z6]),(0,[z0,z1,z2,z4,z103,z7,z6]),(0,[z52,z0,z138,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z7,z6,z465]),(0,[z0,z1,z2,z466,z4,z7,z6])],[(0,[z0,z1,z2,z4,z467,z7,z6]),(0,[z0,z1,z468,z2,z4,z7,z6]),(0,[z28,z1,z2,z68,z4,z7,z6]),(0,[z0,z1,z2,z4,z469,z7,z6]),(0,[z0,z450,z1,z2,z4,z7,z6]),(0,[z357,z0,z1,z2,z4,z7,z6])],[(0,[z63,z0,z73,z2,z4,z7,z6]),(0,[z63,z0,z2,z4,z13,z7,z6]),(0,[z357,z1,z2,z4,z49,z7,z6]),(0,[z0,z470,z1,z2,z4,z7,z6])],[(0,[z0,z46,z1,z64,z4,z7,z6]),(0,[z0,z163,z1,z2,z4,z7,z6]),(0,[z0,z471,z1,z2,z4,z7,z6])],[(0,[z0,z1,z29,z2,z4,z75,z6]),(0,[z0,z1,z2,z4,z472,z7,z6]),(0,[z0,z1,z473,z2,z4,z7,z6]),(0,[z0,z138,z1,z2,z4,z7,z45]),(0,[z222,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z7,z6,z474]),(1,[z52,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z4,z7,z475,z6]),(0,[z0,z1,z2,z151,z4,z7,z93])]],
   [[(0,[z476,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z182,z6]),(0,[z0,z1,z2,z4,z444,z7,z6]),(0,[z0,z450,z1,z4,z7,z6,z80]),(0,[z0,z1,z477,z2,z4,z7,z6]),(1,[z0,z1,z128,z4,z171,z6]),(0,[z0,z1,z447,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z478,z7,z6]),(0,[z479,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z128,z2,z4,z171,z6]),(0,[z0,z480,z1,z2,z4,z7,z6])],[(0,[z0,z1,z29,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z70,z7,z6]),(0,[z0,z1,z2,z4,z7,z481,z6]),(0,[z0,z1,z2,z4,z20,z7,z6]),(0,[z139,z0,z138,z1,z2,z4,z7]),(0,[z0,z1,z2,z4,z7,z482,z6])],[(0,[z63,z97,z0,z2,z4,z7,z6]),(1,[z205,z0,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z82,z6]),(0,[z483,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z484,z4,z7,z6]),(1,[z0,z1,z2,z4,z184,z201])],[(0,[z485,z0,z1,z2,z4,z7,z6]),(1,[z0,z1,z2,z4,z7,z24]),(0,[z52,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z194,z2,z4,z153,z6]),(0,[z0,z1,z2,z4,z6,z252,z140])],[(0,[z31,z52,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z68,z4,z6]),(0,[z0,z1,z2,z4,z486,z7,z6]),(0,[z0,z1,z168,z2,z4,z7,z45])],[(0,[z0,z240,z1,z2,z4,z32,z6]),(0,[z0,z1,z2,z4,z7,z57,z6]),(0,[z52,z0,z1,z2,z4,z184,z6]),(1,[z0,z1,z2,z440,z4,z6])],[(0,[z0,z1,z2,z487,z4,z7,z6])]],
   [[(0,[z0,z1,z2,z488,z4,z7,z6]),(0,[z0,z1,z2,z489,z4,z7,z6]),(0,[z230,z0,z1,z2,z3,z4,z6]),(0,[z0,z138,z118,z1,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z188,z6])],[(0,[z0,z1,z2,z4,z369,z7,z6]),(1,[z0,z1,z2,z4,z490,z6]),(0,[z491,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z184,z201,z6])],[(0,[z48,z28,z0,z1,z4,z7,z6]),(0,[z35,z0,z1,z2,z4,z7,z80]),(0,[z0,z1,z2,z3,z4,z154,z6]),(0,[z492,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z150,z4,z7,z6])],[(0,[z0,z1,z2,z4,z493,z7,z6]),(0,[z0,z1,z2,z494,z4,z7,z6]),(0,[z0,z1,z2,z3,z195,z4,z6]),(0,[z0,z1,z2,z4,z7,z6,z495]),(0,[z496,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z497,z7,z6]),(0,[z0,z1,z2,z4,z7,z218,z6]),(0,[z0,z1,z2,z4,z498,z7,z6]),(0,[z0,z1,z2,z4,z152,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z499])],[(0,[z0,z500,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z171,z182,z6]),(0,[z0,z1,z2,z3,z4,z94,z6]),(0,[z0,z1,z194,z2,z4,z7,z6])],[(0,[z1,z29,z2,z4,z7,z6,z45]),(0,[z0,z1,z2,z501,z4,z7,z6]),(0,[z0,z1,z2,z502,z4,z7,z6]),(0,[z0,z1,z194,z4,z7,z171,z6]),(0,[z0,z1,z2,z503,z4,z7,z6]),(0,[z215,z0,z1,z2,z4,z7,z6])],[]],
   [[(0,[z0,z1,z2,z4,z7,z504,z6]),(0,[z505,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z506,z6])],[(0,[z0,z1,z2,z507,z4,z7,z6]),(0,[z0,z1,z2,z165,z4,z7,z6]),(0,[z0,z1,z2,z508,z4,z7,z6]),(0,[z0,z1,z2,z4,z184,z171,z6])],[(0,[z0,z1,z2,z4,z7,z6,z509]),(0,[z0,z510,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z511,z7,z6]),(0,[z0,z512,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z513,z7,z6]),(0,[z514,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z515,z6])],[(0,[z0,z1,z2,z68,z4,z7,z6]),(0,[z0,z1,z4,z369,z32,z7,z6]),(0,[z0,z138,z1,z2,z4,z7,z5]),(0,[z0,z157,z60,z2,z4,z7,z6]),(0,[z516,z0,z1,z2,z4,z7,z6]),(0,[z0,z517,z1,z2,z4,z7,z6]),(0,[z387,z52,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z7,z6,z518]),(0,[z0,z1,z2,z4,z519,z7,z6]),(0,[z520,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z521,z4,z7,z6]),(0,[z0,z157,z1,z2,z4,z182,z6]),(0,[z0,z1,z2,z4,z522,z7,z6]),(1,[z1,z2,z4,z7,z57,z6]),(1,[z0,z1,z2,z4,z291,z6])],[(0,[z0,z2,z407,z4,z7,z6,z80]),(0,[z0,z1,z2,z4,z7,z523,z6])],[(0,[z97,z0,z1,z2,z4,z7,z116]),(0,[z524,z0,z1,z2,z4,z7,z6]),(0,[z0,z118,z1,z407,z4,z7,z6]),(0,[z0,z64,z2,z407,z4,z7,z6]),(0,[z0,z1,z2,z4,z184,z61,z6]),(0,[z145,z0,z1,z4,z49,z7,z6]),(0,[z52,z0,z1,z128,z2,z4,z6]),(0,[z52,z0,z1,z66,z4,z7,z6])],[(0,[z525,z0,z1,z2,z4,z7,z6]),(0,[z526,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z527]),(0,[z0,z1,z2,z4,z528,z7,z6])]],
   [[(0,[z529,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z490,z7,z6]),(0,[z0,z1,z2,z530,z4,z7,z6]),(1,[z0,z157,z2,z4,z182,z6]),(0,[z0,z1,z2,z4,z7,z6,z531]),(0,[z399,z52,z0,z1,z2,z4,z6]),(0,[z0,z1,z66,z2,z4,z7,z6])],[(0,[z0,z1,z532,z2,z4,z7,z6]),(0,[z44,z0,z1,z2,z3,z4,z6]),(0,[z533,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z168,z2,z4,z7,z5]),(0,[z0,z1,z2,z4,z534,z7,z6])],[(0,[z0,z1,z2,z4,z535,z7,z6]),(0,[z0,z1,z2,z536,z4,z7,z6]),(0,[z63,z35,z0,z2,z4,z7,z6]),(0,[z0,z537,z1,z2,z4,z7,z6])],[(0,[z63,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z538,z6]),(0,[z0,z138,z1,z4,z7,z6,z113]),(0,[z0,z1,z2,z3,z4,z7,z6]),(1,[z0,z325,z2,z4,z7,z6])],[(1,[z0,z1,z194,z195,z7,z6]),(0,[z52,z0,z1,z2,z3,z4,z6]),(0,[z220,z52,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z151,z4,z184,z6])],[(0,[z0,z1,z539,z2,z4,z7,z6])],[(0,[z0,z1,z29,z2,z4,z7,z6]),(0,[z1,z29,z2,z165,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z540,z6]),(1,[z541,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z440,z4,z6,z140]),(1,[z0,z2,z214,z4,z7,z6])],[(0,[z117,z69,z1,z2,z4,z7,z6]),(0,[z0,z157,z2,z4,z7,z182,z6]),(1,[z48,z0,z1,z49,z7,z6]),(0,[z0,z138,z1,z2,z3,z4,z6]),(1,[z362,z0,z2,z4,z7,z6]),(0,[z0,z1,z542,z2,z4,z7,z6])]],
   [[(0,[z1,z29,z2,z68,z4,z7,z6])],[(0,[z0,z1,z2,z543,z4,z7,z6]),(0,[z0,z544,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z80,z113]),(0,[z0,z138,z1,z2,z4,z104,z6])],[(0,[z52,z0,z1,z2,z68,z4,z6]),(0,[z117,z1,z2,z4,z70,z7,z6]),(0,[z0,z1,z2,z4,z545,z7,z6])],[(0,[z0,z1,z4,z70,z268,z7,z6]),(0,[z546,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z547]),(0,[z548,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z549,z4,z7,z6])],[(0,[z0,z2,z4,z7,z182,z6,z80])],[(0,[z0,z1,z550,z2,z4,z7,z6]),(0,[z222,z0,z1,z2,z150,z4,z7]),(0,[z0,z1,z2,z4,z7,z551,z6]),(0,[z0,z1,z2,z4,z7,z552,z6]),(0,[z0,z1,z2,z4,z553,z7,z6]),(0,[z0,z1,z168,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z554,z7,z6])],[(0,[z142,z0,z1,z2,z4,z7,z6]),(0,[z555,z0,z1,z2,z4,z7,z6]),(0,[z1,z2,z4,z70,z7,z100,z6]),(0,[z0,z556,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z291,z188,z6])],[(0,[z67,z1,z29,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z557]),(0,[z558,z0,z1,z2,z4,z7,z6]),(0,[z0,z559,z1,z2,z4,z7,z6]),(0,[z0,z138,z124,z2,z4,z7,z6]),(0,[z560,z0,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z154,z6])]],
   [[(1,[z0,z1,z4,z268,z7,z6]),(0,[z0,z1,z2,z508,z4,z49,z6]),(0,[z0,z1,z2,z4,z7,z6,z561]),(0,[z52,z0,z1,z2,z195,z4,z6]),(0,[z0,z1,z2,z4,z562,z7,z6]),(0,[z0,z480,z1,z2,z3,z4,z6]),(0,[z139,z0,z1,z2,z4,z7,z140])],[(0,[z0,z1,z2,z4,z7,z563,z6])],[(0,[z564,z0,z1,z2,z4,z7,z6]),(0,[z0,z118,z1,z64,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z94,z6]),(0,[z0,z1,z2,z4,z565,z7,z6])],[(0,[z0,z566,z1,z2,z4,z7,z6]),(0,[z0,z25,z1,z2,z4,z7,z80]),(0,[z0,z1,z2,z4,z7,z567,z6]),(0,[z0,z138,z1,z168,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z568])],[(0,[z0,z1,z2,z4,z7,z74,z6]),(0,[z0,z157,z1,z2,z4,z61,z6]),(0,[z0,z1,z2,z4,z569,z7,z6])],[(0,[z570,z0,z1,z2,z4,z7,z6]),(0,[z44,z0,z1,z2,z4,z159,z6]),(0,[z0,z571,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z572,z4,z7,z6]),(1,[z0,z1,z2,z4,z74,z6])],[(0,[z0,z1,z2,z4,z7,z573,z6]),(0,[z230,z0,z1,z2,z150,z4,z7]),(0,[z0,z1,z2,z407,z3,z4,z6]),(0,[z0,z574,z1,z2,z4,z7,z6]),(0,[z35,z0,z2,z4,z7,z94,z6])],[(0,[z0,z1,z575,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z576]),(0,[z0,z1,z2,z4,z7,z94,z47])]],
   [[(0,[z0,z1,z2,z4,z7,z80,z45]),(0,[z51,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z577]),(0,[z0,z578,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z150,z7,z188,z6]),(0,[z0,z1,z579,z2,z4,z7,z6])],[(0,[z35,z0,z1,z2,z4,z7,z6]),(0,[z0,z243,z2,z4,z49,z7,z6]),(0,[z0,z1,z2,z216,z4,z7,z6]),(0,[z492,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z580,z4,z7,z6]),(1,[z117,z1,z2,z4,z70,z6]),(0,[z222,z1,z2,z4,z7,z5,z6]),(0,[z0,z46,z2,z407,z4,z7,z6]),(0,[z0,z243,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z49,z6]),(0,[z0,z1,z2,z151,z3,z4,z6]),(0,[z139,z541,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z184,z7,z201])],[(0,[z581,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z582,z2,z4,z7,z6]),(0,[z0,z2,z36,z4,z13,z7,z6]),(0,[z0,z73,z1,z2,z4,z7,z186]),(0,[z583,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z584,z6])],[(1,[z426,z0,z1,z4,z7,z6]),(0,[z38,z0,z1,z2,z4,z32,z7]),(0,[z0,z1,z2,z4,z7,z585,z6]),(0,[z71,z0,z1,z2,z4,z7,z6])],[(0,[z44,z0,z1,z2,z4,z7,z6]),(1,[z0,z1,z2,z91,z4,z6]),(0,[z0,z1,z2,z4,z104,z7,z6]),(0,[z0,z1,z586,z2,z4,z7,z6])],[(1,[z0,z1,z2,z4,z7,z98]),(0,[z52,z44,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z70,z6]),(0,[z0,z1,z2,z4,z7,z6,z162]),(0,[z0,z25,z1,z2,z3,z4,z6]),(0,[z0,z587,z1,z2,z4,z7,z6]),(1,[z145,z0,z1,z4,z103,z6]),(0,[z0,z588,z1,z2,z4,z7,z6])],[(0,[z52,z0,z1,z2,z165,z4,z6]),(0,[z139,z222,z0,z1,z2,z4,z7]),(0,[z0,z1,z589,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z590,z6]),(0,[z0,z1,z2,z4,z7,z591,z6])]],
   [[(0,[z0,z592,z1,z2,z4,z7,z6]),(0,[z593,z0,z1,z2,z4,z7,z6]),(0,[z52,z230,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z594,z7,z6]),(0,[z48,z52,z0,z1,z2,z4,z6]),(0,[z52,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z595,z7,z6]),(0,[z0,z1,z2,z4,z7,z94,z113]),(0,[z0,z1,z596,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z597]),(0,[z0,z1,z2,z4,z7,z598,z6])],[(0,[z52,z28,z0,z1,z2,z4,z6]),(0,[z67,z0,z1,z2,z4,z7,z262]),(0,[z1,z2,z4,z32,z7,z6,z45])],[(0,[z0,z1,z2,z4,z7,z599,z6]),(0,[z0,z1,z2,z600,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z601]),(0,[z63,z0,z1,z2,z36,z7,z6]),(0,[z0,z602,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z603,z7,z6]),(0,[z0,z138,z1,z2,z4,z7,z6]),(1,[z0,z1,z2,z3,z152,z6])],[(0,[z0,z1,z2,z604,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z605,z6]),(0,[z0,z1,z2,z4,z606,z7,z6]),(0,[z0,z1,z607,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z7,z6,z608]),(0,[z0,z609,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z610,z6]),(0,[z139,z0,z1,z2,z4,z7,z80]),(0,[z48,z0,z1,z2,z195,z7,z6]),(0,[z0,z1,z2,z611,z4,z7,z6]),(0,[z0,z1,z2,z612,z4,z7,z6]),(0,[z0,z1,z2,z4,z613,z7,z6])],[(0,[z0,z1,z2,z4,z7,z154,z6])],[(0,[z0,z1,z2,z614,z4,z7,z6]),(1,[z0,z1,z2,z4,z7,z262]),(0,[z615,z0,z1,z2,z4,z7,z6]),(0,[z139,z230,z0,z1,z2,z4,z7]),(0,[z35,z0,z118,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z616])]],
   [[(0,[z0,z1,z2,z4,z617,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z618]),(0,[z0,z1,z2,z619,z4,z7,z6]),(0,[z0,z1,z168,z4,z7,z47,z6])],[(0,[z620,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z621,z6]),(0,[z28,z0,z1,z195,z4,z7,z6]),(0,[z0,z622,z1,z2,z4,z7,z6]),(1,[z0,z46,z407,z4,z7,z6]),(0,[z0,z1,z2,z4,z184,z182,z6]),(0,[z0,z1,z2,z150,z4,z7,z94]),(0,[z0,z1,z168,z2,z4,z7,z6]),(0,[z623,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z184,z7,z93])],[(0,[z0,z1,z2,z4,z624,z7,z6]),(0,[z52,z0,z1,z2,z4,z5,z6]),(0,[z63,z0,z1,z2,z3,z4,z6]),(0,[z625,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z201,z94]),(0,[z0,z1,z2,z3,z3,z4,z6]),(1,[z0,z1,z2,z150,z7,z188])],[(0,[z0,z1,z2,z626,z4,z7,z6])],[(0,[z0,z1,z2,z4,z32,z7,z6]),(0,[z0,z1,z2,z4,z627,z7,z6]),(1,[z0,z25,z2,z4,z7,z80]),(0,[z628,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z629])],[(0,[z630,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z182,z6,z93]),(0,[z0,z1,z2,z4,z7,z6,z631]),(0,[z0,z1,z2,z4,z179,z7,z6])],[(0,[z0,z1,z2,z4,z632,z7,z6]),(0,[z0,z1,z633,z2,z4,z7,z6]),(0,[z634,z0,z1,z2,z3,z4,z6])],[(0,[z31,z0,z1,z2,z68,z7,z6]),(0,[z0,z1,z2,z635,z4,z7,z6]),(0,[z0,z1,z636,z2,z4,z7,z6]),(0,[z0,z1,z2,z637,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z431,z6]),(0,[z0,z1,z2,z3,z4,z6,z140]),(0,[z0,z638,z1,z2,z4,z7,z6])]],
   [[(0,[z0,z1,z2,z4,z7,z639,z6]),(0,[z0,z1,z2,z4,z7,z640,z6]),(0,[z0,z1,z2,z4,z7,z94,z45]),(0,[z52,z560,z0,z1,z2,z4,z6])],[(0,[z67,z0,z1,z29,z4,z7,z6]),(0,[z0,z1,z641,z2,z4,z7,z6]),(0,[z0,z157,z1,z2,z4,z7,z102]),(0,[z642,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z152,z6]),(0,[z362,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z407,z4,z7,z6]),(0,[z0,z643,z1,z2,z4,z7,z6]),(0,[z0,z73,z1,z2,z4,z7,z24]),(0,[z0,z1,z2,z549,z3,z4,z6])],[(1,[z52,z0,z1,z66,z4,z6])],[(0,[z0,z644,z1,z2,z4,z7,z6]),(0,[z645,z0,z1,z2,z4,z7,z6]),(0,[z35,z0,z25,z2,z4,z7,z6])],[(0,[z142,z10,z1,z2,z4,z7,z6]),(0,[z142,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z646,z4,z7,z6]),(1,[z0,z1,z2,z508,z4,z6]),(0,[z0,z138,z1,z2,z4,z258,z6])],[(1,[z69,z1,z2,z4,z100,z6]),(0,[z0,z1,z647,z2,z4,z7,z6]),(0,[z139,z0,z1,z2,z4,z7,z188]),(0,[z0,z1,z2,z151,z4,z7,z6])],[(0,[z0,z1,z648,z2,z4,z7,z6]),(0,[z0,z649,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z650,z6]),(0,[z0,z73,z1,z2,z4,z490,z6]),(0,[z651,z0,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z49,z6]),(0,[z652,z0,z1,z2,z4,z7,z6])]],
   [[(1,[z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z653]),(0,[z0,z1,z29,z2,z4,z341,z6]),(0,[z0,z1,z2,z4,z654,z7,z6]),(0,[z0,z1,z2,z655,z4,z7,z6]),(0,[z0,z1,z656,z2,z4,z7,z6]),(0,[z657,z0,z1,z2,z4,z7,z6]),(0,[z658,z0,z1,z2,z4,z7,z6]),(1,[z0,z2,z4,z7,z148,z6])],[(0,[z0,z2,z4,z7,z188,z148,z6])],[(0,[z0,z1,z99,z2,z4,z7,z6]),(0,[z0,z1,z659,z2,z4,z7,z6]),(1,[z0,z73,z2,z36,z7,z6]),(0,[z0,z25,z1,z2,z4,z7,z6]),(0,[z378,z52,z0,z1,z2,z4,z6])],[(0,[z205,z0,z2,z4,z32,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z660]),(0,[z0,z1,z2,z4,z7,z6,z661]),(0,[z52,z0,z1,z2,z4,z70,z6]),(1,[z1,z2,z4,z179,z7,z6]),(0,[z52,z0,z1,z2,z4,z103,z6])],[(0,[z52,z142,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z7,z662,z6]),(0,[z0,z1,z2,z4,z663,z7,z6])],[(0,[z664,z0,z1,z2,z4,z7,z6]),(0,[z0,z240,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z214,z4,z7,z6])],[(0,[z0,z1,z2,z665,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z666]),(0,[z52,z0,z60,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z667,z7,z6]),(1,[z52,z0,z1,z2,z154,z6])],[(0,[z69,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z194,z2,z4,z131,z6]),(0,[z0,z1,z2,z4,z103,z6,z93]),(0,[z0,z1,z2,z3,z4,z47,z6]),(0,[z0,z1,z2,z4,z7,z668,z6])]],
   [[(0,[z0,z1,z2,z669,z4,z7,z6]),(0,[z0,z60,z1,z2,z4,z182,z6]),(0,[z0,z670,z1,z2,z4,z7,z6]),(0,[z35,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z671,z7,z6])],[(0,[z97,z0,z10,z2,z4,z7,z6]),(0,[z672,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z673,z2,z4,z7,z6]),(0,[z63,z52,z0,z1,z2,z4,z6]),(0,[z0,z674,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z675])],[(0,[z0,z1,z676,z2,z4,z7,z6]),(1,[z28,z1,z165,z4,z7,z6]),(0,[z677,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z678,z6])],[(0,[z0,z1,z2,z4,z7,z6,z679]),(0,[z88,z0,z1,z2,z3,z4,z6]),(0,[z680,z0,z1,z2,z4,z7,z6])],[(0,[z681,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z682,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z94,z5]),(0,[z0,z1,z2,z3,z4,z6,z80]),(0,[z0,z213,z1,z2,z4,z7,z6]),(1,[z0,z138,z1,z4,z7,z113]),(0,[z0,z1,z2,z4,z683,z7,z6])],[(0,[z230,z1,z2,z4,z7,z6,z45]),(0,[z0,z684,z1,z2,z4,z7,z6]),(0,[z685,z0,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z686,z7,z6]),(0,[z0,z1,z2,z687,z4,z7,z6]),(1,[z235,z0,z1,z4,z7,z6]),(0,[z0,z1,z688,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z689])],[(0,[z52,z0,z46,z1,z2,z4,z6]),(0,[z145,z0,z1,z2,z4,z7,z6]),(0,[z0,z305,z1,z2,z4,z7,z6]),(0,[z541,z0,z1,z2,z4,z7,z6])]],
   [[(0,[z0,z1,z2,z4,z690,z7,z6]),(0,[z31,z1,z29,z2,z4,z7,z6]),(0,[z0,z73,z1,z2,z13,z7,z6]),(0,[z0,z1,z2,z4,z7,z80,z93]),(0,[z0,z1,z2,z4,z7,z691,z6]),(0,[z0,z1,z2,z91,z4,z7,z6]),(1,[z215,z1,z2,z4,z7,z6])],[(0,[z142,z0,z2,z36,z4,z7,z6]),(0,[z67,z0,z1,z195,z4,z7,z6]),(0,[z0,z1,z2,z692,z4,z7,z6]),(0,[z426,z0,z1,z4,z32,z7,z6]),(1,[z0,z1,z2,z4,z6,z252])],[(0,[z117,z0,z1,z2,z4,z7,z6]),(0,[z634,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z6,z693])],[(0,[z0,z1,z2,z4,z694,z7,z6]),(0,[z145,z67,z0,z1,z4,z7,z6]),(0,[z0,z1,z695,z2,z4,z7,z6]),(0,[z0,z157,z1,z2,z4,z7,z6]),(0,[z696,z0,z1,z2,z4,z7,z6])],[(0,[z697,z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z698,z4,z7,z6]),(0,[z0,z183,z1,z2,z4,z49,z7]),(0,[z0,z1,z2,z4,z7,z6,z699]),(0,[z52,z0,z1,z2,z4,z6,z140])],[(0,[z0,z1,z2,z4,z7,z6,z700]),(0,[z0,z1,z2,z4,z7,z6,z701])],[(1,[z0,z1,z2,z4,z42,z6]),(0,[z0,z1,z2,z4,z7,z702,z6]),(0,[z52,z0,z1,z2,z4,z152,z6])],[(0,[z703,z0,z1,z2,z4,z7,z6]),(0,[z63,z0,z2,z4,z7,z6,z80]),(0,[z0,z1,z2,z4,z7,z6,z704]),(0,[z0,z1,z2,z705,z4,z7,z6]),(0,[z0,z1,z2,z619,z3,z4,z6]),(0,[z0,z1,z2,z4,z706,z7,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z4,z707,z6]),(0,[z708,z0,z1,z2,z4,z6]),(0,[z0,z709,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z710,z6]),(0,[z52,z0,z1,z4,z268,z6]),(0,[z0,z46,z407,z4,z7,z6]),(0,[z51,z0,z447,z2,z4,z6]),(0,[z52,z0,z1,z2,z711,z6])],[(0,[z0,z2,z4,z7,z712,z6]),(0,[z0,z1,z2,z4,z6,z713]),(0,[z0,z714,z2,z4,z7,z6]),(0,[z235,z0,z1,z3,z4,z6]),(0,[z546,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z4,z26,z80]),(0,[z52,z0,z1,z4,z79,z6]),(0,[z0,z1,z2,z715,z4,z6]),(0,[z0,z1,z2,z711,z154,z6]),(0,[z0,z1,z2,z3,z4,z716]),(0,[z0,z1,z2,z150,z7,z188])],[(0,[z0,z1,z2,z4,z717,z6]),(0,[z0,z1,z718,z4,z7,z6]),(0,[z0,z1,z2,z719,z7,z6]),(0,[z720,z0,z1,z2,z4,z6]),(0,[z205,z0,z240,z2,z4,z6]),(0,[z52,z0,z1,z4,z369,z6]),(0,[z0,z1,z2,z4,z6,z721]),(0,[z0,z124,z2,z4,z7,z45]),(0,[z0,z243,z2,z91,z4,z6]),(0,[z52,z0,z1,z2,z150,z188])],[(0,[z0,z722,z1,z2,z4,z7]),(0,[z0,z2,z121,z4,z185,z6]),(0,[z0,z1,z2,z4,z74,z186]),(0,[z0,z60,z2,z4,z7,z130]),(0,[z0,z25,z2,z4,z7,z80]),(0,[z0,z450,z1,z150,z4,z7]),(0,[z52,z0,z1,z2,z290,z6]),(0,[z215,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z4,z723,z6]),(0,[z1,z2,z4,z724,z7,z6]),(0,[z0,z1,z2,z4,z182,z130]),(0,[z0,z725,z1,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z234]),(0,[z0,z1,z2,z4,z7,z726]),(0,[z52,z0,z2,z214,z4,z6])],[(0,[z0,z1,z2,z4,z727,z6]),(0,[z0,z2,z728,z4,z7,z6]),(0,[z0,z1,z2,z729,z4,z6]),(0,[z1,z2,z4,z7,z5,z730]),(0,[z0,z1,z731,z4,z7,z6]),(0,[z0,z183,z1,z2,z3,z4]),(0,[z0,z1,z2,z4,z6,z732]),(0,[z0,z1,z4,z733,z7,z6])],[(0,[z0,z1,z2,z4,z734,z6]),(0,[z0,z240,z1,z2,z4,z86]),(0,[z0,z46,z407,z4,z7,z82]),(0,[z0,z1,z2,z4,z153,z6]),(0,[z0,z1,z2,z4,z735,z6]),(0,[z1,z2,z3,z4,z179,z6]),(0,[z0,z1,z2,z4,z184,z431])],[(0,[z0,z1,z2,z4,z159,z6]),(0,[z0,z1,z2,z4,z736,z6]),(0,[z0,z1,z4,z7,z47,z162]),(0,[z52,z0,z1,z2,z463,z6]),(0,[z737,z1,z2,z4,z7,z6])]],
   [[(0,[z0,z1,z2,z4,z7,z162]),(0,[z0,z1,z2,z4,z7,z738]),(0,[z739,z1,z2,z4,z7,z6]),(0,[z0,z740,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z741,z6]),(0,[z0,z1,z2,z4,z201,z158])],[(0,[z63,z0,z2,z4,z7,z116]),(0,[z0,z1,z2,z4,z742,z6]),(0,[z139,z0,z1,z2,z478,z7]),(0,[z0,z1,z2,z4,z743,z6]),(0,[z0,z2,z744,z4,z7,z6]),(0,[z52,z0,z1,z66,z4,z6])],[(0,[z0,z1,z2,z4,z7,z745]),(0,[z0,z1,z2,z4,z746,z6]),(0,[z1,z2,z4,z7,z6,z747]),(0,[z145,z0,z1,z4,z146,z6])],[(0,[z97,z99,z2,z4,z42,z6]),(0,[z0,z1,z748,z4,z7,z6]),(0,[z1,z319,z2,z4,z7,z45]),(0,[z230,z352,z1,z2,z4,z7]),(0,[z0,z64,z4,z87,z7,z6]),(0,[z0,z749,z1,z2,z4,z6]),(0,[z0,z1,z2,z508,z4,z6]),(0,[z0,z183,z1,z2,z4,z7])],[(0,[z69,z1,z2,z4,z100,z6]),(0,[z0,z1,z2,z4,z750,z6]),(0,[z0,z163,z1,z2,z4,z6]),(0,[z0,z2,z4,z234,z212,z7])],[(0,[z751,z0,z1,z4,z7,z6]),(0,[z0,z1,z2,z4,z6,z752]),(0,[z0,z1,z2,z4,z7,z753]),(0,[z0,z138,z1,z265,z4,z7])],[(0,[z0,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z754]),(0,[z52,z0,z1,z2,z85,z6]),(0,[z0,z2,z4,z7,z755,z6]),(0,[z0,z756,z2,z4,z7,z6]),(0,[z0,z2,z4,z7,z148,z6]),(0,[z0,z2,z4,z7,z182,z130]),(0,[z0,z2,z285,z4,z7,z80]),(0,[z0,z1,z539,z4,z171,z6]),(0,[z139,z0,z1,z2,z440,z140])]],
   [[(0,[z117,z235,z1,z4,z70,z6]),(0,[z387,z370,z1,z2,z4,z6])],[(0,[z630,z28,z1,z4,z7,z6]),(0,[z0,z1,z2,z4,z757,z6]),(0,[z0,z73,z2,z36,z7,z6]),(0,[z0,z2,z4,z758,z7,z6]),(0,[z0,z73,z2,z3,z36,z6]),(0,[z0,z1,z2,z4,z759,z6]),(0,[z0,z2,z760,z4,z7,z6]),(0,[z761,z1,z2,z3,z4,z6])],[(0,[z222,z1,z2,z4,z7,z368]),(0,[z762,z1,z2,z4,z7,z6]),(0,[z0,z2,z4,z763,z182,z6])],[(0,[z0,z1,z2,z764,z4,z6]),(0,[z0,z1,z2,z765,z4,z6]),(0,[z52,z44,z1,z2,z68,z6]),(0,[z0,z766,z1,z4,z7,z6]),(0,[z0,z1,z168,z4,z7,z585]),(0,[z0,z2,z4,z767,z7,z6]),(0,[z0,z1,z2,z768,z4,z6])],[(0,[z0,z1,z2,z4,z769,z6]),(0,[z426,z1,z4,z7,z6,z45]),(0,[z52,z0,z1,z2,z339,z6]),(0,[z0,z312,z2,z4,z7,z94]),(0,[z0,z1,z66,z3,z4,z6])],[(0,[z0,z1,z2,z4,z770,z6]),(0,[z0,z240,z1,z4,z369,z6]),(0,[z0,z1,z2,z4,z7,z82]),(0,[z63,z0,z450,z4,z7,z6]),(0,[z0,z1,z2,z4,z771,z6]),(0,[z145,z357,z1,z4,z7,z6]),(0,[z0,z1,z2,z4,z772,z6])],[(0,[z0,z1,z2,z4,z773,z7]),(0,[z52,z426,z0,z1,z4,z6]),(0,[z0,z118,z2,z4,z7,z162]),(0,[z774,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z775,z4,z7]),(0,[z0,z1,z2,z4,z776,z6])]],
   [[(0,[z0,z1,z2,z4,z777,z6])],[(0,[z0,z1,z2,z4,z7,z778]),(0,[z0,z1,z779,z4,z7,z6]),(0,[z63,z52,z0,z2,z13,z6]),(0,[z48,z357,z1,z49,z7,z6])],[(0,[z38,z0,z2,z4,z185,z7]),(0,[z0,z46,z543,z4,z7,z6]),(0,[z0,z1,z2,z4,z74,z24]),(0,[z0,z243,z2,z508,z4,z6])],[(0,[z0,z157,z2,z4,z182,z130])],[(0,[z0,z1,z2,z780,z4,z6]),(0,[z0,z138,z1,z4,z7,z162]),(0,[z0,z1,z2,z4,z61,z130]),(0,[z0,z1,z2,z3,z4,z102]),(0,[z0,z25,z2,z4,z26,z80]),(0,[z0,z2,z4,z7,z94,z781]),(0,[z0,z1,z168,z4,z7,z782])],[(0,[z783,z0,z1,z2,z4,z6]),(0,[z97,z99,z2,z3,z4,z6]),(0,[z235,z0,z1,z4,z7,z6]),(0,[z28,z1,z669,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z716])],[(0,[z0,z450,z1,z4,z7,z47]),(0,[z0,z253,z2,z4,z7,z80]),(0,[z35,z0,z2,z4,z7,z781]),(0,[z0,z1,z194,z343,z7,z6]),(0,[z52,z0,z1,z2,z119,z6]),(0,[z0,z1,z2,z4,z201,z784])],[(0,[z215,z1,z2,z4,z7,z6]),(0,[z69,z370,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z455,z6]),(0,[z0,z1,z2,z4,z7,z781]),(0,[z0,z1,z2,z4,z545,z201]),(0,[z0,z1,z2,z549,z4,z147])]],
   [[(0,[z31,z1,z2,z86,z32,z7]),(0,[z63,z0,z2,z594,z7,z6]),(0,[z0,z1,z2,z4,z785,z6]),(0,[z0,z203,z1,z4,z103,z6]),(0,[z0,z1,z2,z4,z6,z252])],[(0,[z786,z1,z2,z4,z7,z6]),(0,[z48,z0,z1,z787,z7,z6]),(0,[z0,z1,z91,z4,z171,z6]),(0,[z0,z1,z2,z4,z258,z6])],[(0,[z0,z788,z1,z2,z4,z7]),(0,[z0,z1,z2,z4,z20,z162]),(0,[z0,z1,z789,z4,z7,z6]),(0,[z0,z1,z216,z4,z182,z6]),(0,[z52,z0,z450,z1,z4,z6]),(0,[z0,z124,z2,z3,z4,z6])],[(0,[z0,z1,z2,z790,z4,z6]),(0,[z117,z1,z2,z4,z381,z6]),(0,[z0,z1,z2,z285,z4,z93]),(0,[z0,z2,z4,z791,z7,z6]),(0,[z52,z0,z792,z2,z4,z6])],[(0,[z52,z0,z1,z2,z690,z6]),(0,[z31,z240,z1,z2,z32,z6]),(0,[z0,z1,z4,z61,z268,z6]),(0,[z145,z0,z1,z4,z131,z6]),(0,[z0,z1,z2,z4,z184,z415]),(0,[z0,z124,z2,z4,z104,z6]),(0,[z52,z0,z1,z2,z4,z793]),(0,[z0,z1,z273,z619,z4,z6])],[(0,[z38,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z4,z794,z6]),(0,[z48,z1,z179,z49,z7,z6]),(0,[z0,z1,z194,z195,z131,z6]),(0,[z122,z0,z1,z216,z4,z6])],[(0,[z426,z1,z68,z4,z7,z6]),(0,[z222,z1,z2,z4,z7,z730]),(0,[z0,z1,z2,z4,z795,z6]),(0,[z796,z1,z2,z4,z7,z6])],[(0,[z0,z779,z407,z4,z7,z6]),(0,[z0,z797,z1,z2,z4,z6]),(0,[z35,z0,z2,z4,z26,z6]),(0,[z0,z638,z2,z4,z7,z94])]],
   [[(0,[z52,z97,z99,z2,z4,z6]),(0,[z426,z205,z0,z4,z7,z6]),(0,[z117,z1,z4,z70,z268,z6]),(0,[z0,z138,z1,z4,z7,z474]),(0,[z63,z0,z2,z617,z7,z6]),(0,[z63,z0,z163,z2,z13,z6]),(0,[z0,z1,z2,z4,z26,z6]),(0,[z0,z60,z2,z4,z105,z6]),(0,[z0,z1,z2,z214,z4,z93]),(1,[z0,z1,z2,z4,z784])],[(0,[z0,z1,z798,z4,z7,z6]),(0,[z0,z1,z2,z799,z4,z6]),(0,[z0,z1,z2,z800,z4,z6]),(0,[z52,z0,z801,z2,z4,z6])],[(0,[z0,z1,z2,z4,z7,z802]),(0,[z352,z1,z2,z4,z7,z80]),(0,[z357,z1,z2,z91,z4,z6]),(0,[z0,z1,z2,z4,z803,z6]),(0,[z52,z0,z1,z804,z4,z6]),(0,[z52,z805,z1,z2,z4,z6]),(0,[z139,z52,z0,z1,z2,z140])],[(0,[z1,z2,z4,z70,z806,z6]),(0,[z0,z2,z36,z7,z339,z6]),(0,[z0,z2,z4,z26,z6,z80]),(0,[z365,z0,z1,z2,z3,z6])],[(0,[z38,z0,z1,z2,z4,z7]),(0,[z0,z64,z779,z4,z7,z6]),(0,[z0,z1,z2,z807,z4,z6]),(0,[z0,z1,z2,z4,z234,z7]),(0,[z0,z1,z2,z4,z6,z37]),(0,[z0,z1,z2,z4,z147,z93])],[(0,[z0,z1,z2,z3,z84,z6]),(0,[z52,z0,z1,z808,z4,z6]),(0,[z0,z1,z809,z4,z7,z6]),(0,[z0,z2,z4,z291,z148,z6])],[(0,[z0,z1,z2,z810,z7,z6]),(0,[z0,z1,z2,z4,z811,z6]),(0,[z35,z0,z2,z4,z7,z428]),(0,[z812,z1,z2,z4,z7,z6]),(0,[z0,z2,z813,z4,z7,z6])],[(0,[z0,z1,z2,z4,z814,z7]),(0,[z0,z1,z2,z4,z7,z815]),(0,[z0,z1,z2,z150,z413,z7]),(0,[z0,z1,z2,z4,z20,z82]),(0,[z0,z1,z2,z3,z4,z162]),(0,[z0,z450,z407,z4,z7,z6]),(0,[z0,z816,z1,z4,z7,z6]),(0,[z48,z0,z183,z1,z49,z7])]],
   [[(0,[z1,z2,z817,z4,z7,z6])],[(0,[z0,z1,z818,z4,z7,z6]),(0,[z31,z1,z2,z32,z7,z6]),(0,[z38,z0,z240,z1,z2,z4]),(0,[z1,z2,z4,z7,z730,z6]),(0,[z0,z819,z1,z2,z4,z6]),(0,[z0,z587,z2,z4,z182,z6])],[(0,[z0,z1,z2,z4,z820,z6]),(0,[z0,z1,z2,z4,z7,z821]),(0,[z0,z822,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z823]),(0,[z117,z1,z2,z4,z806,z6]),(0,[z48,z357,z1,z4,z7,z6]),(0,[z0,z2,z4,z7,z824,z6])],[(0,[z52,z0,z1,z2,z4,z98]),(0,[z0,z1,z2,z4,z75,z6]),(0,[z52,z222,z1,z2,z4,z5]),(0,[z825,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z4,z102]),(0,[z0,z1,z4,z826,z7,z6]),(0,[z145,z0,z1,z4,z733,z6])],[(0,[z0,z1,z2,z827,z7,z6])],[(0,[z0,z1,z828,z4,z7,z6]),(0,[z0,z829,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z830]),(0,[z831,z0,z1,z2,z7,z6])],[(0,[z0,z832,z1,z4,z7,z6]),(0,[z139,z0,z1,z2,z613,z7])],[(0,[z426,z0,z240,z1,z4,z6]),(0,[z0,z1,z2,z4,z7,z833]),(0,[z0,z1,z2,z4,z834,z6])]],
   [[(0,[z0,z1,z2,z4,z7,z835]),(0,[z0,z1,z2,z4,z836,z6]),(0,[z0,z1,z2,z4,z6,z837]),(0,[z183,z1,z2,z4,z179,z7]),(0,[z0,z1,z2,z4,z6,z838])],[(0,[z97,z99,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z519,z6]),(0,[z0,z1,z2,z4,z839,z6]),(0,[z0,z1,z2,z4,z490,z24]),(0,[z0,z2,z214,z4,z6,z93])],[(0,[z28,z1,z580,z4,z7,z6]),(0,[z0,z1,z840,z4,z7,z6]),(0,[z0,z1,z4,z841,z7,z6]),(0,[z0,z1,z216,z4,z61,z6]),(0,[z0,z25,z2,z4,z7,z781])],[(0,[z842,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z843,z4,z6]),(0,[z0,z1,z844,z4,z7,z6]),(0,[z0,z1,z2,z845,z4,z6])],[(0,[z52,z0,z1,z2,z4,z262]),(0,[z0,z1,z2,z3,z4,z82])],[(0,[z0,z1,z2,z4,z846,z6]),(1,[z0,z2,z214,z4,z93])],[(0,[z1,z748,z165,z4,z7,z6]),(0,[z0,z1,z2,z121,z4,z6]),(0,[z0,z2,z847,z4,z7,z6]),(0,[z0,z124,z2,z4,z7,z6]),(0,[z139,z0,z1,z2,z252,z140]),(0,[z848,z1,z2,z4,z7,z6])],[(0,[z97,z99,z2,z4,z210,z6]),(0,[z0,z849,z1,z4,z7,z6]),(0,[z35,z0,z2,z4,z7,z111]),(0,[z175,z0,z2,z4,z7,z80]),(0,[z0,z2,z4,z182,z80,z93]),(0,[z0,z183,z1,z2,z508,z4]),(0,[z850,z1,z2,z4,z7,z6]),(0,[z0,z1,z216,z4,z184,z6])]],
   [[(0,[z0,z1,z2,z4,z851,z6]),(0,[z0,z1,z852,z4,z7,z6]),(0,[z0,z1,z2,z4,z853,z6])],[(0,[z0,z1,z2,z4,z7,z854]),(0,[z0,z1,z2,z7,z855,z6]),(0,[z0,z1,z2,z4,z14,z6]),(0,[z0,z2,z4,z61,z763,z6])],[(0,[z357,z1,z2,z508,z4,z6]),(0,[z0,z2,z4,z7,z856,z6]),(0,[z0,z1,z4,z131,z171,z6]),(0,[z0,z1,z2,z150,z188,z37])],[(0,[z0,z1,z2,z7,z6,z857]),(0,[z858,z0,z1,z2,z4,z7]),(0,[z0,z1,z2,z3,z4,z218]),(0,[z0,z1,z2,z859,z4,z6]),(0,[z0,z2,z36,z4,z7,z162]),(1,[z0,z1,z4,z7,z782])],[(0,[z0,z1,z2,z4,z860,z6]),(0,[z0,z510,z2,z4,z7,z80]),(0,[z0,z243,z2,z3,z4,z6]),(0,[z52,z0,z213,z2,z4,z6])],[(0,[z357,z1,z2,z4,z7,z6]),(0,[z356,z1,z2,z4,z100,z6]),(0,[z0,z450,z118,z4,z7,z6]),(0,[z0,z60,z2,z4,z61,z6]),(0,[z35,z0,z2,z4,z7,z94]),(1,[z0,z1,z2,z711,z6])],[(0,[z222,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z763,z6]),(0,[z861,z0,z1,z2,z4,z6]),(0,[z48,z0,z1,z91,z49,z6]),(0,[z145,z0,z1,z216,z4,z6])],[(0,[z28,z1,z614,z4,z7,z6])]],
   [[(0,[z52,z38,z0,z1,z2,z4]),(0,[z0,z124,z2,z150,z4,z7]),(0,[z0,z1,z168,z4,z554,z7])],[(0,[z52,z28,z1,z165,z4,z6]),(0,[z0,z1,z4,z369,z7,z6]),(0,[z0,z1,z2,z4,z862,z6])],[(0,[z564,z0,z1,z2,z3,z6]),(0,[z0,z2,z4,z212,z7,z6])],[(0,[z0,z1,z2,z4,z7,z863]),(0,[z0,z1,z2,z4,z864,z7]),(0,[z44,z1,z2,z68,z159,z6]),(0,[z0,z865,z2,z4,z7,z6]),(0,[z1,z2,z91,z4,z179,z6]),(0,[z0,z1,z66,z4,z103,z6])],[(0,[z0,z1,z2,z4,z866,z6]),(0,[z0,z1,z4,z787,z7,z6]),(0,[z362,z52,z0,z2,z4,z6]),(0,[z52,z0,z1,z66,z154,z6])],[(0,[z52,z0,z1,z2,z4,z6]),(0,[z31,z1,z2,z690,z7,z6]),(0,[z0,z1,z2,z4,z867,z6]),(0,[z0,z2,z36,z245,z7,z6]),(0,[z0,z1,z2,z4,z868,z6]),(0,[z0,z1,z2,z3,z4,z186]),(0,[z869,z0,z1,z2,z4,z6]),(0,[z52,z0,z1,z216,z4,z6])],[(0,[z0,z1,z2,z4,z76,z6]),(0,[z1,z2,z4,z827,z7,z6]),(0,[z0,z240,z2,z4,z185,z6]),(0,[z38,z352,z1,z2,z4,z7]),(0,[z378,z0,z1,z2,z4,z237]),(0,[z298,z0,z1,z4,z146,z6])],[(0,[z0,z1,z91,z216,z4,z6]),(0,[z0,z1,z195,z787,z7,z6])]],
   [[(0,[z0,z450,z1,z4,z870,z6]),(1,[z0,z1,z787,z7,z6]),(0,[z0,z124,z2,z4,z258,z6]),(0,[z0,z1,z2,z4,z6,z784])],[(0,[z352,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z871,z6]),(0,[z63,z0,z2,z13,z7,z6]),(0,[z0,z2,z4,z7,z763,z6]),(0,[z0,z556,z2,z4,z7,z94]),(0,[z0,z872,z2,z4,z7,z6]),(0,[z873,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z4,z874,z6]),(0,[z0,z1,z2,z875,z7,z6]),(0,[z0,z876,z2,z4,z7,z6]),(0,[z652,z1,z2,z4,z7,z5]),(0,[z0,z1,z877,z2,z4,z7])],[(0,[z0,z1,z2,z878,z7,z6]),(0,[z44,z1,z2,z68,z7,z6]),(0,[z44,z1,z2,z403,z7,z6]),(0,[z52,z0,z1,z2,z4,z82]),(0,[z1,z2,z4,z7,z879,z6]),(0,[z0,z1,z804,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z130]),(0,[z0,z1,z880,z4,z7,z6]),(0,[z0,z1,z2,z151,z4,z93])],[(0,[z1,z29,z2,z4,z7,z262]),(0,[z0,z1,z2,z4,z881,z6]),(0,[z52,z0,z124,z2,z4,z6]),(0,[z0,z1,z882,z2,z4,z6])],[(0,[z52,z0,z1,z2,z606,z6]),(0,[z0,z1,z579,z4,z171,z6])],[(0,[z0,z1,z2,z4,z883,z6]),(0,[z1,z2,z748,z4,z7,z6])],[(0,[z0,z2,z4,z7,z781,z80]),(0,[z884,z1,z2,z4,z7,z6]),(0,[z139,z541,z1,z2,z7,z140])]],
   [[(0,[z0,z1,z2,z4,z210,z6]),(0,[z0,z1,z2,z885,z7,z6]),(0,[z0,z886,z2,z4,z7,z6]),(0,[z0,z183,z2,z4,z212,z7]),(0,[z139,z0,z1,z2,z7,z140])],[(0,[z685,z1,z2,z4,z7,z45]),(0,[z48,z52,z0,z1,z49,z6])],[(0,[z0,z1,z887,z2,z4,z7]),(0,[z888,z1,z2,z4,z7,z6])],[(0,[z0,z1,z4,z406,z171,z6]),(1,[z0,z2,z4,z763,z6]),(0,[z0,z2,z461,z4,z7,z80]),(0,[z357,z1,z195,z4,z7,z6]),(0,[z0,z2,z150,z7,z188,z148])],[(0,[z0,z889,z1,z4,z7,z6]),(0,[z890,z0,z1,z2,z4,z6]),(0,[z0,z46,z407,z4,z281,z6]),(0,[z1,z2,z3,z4,z57,z6])],[(0,[z52,z0,z1,z2,z15,z6]),(0,[z0,z157,z2,z4,z763,z6]),(0,[z52,z0,z1,z194,z195,z6])],[(0,[z0,z1,z2,z4,z7,z891]),(0,[z0,z1,z892,z4,z7,z6]),(0,[z48,z0,z1,z508,z49,z6]),(0,[z0,z1,z2,z4,z784,z93])],[(0,[z0,z1,z2,z4,z7,z218]),(0,[z35,z0,z2,z4,z7,z411]),(0,[z0,z1,z2,z4,z26,z94]),(0,[z52,z0,z1,z2,z364,z6]),(0,[z0,z1,z2,z4,z893,z6]),(0,[z52,z0,z894,z2,z4,z6]),(0,[z0,z1,z2,z151,z4,z237]),(0,[z362,z0,z2,z4,z291,z6])]],
   [[(0,[z0,z240,z1,z2,z4,z6]),(0,[z0,z1,z4,z7,z895,z6]),(0,[z0,z243,z2,z4,z7,z6]),(0,[z0,z2,z4,z182,z6,z130])],[(0,[z0,z2,z779,z4,z7,z6]),(0,[z0,z559,z2,z4,z7,z80])],[(0,[z222,z1,z2,z4,z7,z5])],[(0,[z0,z1,z2,z4,z896,z6]),(0,[z0,z1,z2,z4,z897,z6]),(0,[z0,z1,z2,z4,z898,z6]),(0,[z899,z0,z1,z2,z7,z6])],[(0,[z0,z1,z900,z4,z7,z6]),(0,[z38,z0,z1,z2,z121,z4]),(0,[z1,z2,z4,z806,z7,z6]),(0,[z0,z1,z2,z4,z281,z162]),(0,[z0,z1,z2,z4,z901,z7]),(0,[z112,z0,z1,z216,z4,z6]),(0,[z0,z1,z2,z4,z6,z902])],[(0,[z0,z1,z2,z4,z42,z116])],[(0,[z282,z1,z2,z4,z7,z45]),(0,[z0,z1,z2,z4,z903,z6])],[(0,[z904,z0,z1,z2,z4,z7]),(0,[z0,z1,z2,z905,z4,z6]),(0,[z1,z2,z4,z906,z7,z6]),(0,[z0,z1,z907,z2,z4,z6]),(0,[z52,z0,z243,z2,z4,z6]),(0,[z0,z1,z168,z4,z7,z47]),(0,[z52,z0,z1,z908,z4,z6])]],
   [[(0,[z0,z1,z2,z909,z4,z6]),(0,[z0,z1,z2,z91,z4,z234]),(0,[z52,z0,z325,z2,z4,z6])],[(0,[z0,z1,z4,z86,z369,z7]),(0,[z0,z1,z2,z4,z7,z910]),(0,[z0,z1,z2,z4,z7,z186]),(0,[z1,z2,z4,z7,z57,z80]),(0,[z0,z1,z2,z150,z260,z7])],[(0,[z0,z1,z2,z4,z911,z6]),(0,[z0,z1,z2,z4,z912,z6]),(0,[z0,z1,z2,z4,z6,z913]),(0,[z0,z1,z4,z7,z6,z914])],[(0,[z0,z915,z1,z2,z4,z6]),(0,[z31,z2,z185,z32,z7,z6]),(0,[z0,z1,z2,z4,z7,z916]),(0,[z0,z1,z2,z4,z806,z6]),(0,[z0,z1,z2,z4,z281,z6]),(0,[z52,z0,z118,z64,z4,z6]),(0,[z0,z73,z2,z36,z7,z186]),(0,[z52,z0,z1,z2,z200,z6]),(0,[z0,z450,z1,z4,z7,z113]),(0,[z139,z0,z450,z1,z4,z7]),(0,[z917,z0,z1,z2,z4,z6]),(0,[z0,z918,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z919,z6]),(0,[z0,z2,z494,z4,z7,z80]),(0,[z35,z0,z2,z3,z4,z94]),(0,[z920,z1,z2,z4,z7,z6]),(0,[z357,z1,z2,z3,z4,z6]),(0,[z52,z215,z1,z2,z4,z6]),(0,[z0,z1,z921,z4,z7,z6])],[(0,[z0,z1,z2,z4,z922,z6]),(0,[z0,z1,z923,z4,z7,z6]),(0,[z0,z213,z2,z4,z7,z6]),(0,[z873,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z924,z6])],[(0,[z0,z792,z2,z4,z7,z6]),(0,[z31,z1,z2,z827,z7,z6]),(0,[z0,z925,z2,z4,z7,z6]),(0,[z0,z1,z66,z4,z171,z6]),(0,[z0,z926,z1,z2,z4,z6]),(0,[z0,z1,z4,z7,z47,z782])],[(0,[z0,z927,z2,z4,z7,z6]),(0,[z0,z928,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z782])]],
   [[(0,[z52,z0,z1,z2,z665,z6]),(0,[z0,z1,z2,z4,z7,z929])],[(0,[z0,z1,z4,z7,z6,z930]),(0,[z230,z1,z2,z4,z7,z730]),(0,[z0,z1,z2,z4,z281,z82]),(0,[z63,z0,z2,z758,z7,z6]),(0,[z0,z1,z216,z4,z7,z6]),(0,[z52,z0,z1,z2,z466,z6])],[(0,[z31,z52,z1,z2,z32,z6]),(0,[z205,z38,z0,z2,z4,z7]),(0,[z931,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z932,z6]),(0,[z0,z1,z2,z150,z7,z339])],[(0,[z376,z1,z2,z32,z7,z6]),(0,[z0,z933,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z184,z784])],[(0,[z934,z0,z1,z2,z4,z6]),(0,[z52,z1,z2,z4,z179,z6])],[(0,[z52,z142,z10,z2,z4,z6]),(0,[z48,z0,z1,z690,z7,z6]),(0,[z0,z1,z2,z3,z267,z6]),(0,[z0,z1,z2,z4,z935,z6])],[(0,[z0,z1,z2,z4,z936,z6]),(0,[z0,z1,z2,z3,z4,z116]),(0,[z0,z1,z2,z4,z7,z937]),(0,[z69,z0,z1,z4,z268,z6]),(0,[z0,z2,z4,z7,z523,z80]),(0,[z938,z0,z1,z2,z4,z6])],[(0,[z0,z2,z4,z7,z939,z6]),(0,[z940,z0,z2,z4,z7,z6]),(0,[z0,z2,z4,z941,z7,z6]),(0,[z215,z1,z168,z4,z7,z47])]],
   [[(0,[z942,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z943,z6]),(0,[z352,z1,z2,z3,z4,z6])],[(0,[z97,z99,z2,z4,z7,z116]),(0,[z0,z1,z2,z944,z4,z6]),(0,[z0,z1,z4,z945,z7,z6]),(0,[z0,z1,z946,z4,z7,z6]),(0,[z947,z1,z2,z4,z7,z6])],[(0,[z0,z450,z1,z4,z7,z45]),(0,[z0,z1,z2,z3,z4,z130]),(0,[z0,z157,z2,z4,z182,z102]),(0,[z0,z588,z2,z4,z61,z6]),(0,[z0,z450,z124,z4,z7,z6]),(0,[z243,z2,z4,z179,z7,z6]),(0,[z0,z1,z66,z4,z131,z6]),(0,[z81,z0,z1,z2,z3,z6]),(0,[z139,z352,z1,z2,z7,z140]),(0,[z0,z1,z2,z4,z7,z948])],[(0,[z0,z949,z2,z4,z7,z6]),(0,[z52,z0,z1,z216,z3,z6]),(0,[z52,z0,z1,z2,z3,z6])],[(0,[z0,z1,z2,z4,z950,z6]),(0,[z0,z1,z2,z787,z7,z6]),(0,[z145,z0,z1,z91,z4,z6])],[(1,[z1,z2,z827,z7,z6]),(0,[z0,z1,z4,z951,z7,z6]),(0,[z230,z1,z2,z3,z4,z45]),(0,[z316,z1,z2,z4,z7,z5]),(0,[z0,z243,z2,z4,z234,z7])],[(0,[z52,z0,z2,z4,z185,z6]),(0,[z0,z2,z4,z7,z781,z6])],[(0,[z0,z2,z4,z185,z7,z6]),(0,[z0,z1,z2,z4,z6,z952]),(0,[z0,z1,z194,z787,z7,z6]),(1,[z0,z1,z4,z733,z6]),(0,[z0,z2,z214,z4,z7,z201])]],
   [[(0,[z0,z1,z2,z4,z7,z953]),(0,[z0,z1,z121,z4,z369,z6]),(0,[z63,z0,z2,z4,z7,z162]),(0,[z0,z1,z2,z4,z7,z24]),(0,[z0,z1,z2,z508,z4,z234]),(0,[z0,z1,z194,z3,z195,z6]),(0,[z0,z1,z2,z4,z954,z6]),(0,[z0,z2,z4,z148,z6,z37])],[(0,[z92,z1,z2,z4,z100,z6]),(0,[z955,z1,z2,z4,z7,z6]),(0,[z956,z0,z2,z4,z7,z6])],[(0,[z0,z2,z36,z391,z7,z6]),(0,[z142,z957,z2,z4,z7,z6]),(0,[z0,z958,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z959,z6]),(0,[z0,z73,z2,z36,z7,z24]),(0,[z0,z1,z2,z440,z4,z6]),(0,[z0,z1,z2,z150,z7,z948]),(0,[z0,z1,z2,z150,z291,z188])],[(0,[z28,z1,z2,z4,z7,z262]),(0,[z0,z1,z2,z4,z960,z6]),(0,[z0,z1,z961,z4,z7,z6]),(0,[z0,z138,z1,z4,z7,z782]),(0,[z805,z1,z2,z4,z7,z6])],[(0,[z10,z957,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z341,z6]),(0,[z962,z1,z2,z4,z7,z6]),(0,[z81,z0,z1,z49,z7,z6]),(0,[z0,z1,z2,z4,z7,z963])],[(0,[z0,z1,z2,z4,z42,z98]),(0,[z0,z2,z3,z4,z185,z6]),(0,[z0,z118,z4,z7,z591,z6]),(0,[z357,z183,z1,z2,z4,z7]),(0,[z1,z2,z4,z7,z6,z964])],[(0,[z0,z1,z2,z4,z965,z6]),(0,[z0,z1,z2,z966,z4,z6]),(0,[z0,z1,z2,z4,z7,z967]),(0,[z968,z0,z1,z2,z4,z7]),(0,[z0,z1,z4,z733,z171,z6])],[(0,[z0,z73,z2,z36,z490,z6]),(0,[z583,z52,z0,z1,z2,z6]),(0,[z52,z1,z2,z4,z57,z6])]],
   [[(0,[z67,z0,z1,z4,z341,z6]),(0,[z0,z166,z2,z4,z61,z6]),(0,[z0,z1,z2,z4,z969,z6]),(0,[z352,z1,z2,z4,z7,z94]),(0,[z48,z0,z1,z3,z49,z6]),(0,[z352,z1,z168,z2,z4,z7])],[(0,[z52,z0,z1,z2,z391,z6]),(0,[z0,z1,z2,z4,z970,z6]),(0,[z52,z0,z1,z2,z4,z162]),(0,[z971,z1,z2,z4,z7,z6]),(0,[z357,z1,z4,z7,z171,z6]),(0,[z220,z0,z1,z216,z4,z6]),(0,[z0,z2,z3,z4,z972,z6])],[(0,[z0,z973,z1,z2,z4,z6])],[(0,[z0,z408,z2,z4,z182,z6]),(0,[z0,z1,z2,z4,z974,z6]),(0,[z0,z338,z2,z4,z7,z80]),(0,[z52,z0,z1,z2,z449,z6]),(0,[z1,z2,z4,z975,z7,z6]),(0,[z0,z1,z2,z4,z6,z976])],[(0,[z1,z2,z4,z7,z462,z45]),(0,[z0,z1,z2,z4,z7,z977]),(0,[z0,z1,z978,z4,z7,z6]),(0,[z0,z979,z2,z4,z7,z6]),(0,[z0,z138,z213,z4,z7,z113])],[(0,[z28,z470,z1,z4,z7,z6])],[(0,[z0,z1,z2,z980,z4,z6]),(0,[z0,z450,z1,z4,z7,z5]),(0,[z0,z46,z124,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z981]),(0,[z1,z2,z4,z7,z6,z982]),(0,[z0,z983,z2,z4,z7,z6]),(0,[z0,z984,z2,z4,z7,z6]),(0,[z0,z1,z168,z3,z4,z47]),(0,[z0,z2,z214,z4,z7,z93])],[(0,[z0,z1,z2,z4,z985,z6]),(0,[z0,z46,z779,z4,z7,z6]),(0,[z0,z1,z986,z4,z7,z6]),(0,[z63,z0,z2,z3,z13,z6]),(0,[z399,z560,z1,z2,z4,z6]),(0,[z52,z541,z1,z2,z4,z6])]],
   [[(0,[z0,z118,z64,z3,z4,z6]),(0,[z0,z1,z987,z4,z7,z6])],[(0,[z0,z1,z2,z4,z988,z6])],[(0,[z0,z1,z2,z4,z7,z116]),(0,[z0,z1,z2,z4,z7,z989]),(0,[z0,z1,z2,z990,z4,z6]),(0,[z0,z1,z2,z4,z991,z6]),(0,[z0,z992,z1,z4,z7,z6]),(0,[z44,z1,z2,z68,z76,z6]),(0,[z117,z1,z2,z4,z293,z6]),(0,[z0,z1,z2,z4,z993,z6]),(0,[z1,z2,z4,z7,z994,z6])],[(0,[z0,z480,z2,z4,z182,z6]),(0,[z48,z0,z212,z49,z7,z6]),(0,[z920,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z7,z948])],[(0,[z651,z1,z2,z4,z70,z6]),(0,[z0,z1,z995,z2,z4,z6]),(0,[z0,z157,z2,z4,z182,z6]),(0,[z0,z1,z2,z3,z678,z6]),(0,[z0,z213,z2,z3,z4,z6]),(0,[z52,z0,z1,z921,z4,z6])],[(0,[z0,z1,z2,z996,z7,z6]),(0,[z0,z1,z2,z997,z7,z6]),(0,[z0,z1,z2,z4,z998,z6]),(0,[z999,z0,z1,z2,z4,z6])],[(0,[z0,z1,z4,z1000,z7,z6]),(0,[z52,z0,z1,z2,z600,z6]),(0,[z0,z1001,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z1002]),(0,[z0,z1,z2,z4,z7,z1003]),(0,[z0,z517,z2,z4,z7,z80]),(0,[z0,z450,z1,z4,z1004,z6]),(0,[z357,z243,z2,z4,z7,z6]),(0,[z0,z2,z508,z4,z212,z6]),(0,[z0,z213,z2,z4,z104,z6]),(0,[z52,z0,z1,z2,z482,z6]),(0,[z0,z1,z3,z4,z1005,z6])],[(0,[z67,z1,z4,z409,z7,z6]),(0,[z31,z205,z2,z32,z7,z6]),(0,[z0,z1,z2,z4,z7,z1006]),(0,[z0,z670,z1,z4,z103,z6]),(0,[z92,z1,z2,z318,z4,z6])]],
   [[(0,[z0,z1,z2,z4,z7,z1007]),(0,[z0,z1,z1008,z2,z4,z6]),(0,[z0,z1,z2,z4,z7,z1009]),(0,[z0,z1,z4,z268,z182,z6]),(0,[z0,z1,z2,z1010,z4,z6]),(0,[z0,z1,z2,z4,z1011,z6]),(0,[z0,z73,z2,z758,z7,z6]),(0,[z301,z0,z2,z4,z182,z6]),(0,[z0,z1,z194,z195,z7,z6]),(0,[z0,z1,z216,z3,z4,z6]),(0,[z0,z2,z3,z4,z148,z6])],[(0,[z230,z1,z2,z4,z7,z45]),(0,[z0,z1,z2,z4,z184,z552]),(0,[z52,z0,z2,z4,z212,z6]),(0,[z52,z0,z183,z1,z2,z4]),(0,[z0,z1,z2,z152,z711,z6])],[(0,[z0,z450,z1,z3,z4,z6]),(0,[z1,z2,z4,z7,z1012,z6]),(0,[z0,z1,z4,z7,z6,z782]),(0,[z52,z0,z1,z2,z326,z6]),(0,[z1013,z1,z2,z4,z7,z6])],[(0,[z142,z10,z2,z3,z4,z6]),(0,[z0,z1014,z1,z2,z4,z6]),(0,[z52,z0,z1,z2,z698,z6]),(0,[z48,z0,z1,z49,z7,z6])],[(0,[z0,z1,z1015,z4,z7,z6]),(0,[z1016,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z131,z6]),(0,[z0,z1,z66,z216,z4,z6])],[(0,[z52,z0,z1,z2,z4,z218]),(0,[z139,z0,z124,z2,z4,z7])],[(0,[z0,z1,z2,z4,z1017,z6]),(0,[z0,z1,z2,z4,z7,z1018]),(0,[z0,z183,z1,z2,z91,z4])],[(0,[z0,z1,z2,z1019,z4,z6]),(0,[z97,z500,z2,z4,z7,z6]),(0,[z314,z0,z1,z4,z171,z6])]],
   [[(0,[z0,z957,z2,z4,z7,z6]),(0,[z31,z1,z369,z32,z7,z6]),(0,[z0,z2,z3,z4,z212,z6]),(0,[z0,z1020,z2,z4,z7,z6]),(0,[z0,z1,z2,z7,z188,z948])],[(0,[z31,z426,z1,z32,z7,z6]),(0,[z0,z1,z2,z4,z1021,z6])],[(0,[z957,z99,z2,z4,z7,z6]),(0,[z0,z60,z2,z4,z522,z6])],[(0,[z1022,z0,z2,z4,z7,z6]),(0,[z520,z0,z2,z4,z7,z94]),(0,[z0,z1,z2,z1023,z4,z6])],[(0,[z0,z1,z2,z4,z1024,z6]),(0,[z0,z305,z2,z4,z61,z6]),(0,[z0,z243,z183,z2,z4,z7])],[(0,[z205,z0,z2,z4,z86,z7]),(0,[z357,z1,z2,z4,z234,z7]),(0,[z0,z1,z2,z4,z7,z784])],[(0,[z205,z0,z2,z3,z4,z6]),(0,[z1025,z1,z2,z4,z7,z6]),(0,[z0,z25,z2,z4,z444,z80]),(0,[z0,z124,z2,z4,z7,z47]),(0,[z0,z1,z2,z3,z711,z6])],[(0,[z0,z1,z2,z4,z7,z1026]),(0,[z0,z1,z2,z4,z1027,z7]),(0,[z0,z1,z1028,z4,z7,z6]),(0,[z1029,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1030,z6]),(0,[z0,z1,z2,z4,z6,z1031]),(0,[z0,z1,z2,z3,z4,z24]),(0,[z52,z0,z1,z2,z4,z186]),(0,[z0,z450,z36,z4,z7,z6]),(0,[z1,z2,z4,z7,z1032,z6])]],
   [[(0,[z0,z1,z2,z4,z7,z1033]),(0,[z0,z1,z2,z4,z1034,z6]),(0,[z0,z1,z2,z3,z150,z188])],[(0,[z0,z1,z2,z4,z1035,z7]),(0,[z0,z1,z2,z4,z74,z6]),(0,[z0,z1,z808,z4,z7,z6]),(0,[z0,z1,z2,z4,z870,z6])],[(0,[z1036,z0,z1,z2,z4,z6]),(0,[z0,z1,z1037,z4,z7,z6]),(0,[z1038,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z3,z4,z234]),(0,[z52,z0,z1,z2,z612,z6])],[(0,[z0,z1,z2,z4,z7,z730]),(0,[z1039,z1,z2,z4,z7,z6]),(0,[z0,z1,z4,z7,z47,z400]),(0,[z0,z73,z2,z36,z74,z6]),(0,[z0,z1,z2,z4,z733,z6]),(0,[z52,z0,z1,z2,z4,z802]),(0,[z0,z1,z2,z3,z4,z963]),(0,[z0,z2,z214,z4,z184,z6])],[(0,[z0,z1,z2,z4,z7,z1040]),(0,[z0,z118,z64,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z1041]),(0,[z52,z0,z73,z2,z36,z6]),(0,[z0,z1,z2,z4,z1042,z6]),(0,[z0,z1,z2,z3,z343,z6]),(0,[z138,z1,z2,z4,z7,z57]),(0,[z0,z1,z2,z4,z1043,z6]),(0,[z52,z1016,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1044,z6]),(0,[z1045,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z1046,z7,z6]),(0,[z0,z1,z2,z4,z7,z1047]),(0,[z222,z38,z1,z2,z4,z7]),(0,[z205,z0,z2,z121,z4,z6]),(0,[z117,z1,z2,z4,z70,z6]),(0,[z0,z1,z2,z1048,z4,z6])],[(0,[z0,z450,z1,z4,z7,z162]),(0,[z0,z1,z1049,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z1050]),(0,[z0,z1,z2,z4,z7,z1051])]],
   [[(0,[z426,z0,z1,z4,z7,z6]),(0,[z0,z1,z1052,z2,z4,z6]),(0,[z0,z1,z2,z4,z1053,z7]),(0,[z1054,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z91,z4,z6]),(0,[z1,z168,z4,z7,z47,z57]),(0,[z0,z1055,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z1056,z6])],[(0,[z0,z1,z2,z4,z7,z98]),(0,[z0,z1,z2,z4,z7,z1057]),(0,[z0,z1,z2,z4,z7,z1058]),(0,[z0,z118,z4,z7,z47,z80]),(0,[z0,z1,z2,z4,z444,z6]),(0,[z139,z0,z1,z2,z7,z531]),(0,[z52,z0,z138,z1,z4,z113]),(0,[z1,z168,z2,z4,z7,z57]),(0,[z220,z0,z1,z2,z4,z431]),(0,[z52,z352,z1,z2,z4,z6]),(0,[z1,z2,z4,z1059,z7,z6])],[(0,[z0,z1,z2,z4,z6,z1060]),(0,[z0,z1,z236,z4,z7,z47])],[(0,[z0,z1,z2,z4,z1061,z6]),(1,[z1,z2,z4,z806,z6]),(0,[z0,z1,z2,z4,z7,z1062]),(0,[z387,z0,z1,z216,z4,z6]),(0,[z52,z1063,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z6,z109])],[(0,[z0,z118,z607,z4,z7,z6]),(0,[z48,z0,z243,z49,z7,z6]),(0,[z0,z1,z273,z4,z171,z6])],[(0,[z0,z1,z2,z4,z7,z1064]),(0,[z0,z1,z1065,z4,z7,z6]),(0,[z0,z1,z2,z1066,z4,z6]),(0,[z0,z450,z1,z4,z7,z6]),(0,[z0,z1,z787,z49,z7,z6]),(0,[z1,z2,z4,z234,z179,z7])],[(0,[z142,z10,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z1067]),(0,[z1,z2,z827,z32,z7,z6]),(0,[z31,z1,z2,z3,z32,z6]),(0,[z0,z1,z2,z4,z1068,z6]),(0,[z52,z0,z1,z880,z4,z6]),(0,[z0,z1,z2,z3,z152,z6])]],
   [[(0,[z0,z1,z2,z1069,z4,z6]),(0,[z0,z1,z2,z4,z1070,z6]),(0,[z0,z1,z2,z1071,z4,z6])],[(0,[z0,z1,z2,z4,z7,z1072]),(0,[z1073,z1,z2,z4,z7,z6]),(0,[z0,z1074,z2,z4,z7,z6])],[(0,[z1075,z0,z2,z4,z7,z6]),(0,[z0,z1,z4,z7,z782,z113])],[(0,[z0,z1,z2,z4,z7,z262]),(0,[z0,z1,z2,z4,z1076,z6]),(0,[z1077,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z1078,z4,z6]),(0,[z0,z1,z2,z4,z7,z1079]),(0,[z0,z1,z2,z4,z6,z1080]),(0,[z0,z2,z36,z4,z7,z24])],[(0,[z97,z957,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z1081]),(0,[z0,z1,z2,z4,z1082,z6]),(0,[z0,z1,z2,z4,z1083,z6])],[(0,[z0,z1,z3,z4,z268,z6]),(0,[z560,z1,z2,z4,z70,z6]),(0,[z0,z2,z4,z7,z972,z6])],[(0,[z142,z2,z4,z663,z7,z6]),(0,[z0,z1,z2,z4,z1084,z6]),(0,[z0,z1,z2,z4,z1085,z6]),(0,[z52,z0,z1,z2,z4,z24]),(0,[z0,z1,z3,z4,z79,z6]),(0,[z0,z1,z2,z1086,z4,z6]),(0,[z0,z138,z1,z4,z104,z113]),(0,[z0,z325,z2,z3,z4,z6])],[(0,[z0,z801,z2,z4,z7,z6]),(0,[z31,z1,z2,z121,z32,z6]),(0,[z0,z1,z3,z4,z369,z6]),(0,[z0,z1,z128,z4,z171,z6]),(0,[z1063,z1,z2,z4,z7,z6]),(0,[z0,z480,z2,z78,z4,z6]),(0,[z1087,z0,z1,z4,z7,z6])]],
   [[(0,[z1088,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z1089,z4,z6]),(0,[z0,z1,z2,z1090,z4,z6])],[(0,[z222,z352,z1,z2,z4,z7]),(0,[z0,z1,z2,z4,z1091,z6]),(0,[z0,z1,z2,z16,z4,z93]),(0,[z1013,z1,z2,z3,z4,z6]),(0,[z541,z1,z2,z3,z4,z6]),(0,[z0,z2,z214,z3,z4,z6])],[(0,[z205,z0,z2,z4,z7,z6]),(0,[z1,z2,z68,z827,z7,z6]),(0,[z0,z1,z908,z4,z7,z6]),(0,[z52,z0,z25,z2,z4,z80]),(0,[z0,z213,z2,z4,z258,z6]),(0,[z362,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z184,z201])],[(0,[z1,z2,z68,z346,z7,z6]),(0,[z69,z0,z1,z216,z4,z6]),(0,[z117,z0,z1,z4,z268,z6]),(0,[z1092,z0,z1,z2,z4,z6]),(0,[z357,z2,z4,z212,z7,z6]),(0,[z0,z1093,z2,z4,z7,z6]),(0,[z52,z0,z1,z168,z4,z47]),(0,[z52,z0,z1,z789,z4,z6]),(0,[z52,z0,z1,z987,z4,z6])],[(0,[z1094,z0,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z1095,z6])],[(0,[z52,z205,z0,z2,z4,z6]),(0,[z0,z1,z2,z4,z1096,z6]),(0,[z52,z235,z0,z1,z4,z6])],[(0,[z0,z1,z2,z4,z7,z1097]),(0,[z0,z1,z195,z136,z7,z6])],[]],
   [[(0,[z0,z1,z1098,z4,z7,z6]),(0,[z52,z0,z46,z407,z4,z6]),(0,[z0,z1,z2,z4,z490,z6]),(0,[z0,z1,z2,z4,z1099,z6]),(0,[z634,z0,z2,z4,z105,z6]),(0,[z0,z1,z2,z7,z948,z140])],[(0,[z0,z1100,z2,z4,z7,z6]),(0,[z1101,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z1102,z6]),(0,[z0,z2,z384,z4,z182,z6]),(0,[z0,z2,z4,z7,z26,z80])],[(0,[z52,z0,z1,z2,z101,z6]),(0,[z0,z1,z2,z1103,z4,z6]),(0,[z0,z1,z2,z4,z7,z1104])],[(0,[z0,z1,z1105,z4,z7,z6]),(0,[z222,z1,z2,z4,z180,z7]),(0,[z0,z2,z407,z4,z7,z162]),(1,[z0,z2,z758,z7,z6]),(0,[z52,z357,z1,z2,z4,z6]),(0,[z0,z1,z447,z216,z4,z6])],[(0,[z0,z1,z2,z4,z7,z1106]),(0,[z52,z0,z1,z2,z133,z6])],[(0,[z0,z2,z36,z4,z7,z116]),(0,[z0,z1107,z2,z4,z7,z6]),(0,[z117,z0,z1,z216,z4,z6]),(0,[z0,z1,z2,z4,z1108,z6]),(0,[z0,z1,z216,z4,z6,z93])],[(0,[z0,z1,z2,z4,z7,z1109]),(0,[z0,z1,z2,z4,z7,z1110]),(0,[z0,z1,z4,z159,z841,z6])],[(0,[z1,z2,z4,z179,z7,z6]),(0,[z0,z1,z2,z4,z7,z1111]),(0,[z0,z1,z2,z7,z6,z1112]),(0,[z0,z1,z2,z4,z7,z1113]),(0,[z0,z1,z2,z3,z6,z204])]],
   [[(0,[z52,z0,z1,z2,z4,z116]),(0,[z0,z1,z2,z4,z1114,z6]),(0,[z0,z1,z2,z3,z433,z6]),(0,[z362,z0,z2,z150,z7,z188])],[(0,[z0,z1,z2,z4,z1115,z6]),(0,[z145,z0,z1,z4,z310,z6]),(0,[z703,z52,z0,z1,z2,z6]),(0,[z0,z1,z2,z384,z4,z93])],[(0,[z0,z1116,z2,z4,z7,z6]),(0,[z0,z1,z194,z195,z153,z6]),(0,[z52,z0,z1,z216,z154,z6]),(0,[z52,z0,z1,z2,z154,z6])],[(0,[z1,z2,z4,z7,z57,z6]),(0,[z0,z124,z2,z4,z7,z5]),(1,[z0,z2,z4,z26,z80]),(0,[z0,z1,z2,z4,z291,z6])],[(0,[z28,z1,z748,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z1117]),(0,[z52,z0,z1,z2,z4,z130]),(0,[z1,z2,z4,z7,z1118,z6]),(0,[z52,z0,z1,z2,z4,z1002]),(0,[z52,z0,z2,z4,z148,z6])],[(0,[z0,z2,z4,z7,z6,z1119]),(0,[z0,z1,z2,z4,z7,z1120]),(0,[z0,z1,z2,z7,z6,z948])],[(0,[z28,z1,z165,z4,z7,z6]),(0,[z426,z0,z4,z185,z7,z6]),(0,[z426,z0,z1,z4,z86,z7]),(0,[z0,z2,z4,z7,z6,z1121]),(0,[z1122,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z7,z1123]),(0,[z0,z1,z4,z1124,z7,z6]),(1,[z0,z2,z4,z182,z130])],[(0,[z957,z1,z2,z4,z7,z6]),(0,[z28,z0,z1,z4,z341,z6]),(0,[z426,z0,z1,z3,z4,z6]),(0,[z0,z1,z279,z4,z171,z6]),(0,[z0,z46,z407,z4,z20,z6]),(0,[z1125,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z2,z534,z6]),(0,[z1126,z1,z2,z4,z7,z6]),(0,[z0,z1,z4,z103,z733,z6]),(0,[z52,z0,z1,z892,z4,z6]),(0,[z1054,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z4,z1127,z6]),(0,[z44,z1,z2,z3,z68,z6]),(0,[z628,z0,z1,z4,z171,z6]),(0,[z0,z138,z1,z4,z7,z113])],[(0,[z0,z1,z2,z3,z4,z98]),(0,[z0,z1,z216,z4,z6,z237])],[(0,[z0,z1128,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1129,z6]),(0,[z0,z1,z4,z7,z6,z1130]),(0,[z0,z1,z2,z4,z7,z1131]),(0,[z0,z325,z2,z4,z7,z6]),(0,[z0,z1132,z2,z4,z7,z6]),(0,[z0,z1,z128,z4,z733,z6])],[(0,[z0,z1,z2,z4,z210,z116]),(0,[z38,z1,z2,z4,z7,z45]),(0,[z0,z1,z2,z4,z1133,z6]),(0,[z0,z1134,z1,z2,z4,z6]),(0,[z12,z1,z2,z4,z293,z6]),(0,[z0,z325,z2,z151,z4,z93])],[(0,[z97,z99,z2,z4,z7,z98]),(0,[z0,z1,z2,z3,z4,z86]),(0,[z1,z2,z4,z7,z1135,z6]),(0,[z0,z1,z2,z4,z1136,z6]),(0,[z560,z0,z1,z216,z4,z6]),(0,[z0,z1,z2,z7,z711,z6])],[(0,[z0,z1,z4,z7,z1137,z6]),(0,[z541,z1,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z1138,z6]),(0,[z0,z2,z214,z4,z7,z6]),(0,[z0,z332,z2,z4,z61,z6]),(0,[z0,z1,z2,z1139,z4,z7])],[(0,[z0,z1140,z2,z4,z7,z6]),(0,[z28,z385,z1,z4,z7,z6]),(0,[z362,z0,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z1141,z6])],[(0,[z0,z1,z2,z4,z7,z1142]),(0,[z426,z0,z1,z121,z4,z6]),(0,[z63,z0,z2,z14,z13,z6]),(0,[z0,z1,z2,z4,z490,z186]),(0,[z0,z138,z124,z4,z7,z113]),(0,[z0,z1,z4,z1005,z7,z6])]],
   [[(0,[z0,z1,z2,z4,z1143,z6]),(0,[z0,z2,z4,z1144,z7,z6]),(0,[z0,z2,z758,z13,z7,z6]),(0,[z52,z737,z1,z2,z4,z6])],[(0,[z0,z1,z4,z1145,z7,z6]),(0,[z0,z1,z2,z4,z1146,z6]),(0,[z38,z0,z1,z4,z369,z7]),(0,[z0,z1,z473,z4,z103,z6]),(0,[z132,z1,z2,z4,z7,z45]),(0,[z2,z4,z212,z179,z7,z6]),(0,[z0,z1147,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z42,z6]),(0,[z0,z1,z2,z3,z4,z262]),(0,[z0,z1,z4,z7,z6,z1148]),(0,[z0,z157,z447,z2,z4,z6])],[(0,[z0,z4,z185,z369,z7,z6]),(0,[z0,z2,z4,z7,z1149,z6]),(0,[z0,z118,z124,z4,z7,z6]),(0,[z52,z0,z1,z961,z4,z6]),(0,[z52,z0,z1,z809,z4,z6])],[(0,[z0,z1,z2,z121,z4,z86]),(0,[z0,z46,z407,z3,z4,z6]),(0,[z0,z118,z779,z4,z7,z6]),(0,[z1150,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z1151,z6]),(0,[z69,z1,z2,z4,z806,z6]),(0,[z1152,z1,z2,z4,z7,z6]),(0,[z0,z2,z91,z4,z212,z6])],[(0,[z0,z1,z2,z4,z7,z793]),(0,[z0,z1,z2,z4,z1153,z6]),(0,[z0,z1,z2,z4,z20,z6]),(0,[z0,z25,z4,z7,z79,z80]),(0,[z1087,z0,z1,z3,z4,z6])],[(0,[z0,z1,z4,z268,z7,z6]),(0,[z0,z25,z2,z3,z4,z80])]],
   [[(0,[z0,z1,z2,z4,z1154,z6]),(0,[z0,z1,z2,z4,z7,z1155]),(0,[z1,z2,z4,z806,z100,z6]),(0,[z0,z1,z2,z4,z1156,z6]),(0,[z0,z1,z2,z4,z1157,z6]),(0,[z0,z450,z25,z4,z7,z80]),(0,[z0,z1,z2,z418,z4,z93]),(0,[z0,z2,z4,z7,z1158,z6])],[(1,[z957,z2,z4,z7,z6]),(0,[z1159,z0,z1,z2,z4,z6]),(0,[z0,z2,z4,z1160,z7,z6]),(0,[z0,z1,z2,z4,z7,z1161]),(0,[z1162,z0,z1,z4,z159,z6]),(0,[z0,z1,z2,z4,z711,z6])],[(0,[z426,z38,z0,z1,z4,z7]),(0,[z0,z1,z1163,z4,z7,z6]),(0,[z1164,z0,z1,z2,z4,z6]),(0,[z0,z138,z1,z4,z258,z113]),(0,[z52,z0,z1,z2,z4,z1041]),(0,[z761,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z7,z1165]),(0,[z0,z1,z2,z4,z1166,z6]),(1,[z0,z779,z4,z7,z6]),(0,[z0,z1,z2,z4,z1167,z6]),(0,[z1,z2,z3,z4,z724,z6]),(0,[z1094,z0,z2,z3,z4,z6])],[(0,[z0,z2,z4,z86,z185,z7]),(0,[z0,z1,z2,z4,z1168,z6])],[(0,[z0,z1,z66,z4,z7,z6]),(0,[z0,z1,z128,z216,z4,z6]),(0,[z0,z1169,z2,z4,z7,z6]),(0,[z71,z0,z1,z66,z4,z6])],[(0,[z0,z1,z2,z4,z1170,z6]),(0,[z69,z1,z2,z4,z27,z6])],[(0,[z0,z1,z2,z4,z1171,z6]),(0,[z1172,z0,z1,z2,z7,z6]),(0,[z0,z1,z2,z4,z1173,z6]),(0,[z0,z1,z2,z4,z7,z1174]),(0,[z0,z377,z2,z4,z7,z80]),(0,[z0,z1,z2,z4,z1004,z6]),(0,[z352,z138,z1,z2,z4,z7]),(0,[z122,z0,z305,z2,z4,z6]),(0,[z0,z2,z151,z214,z4,z93])]],
   [[(0,[z52,z0,z1,z840,z4,z6]),(0,[z139,z0,z1,z2,z3,z140]),(0,[z139,z0,z2,z4,z7,z148])],[(0,[z0,z1,z2,z4,z1175,z6]),(0,[z0,z1,z2,z4,z1176,z6]),(0,[z1177,z0,z2,z4,z7,z6]),(0,[z1162,z0,z1,z4,z7,z6]),(0,[z0,z1,z2,z3,z682,z6]),(0,[z0,z1,z1178,z4,z7,z6]),(0,[z0,z2,z36,z758,z7,z6]),(1,[z0,z2,z4,z7,z781]),(0,[z0,z1,z2,z3,z414,z6])],[(0,[z0,z1179,z2,z4,z7,z6]),(0,[z0,z1,z2,z4,z86,z7]),(0,[z0,z1180,z2,z4,z7,z6]),(0,[z0,z1,z4,z7,z79,z6]),(0,[z0,z1,z2,z1181,z4,z6]),(0,[z0,z2,z150,z4,z7,z148])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z1,z29,z4,z535,z7,z6]),(0,[z52,z0,z1,z2,z4,z86]),(0,[z222,z1,z2,z4,z7,z355]),(0,[z0,z124,z2,z4,z7,z113])],[(0,[z63,z0,z2,z497,z7,z6]),(0,[z0,z1,z2,z4,z7,z1182]),(1,[z1,z2,z4,z7,z730]),(0,[z0,z1,z2,z4,z1183,z7]),(0,[z1184,z1,z2,z4,z7,z6])],[(0,[z0,z1,z2,z4,z7,z1185]),(0,[z1,z2,z4,z7,z730,z45]),(0,[z0,z1,z2,z4,z7,z102]),(0,[z1,z2,z4,z7,z94,z57]),(0,[z145,z0,z1,z4,z103,z6]),(0,[z0,z1,z2,z4,z104,z6]),(0,[z52,z0,z1,z66,z3,z6]),(0,[z0,z894,z2,z4,z7,z6]),(0,[z0,z1,z2,z151,z4,z784])],[(0,[z0,z1,z2,z1186,z4,z6]),(0,[z0,z253,z2,z4,z182,z6]),(0,[z0,z60,z2,z4,z763,z6]),(0,[z35,z52,z0,z2,z4,z94])],[(0,[z31,z38,z1,z2,z32,z7]),(0,[z0,z1187,z2,z4,z7,z6]),(0,[z48,z0,z1,z234,z49,z7]),(0,[z0,z1,z2,z3,z270,z6])]],
   [[(0,[z0,z1,z2,z4,z7,z1188]),(0,[z0,z1,z2,z4,z1189,z6]),(0,[z44,z1,z2,z827,z7,z6]),(0,[z63,z0,z2,z4,z7,z24]),(0,[z0,z1,z2,z4,z7,z1190]),(0,[z0,z1,z2,z4,z6,z1191])],[(0,[z0,z46,z407,z4,z7,z162]),(0,[z0,z1,z2,z758,z7,z6]),(0,[z0,z1,z2,z4,z7,z1192]),(0,[z0,z1,z2,z4,z6,z1193])],[(0,[z0,z1,z2,z4,z1194,z6]),(0,[z222,z426,z1,z4,z7,z6]),(0,[z0,z1,z2,z1195,z4,z7]),(0,[z1196,z1,z2,z4,z7,z6]),(0,[z52,z0,z1,z1197,z4,z6])],[(0,[z0,z1,z2,z4,z210,z98]),(0,[z0,z1,z2,z4,z1198,z6]),(0,[z0,z1,z2,z4,z1199,z6]),(0,[z362,z0,z2,z4,z6,z37])],[(0,[z0,z1,z2,z4,z7,z1200]),(0,[z31,z426,z1,z4,z7,z6]),(0,[z205,z0,z4,z369,z7,z6]),(0,[z0,z275,z2,z4,z7,z80]),(0,[z1,z2,z508,z4,z179,z6]),(0,[z52,z0,z918,z2,z4,z6])],[(0,[z28,z1,z165,z3,z4,z6]),(0,[z0,z1,z1197,z4,z7,z6])],[(0,[z0,z1,z2,z4,z1201,z6]),(0,[z52,z230,z1,z2,z4,z45]),(0,[z0,z1,z2,z1202,z4,z6]),(0,[z492,z0,z1,z2,z4,z158])],[(0,[z0,z1,z2,z4,z1203,z6]),(0,[z0,z138,z1,z3,z4,z113]),(0,[z139,z0,z1,z2,z7,z948])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 528) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 528).take 527) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1055).take 182) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1237)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [528, 527, 182] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 108).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 108).take 110).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 218).take 38).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [108, 110, 38] = true :=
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

end PEqualNP.Outside.L_meta_87937

theorem PEqualNP.Outside.L_meta_87937 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264008 * 2 ^ 32 + 3940608000) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3940608000) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87937.solve