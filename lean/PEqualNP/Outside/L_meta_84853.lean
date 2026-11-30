import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84853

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
  Nat.testBit (3941132424 * 2 ^ 32 + 3934816392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x000c1d075419aaa8#64 ++ 0x000183a0ea833555#64 ++ 0xfe7c3f0ffc3ffffd#64 ++ 0xffcf87e1ff87ffff#64 : BitVec 256),
   (0x14a1c270a9c45550#64 ++ 0x0294384e15388aaa#64 ++ 0xffa3c3f0ffc47ffe#64 ++ 0xbff4787e1ff88fff#64 : BitVec 256),
   (0x8f42ecbb32f86662#64 ++ 0x51e85d97665f0ccc#64 ++ 0x5fc3fcff33f86663#64 ++ 0x0bf87f9fe67f0ccc#64 : BitVec 256),
   (0x49f400ddc36e8781#64 ++ 0x093e801bb86dd0f0#64 ++ 0x9dfc00ffc3ff8783#64 ++ 0xd3bf801ff87ff0f0#64 : BitVec 256),
   (0x33fb770003b77800#64 ++ 0xc67f6ee00076ef00#64 ++ 0x17ffff0003fff803#64 ++ 0xe2ffffe0007fff00#64 : BitVec 256),
   (0xe3ffbbeefc000000#64 ++ 0x3c7ff77ddf800000#64 ++ 0x1bfffffffc000004#64 ++ 0x037fffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [8, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z1 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z2 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z3 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z4 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z5 : W := mkw 0x8f4efdbf76f86662 0x51e9dfb7eedf0ccc 0x5ffffffffff86667 0x0bffffffffff0ccc

def z6 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x1bfffffffc000004 0x037fffffff800000

def z7 : W := mkw 0x00a1020000000000 0x0014204000000000 0x13a3c30000000000 0x0274786000000000

def z8 : W := mkw 0x8b422c8b12382222 0x5168459162470444 0x00403c0f00380001 0x00080781e0070000

def z9 : W := mkw 0x9fe3eefbbbfc7772 0x53fc7ddf777f8eee 0xffe3fffffffc7fff 0xbffc7fffffff8fff

def z10 : W := mkw 0x1c00441103fc7772 0x43800882207f8eee 0xe400000003fc7ffb 0xbc800000007f8fff

def z11 : W := mkw 0x33fb77408bb77910 0xc67f6ee81176ef22 0xb7ffff00cffff99f 0xf6ffffe019ffff33

def z12 : W := mkw 0x0c00441102f86662 0x41800882205f0ccc 0x4400000003f86663 0x08800000007f0ccc

def z13 : W := mkw 0xebffbbffff6e8781 0x3d7ff77fffedd0f0 0x9fffffffffff8787 0xd3fffffffffff0f0

def z14 : W := mkw 0xcbf6a8fff36e8781 0x197ed51ffe6dd0f0 0x9ffffcfff3ff8783 0xd3ffff9ffe7ff0f0

def z15 : W := mkw 0x33fb330001071800 0x867f66600020e300 0x13ffff0000079800 0xe27fffe00000f300

def z16 : W := mkw 0x0000000000000000 0x0000000000000000 0xfe200300fc047ffc 0xbfc400601f808fff

def z17 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0xfffffffffc047ffc 0xbfffffffff808fff

def z18 : W := mkw 0x33ff770447b7f888 0xc67feee088f6ff11 0xb7ffff00cffff99f 0xf6ffffe019ffff33

def z19 : W := mkw 0x0150000002220000 0x002a000000444000 0x005c0000003b8001 0x400b800000077000

def z20 : W := mkw 0xe35e3d8f5419aaa8 0x3c6bc7b1ea833555 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z21 : W := mkw 0xe35eb9eefc000000 0x3c6bd73ddf800000 0x085c3cfffc000004 0x010b879fff800000

def z22 : W := mkw 0x5df5c2fdebeed7d1 0x0bbeb85fbd7ddafa 0xffffc3ffffffffff 0xfffff87fffffffff

def z23 : W := mkw 0x1000440000917800 0xc200088000122f00 0x0000000000007800 0x2000000000000f00

def z24 : W := mkw 0xe3ffbfeffc19aaa8 0x3c7ff7fdff833555 0x1bfffffffc3b8005 0x437fffffff877000

def z25 : W := mkw 0x7bf762ddc3eed781 0xcf7eec5bb87ddaf0 0x9dffc0ffc3ff8783 0xd3bff81ff87ff0f0

def z26 : W := mkw 0x000c190654000000 0x00018320ca800000 0x1a7c3f0ffc000004 0x034f87e1ff800000

def z27 : W := mkw 0x1400401001c45550 0x0280080200388aaa 0xe400000003c47ffa 0xbc80000000788fff

def z28 : W := mkw 0x54b5c274e9c6d5d1 0x0a96b84e9d38daba 0xffbfc3f0ffc7fffe 0xfff7f87e1ff8ffff

def z29 : W := mkw 0x4954009d426a8681 0x092a8013a84d50d0 0x1ddc00ff03fb8603 0x43bb801fe07f70c0

def z30 : W := mkw 0x8342ecaa32b06000 0x50685d9546560c00 0x1fc3fcff33f86003 0x03f87f9fe67f0c00

def z31 : W := mkw 0x1000440003b77800 0xc20008800076ef00 0x0400000003fff803 0xe0800000007fff00

def z32 : W := mkw 0xc00488eefc000000 0x3800911ddf800000 0x080000fffc000004 0x0100001fff800000

def z33 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0x0183c0f003c00002 0x0030781e00780000

def z34 : W := mkw 0x8342a8aa30000000 0x1068551546000000 0x1bc3fcff30000000 0x03787f9fe6000000

def z35 : W := mkw 0x834eb9ae74000000 0x1069d735ce800000 0x1bfffffffc000004 0x037fffffff800000

def z36 : W := mkw 0x8f4efdbf76f9eeea 0x51e9dfb7eedf3ddd 0xffffffffffffffff 0xffffffffffffffff

def z37 : W := mkw 0xe35e398e54000000 0x3c6bc731ca800000 0x005c3c0f00000000 0x000b8781e0000000

def z38 : W := mkw 0x0342640002b06000 0x40684c8000560c00 0x17c3fc0003f86003 0x02f87f80007f0c00

def z39 : W := mkw 0x0800001102680600 0x01000002204d00c0 0x0400000003f80603 0x00800000007f00c0

def z40 : W := mkw 0x10ad1344cd059998 0x0215a26899a0b333 0xa03c0300cc07999c 0xf40780601980f333

def z41 : W := mkw 0x14addf77fdddfff8 0x0295bbeeffbbbfff 0xffffffffffffffff 0xffffffffffffffff

def z42 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0x005c3c0f003b8001 0x400b8781e0077000

def z43 : W := mkw 0x00040807540882a8 0x00008100ea811055 0xe800000ffc0007fc 0x1d000001ff8000ff

def z44 : W := mkw 0x04008070a8400550 0x0080100e150800aa 0xe80000f0fc0007fc 0x1d00001e1f8000ff

def z45 : W := mkw 0x0004000540088280 0x00008000a8011050 0x9c7c000fc03f8781 0xd38f8001f807f0f0

def z46 : W := mkw 0x235a350002332800 0xc46b46a000466500 0x005c3c00003b8001 0x400b878000077000

def z47 : W := mkw 0xfffffbffffeed7d1 0x3fffff7ffffddafa 0xffffffffffffffff 0xffffffffffffffff

def z48 : W := mkw 0x10ad1f47dd1dbbb8 0x0215a3e8fba3b777 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z49 : W := mkw 0x14a0405081c45550 0x0294080a10388aaa 0xfda000f0c3c47ffa 0xbfb4001e18788fff

def z50 : W := mkw 0x0000080310080220 0x0000010062010044 0x4800000f30000660 0x09000001e60000cc

def z51 : W := mkw 0x1400401001c45550 0x0280080200388aaa 0xfe200300ffc47ffe 0xbfc400601ff88fff

def z52 : W := mkw 0x23fb330000000000 0x047f666000000000 0x13ffff0000000000 0x027fffe000000000

def z53 : W := mkw 0x480400ddc0488781 0x0900801bb80910f0 0x880000ffc0000780 0x1100001ff80000f0

def z54 : W := mkw 0xe2bfbb66fc000000 0x3c57f76cdf800000 0x023fff00fc000004 0x0047ffe01f800000

def z55 : W := mkw 0x33f3620003a65000 0xc67e6c400074ca00 0x15ffc00003ff8003 0xc2bff800007ff000

def z56 : W := mkw 0x4954008d422a8281 0x092a8011a8455050 0x005c000f003b8001 0x400b8001e0077000

def z57 : W := mkw 0x49f000d883660501 0x093e001b106cc0a0 0x018000f003c00002 0x0030001e00780000

def z58 : W := mkw 0x9fe3eebb33fc7662 0x53fc7dd7667f8ecc 0x5fe3ffff33fc7e63 0xabfc7fffe67f8fcc

def z59 : W := mkw 0x320f7f075499faa8 0xc641efe0ea933f55 0xfe7fff0ffc3ffffd 0xffcfffe1ff87ffff

def z60 : W := mkw 0x8602ec2230906062 0x50c05d8446120c0c 0x4203fc0030006060 0x08407f8006000c0c

def z61 : W := mkw 0x0000000000000000 0x0000000000000000 0x1a200300fc000004 0x034400601f800000

def z62 : W := mkw 0x0008150000112800 0x000102a000022500 0x167c3f00003ff801 0xe2cf87e00007ff00

def z63 : W := mkw 0x10a1420001845000 0x0214284000308a00 0x17a3c30003c47802 0xa2f4786000788f00

def z64 : W := mkw 0x1401c22028805050 0x0280384405100a0a 0x6203c3003c00787c 0x2c40786007800f0f

def z65 : W := mkw 0x15f1c270abe65550 0x02be384e157ccaaa 0xffffc3f0ffffffff 0xfffff87e1fffffff

def z66 : W := mkw 0x000c110444018888 0x0001822088803111 0xa03c0300cc07999c 0xf40780601980f333

def z67 : W := mkw 0xe3f3aaeab8000000 0x3c7e755d57000000 0x1bc3fcff30000000 0x03787f9fe6000000

def z68 : W := mkw 0x040c9d77fc59aff8 0x008193aeff8b35ff 0xfe7c3ffffc3ffffd 0xffcf87ffff87ffff

def z69 : W := mkw 0x32bb770001977800 0xc6576ee00032ef00 0x023fff000007f800 0xe047ffe00000ff00

def z70 : W := mkw 0xcff6ecfff3fee7e3 0x59fedd9ffe7fdcfc 0xdffffcfff3ffe7e3 0xdbffff9ffe7ffcfc

def z71 : W := mkw 0x55f5c2fce9c45550 0x0abeb85f9d388aaa 0xffffc3ffffc47ffe 0xbffff87ffff88fff

def z72 : W := mkw 0x1ca1c671abfc7772 0x439438ce357f8eee 0xffa3c3f0fffc7fff 0xbff4787e1fff8fff

def z73 : W := mkw 0xc00c99eefc000000 0x3801933ddf800000 0x1a7c3ffffc000004 0x034f87ffff800000

def z74 : W := mkw 0xe35e3d8f5419aaa8 0x3c6bc7b1ea833555 0x005c3c0f003b8001 0x400b8781e0077000

def z75 : W := mkw 0x0940009902680600 0x01280013204d00c0 0x1dc000ff03f80603 0x03b8001fe07f00c0

def z76 : W := mkw 0x40b40044c1068181 0x081680089820d030 0x803c0000c0078180 0xd00780001800f030

def z77 : W := mkw 0x41f400ccc1068181 0x083e80199820d030 0x99fc00ffc0078180 0xd33f801ff800f030

def z78 : W := mkw 0x480400ddc0488781 0x0900801bb80910f0 0x9c7c00ffc03f8781 0xd38f801ff807f0f0

def z79 : W := mkw 0x8fe3eefbbaf86662 0x51fc7ddf775f0ccc 0x5fe3fffffff86667 0x0bfc7fffffff0ccc

def z80 : W := mkw 0x14a1c670abf77d50 0xc29438ce157eefaa 0xffa3c3f0ffffffff 0xfff4787e1fffffff

def z81 : W := mkw 0x33ff7f0757bffaa8 0xc67fefe0eaf7ff55 0xffffff0fffffffff 0xffffffe1ffffffff

def z82 : W := mkw 0xe3fbb3e8a8000000 0x3c7f767d15000000 0x13fffff000000000 0x027ffffe00000000

def z83 : W := mkw 0x23fbb360a8000000 0x047f766c15000000 0x1bfffff0fc000004 0x037ffffe1f800000

def z84 : W := mkw 0xeffffffffffee7e3 0x7dffffffffffdcfc 0xdfffffffffffe7e7 0xdbfffffffffffcfc

def z85 : W := mkw 0x0004080654000000 0x00008100ca800000 0x0800000ffc000004 0x01000001ff800000

def z86 : W := mkw 0x1400c070a9c45550 0x0280180e15388aaa 0xec0000f0ffc47ffe 0xbd80001e1ff88fff

def z87 : W := mkw 0xf3ffffeeffb77800 0xfe7ffffddff6ef00 0x1ffffffffffff807 0xe3ffffffffffff00

def z88 : W := mkw 0x60bd1344cc000000 0x2c17a26899800000 0x003c0300cc000004 0x0007806019800000

def z89 : W := mkw 0xe3ffbfeffc19aaa8 0x3c7ff7fdff833555 0xfffffffffc3ffffd 0xffffffffff87ffff

def z90 : W := mkw 0xf7fffbfefdc45550 0x3effff7fdfb88aaa 0xffffffffffc47ffe 0xbffffffffff88fff

def z91 : W := mkw 0x000004010019aaa8 0x0000008020033555 0xe4000000003ffff9 0xfc8000000007ffff

def z92 : W := mkw 0xe3f3a2e8a8000000 0x3c7e745d15000000 0x0183c0f000000000 0x0030781e00000000

def z93 : W := mkw 0x1c00441103ff7e62 0xc3800882207fefcc 0x4400000003fffe63 0xe8800000007fffcc

def z94 : W := mkw 0x8742ecaa30906062 0x50e85d9546120c0c 0x5bc3fcff30006060 0x0b787f9fe6000c0c

def z95 : W := mkw 0x60bd1b46dc000000 0x2c17a368db800000 0x1a7c3f0ffc000004 0x034f87e1ff800000

def z96 : W := mkw 0xbffbffbb33ff7e62 0xd7ff7ff7667fefcc 0x5fffffff33fffe63 0xebffffffe67fffcc

def z97 : W := mkw 0x40b40044c0000000 0x0816800898000000 0x003c0000c0000000 0x0007800018000000

def z98 : W := mkw 0x00a40055c14c8780 0x0014800ab82990f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z99 : W := mkw 0x10a1c260a9845000 0x0214384c15308a00 0x1fa3c3f0ffc47806 0xa3f4787e1ff88f00

def z100 : W := mkw 0x080c1d17577fafa9 0x010183a2eaeff5f5 0xfe7c3f0fffffffff 0xffcf87e1ffffffff

def z101 : W := mkw 0xdff7eefffbfef7f3 0x5bfefddfff7fdefe 0xffffffffffffffff 0xffffffffffffffff

def z102 : W := mkw 0x0000080210000000 0x0000010042000000 0x1a403c0f30000000 0x03480781e6000000

def z103 : W := mkw 0x5df1c2f8abe65551 0x0bbe385f157ccaaa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z104 : W := mkw 0xeffffffffef9eeea 0x7dffffffffdf3ddd 0xffffffffffffffff 0xffffffffffffffff

def z105 : W := mkw 0x10a1024089041110 0x0214204811208222 0xa0200300cc04199c 0xb404006019808333

def z106 : W := mkw 0x8f42e8ba32e04442 0x51e85d17465c0888 0x1bc3fcff33c00002 0x03787f9fe6780000

def z107 : W := mkw 0x10a1460003b77800 0xc21428c00076ef00 0x17a3c30003fff803 0xe2f47860007fff00

def z108 : W := mkw 0x14a1425089c45550 0x0294284a11388aaa 0xe4200300cfc47ffe 0xbc84006019f88fff

def z109 : W := mkw 0x00000c0310182220 0x0000018062030444 0x5e403c0f30386661 0x0bc80781e6070ccc

def z110 : W := mkw 0x8b426c8b12b86222 0x51684d9162570c44 0x17c3fc0f03f86003 0x02f87f81e07f0c00

def z111 : W := mkw 0x0342240002302000 0x4068448000460400 0x00403c0000380001 0x0008078000070000

def z112 : W := mkw 0x00a18260a8000000 0x0014304c15000000 0x1ba3c3f0fc000004 0x0374787e1f800000

def z113 : W := mkw 0xe3ffbfeffc182220 0x3c7ff7fdff830444 0x5ffffffffc386665 0x0bffffffff870ccc

def z114 : W := mkw 0x49f400cdc32e8381 0x093e8019b865d070 0x807c000fc03f8181 0xd00f8001f807f030

def z115 : W := mkw 0x30b9130001071800 0x861722600020e300 0x003c030000079800 0xe00780600000f300

def z116 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x01c3fcff03f80003 0x00387f9fe07f0000

def z117 : W := mkw 0xe3ffbfeefe332800 0xfc7ff7fddfc66500 0x1bfffffffc3b8005 0x437fffffff877000

def z118 : W := mkw 0x8c0088fbb8480772 0x1180111f770900ee 0xe80000fffc0007fc 0x1d00001fff8000ff

def z119 : W := mkw 0x01f0000003260000 0x003e00000064c000 0x15fc000003ff8003 0xc2bf8000007ff000

def z120 : W := mkw 0x04a18270a8400550 0x0094304e150800aa 0xfba3c3f0fc0007fc 0x1f74787e1f8000ff

def z121 : W := mkw 0x0400c03020c04440 0x0080180604180888 0x5f83c0f033c06662 0x0bf0781e06780ccc

def z122 : W := mkw 0xe3ffbbeeff260000 0x3c7ff77ddfe4c000 0x1fffffffffff8007 0xc3fffffffffff000

def z123 : W := mkw 0xefffbbfffc480662 0x3dfff77fff8900cc 0x5bfffffffc000664 0x0b7fffffff8000cc

def z124 : W := mkw 0x70bd1344cd071800 0xae17a26899a0e300 0x003c0300cc079804 0xe00780601980f300

def z125 : W := mkw 0x23fb330003260000 0x047f66600064c000 0x17ffff0003ff8003 0xc2ffffe0007ff000

def z126 : W := mkw 0x37f3e270abe65550 0xc6fe7c4e157ccaaa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z127 : W := mkw 0x320b770000917800 0xc6416ee000122f00 0x167fff00003ff801 0xe2cfffe00007ff00

def z128 : W := mkw 0x37fbf770abf77d50 0xc6ff7eee157eefaa 0xfffffff0ffffffff 0xfffffffe1fffffff

def z129 : W := mkw 0xcf46ecfff2f8e7e3 0x59e8dd9ffe5f1cfc 0xdfc3fcfff3f867e3 0x1bf87f9ffe7f0cfc

def z130 : W := mkw 0xa20bbb223c000000 0x3441776447800000 0x0203ff003c000004 0x00407fe007800000

def z131 : W := mkw 0x10a1025089441510 0x0214204a112882a2 0xbda003f0cfc41f9e 0xb7b4007e19f883f3

def z132 : W := mkw 0x33f3620003a65000 0xc67e6c400074ca00 0x0183c00003c00002 0x0030780000780000

def z133 : W := mkw 0x8f4afdbb36f96e6a 0x51e95fb766df2dcd 0x7fc3ffff3ff87e7f 0x2ff87fffe7ff0fcf

def z134 : W := mkw 0x8f42e0b822e04442 0x51e85c17045c0888 0x0183c0f003c00002 0x0030781e00780000

def z135 : W := mkw 0x1008550003b77800 0xc2010aa00076ef00 0x167c3f0003fff803 0xe2cf87e0007fff00

def z136 : W := mkw 0x0008150000112800 0x000102a000022500 0xfe7c3f00fc3ffffd 0xffcf87e01f87ffff

def z137 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0x1a7c3f0ffc3b8005 0x434f87e1ff877000

def z138 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0xea003f0ffc007ffc 0x3d4007e1ff800fff

def z139 : W := mkw 0x59f444ddc3ffff81 0xcb3e889bb87ffff0 0x9dfc00ffc3ffff83 0xf3bf801ff87ffff0

def z140 : W := mkw 0x8b42a8bb32680600 0x11685517664d00c0 0x1fc3fcff33f80603 0x03f87f9fe67f00c0

def z141 : W := mkw 0x0c00001100480662 0x01800002200900cc 0x4000000000000660 0x08000000000000cc

def z142 : W := mkw 0xf3fffbeefd845000 0x3e7fff7ddfb08a00 0x1fffffffffc47806 0xa3fffffffff88f00

def z143 : W := mkw 0x8c0088bb30480662 0x11801117660900cc 0x480000ff30000660 0x0900001fe60000cc

def z144 : W := mkw 0x0c00401002e04442 0x41800802005c0888 0x0000000003c00002 0x0000000000780000

def z145 : W := mkw 0x8b4e3d8f5639aaaa 0x5169c7b1eac73555 0x005c3c0f003b8001 0x400b8781e0077000

def z146 : W := mkw 0x4014000440028081 0x0802800088005010 0x001c000000038000 0x4003800000007000

def z147 : W := mkw 0x70bd1344c1079981 0x8e17a2689820f330 0x803c0300c0079980 0xf00780601800f330

def z148 : W := mkw 0x7bff77ddc3ffff81 0xcf7feefbb87ffff0 0x9fffffffc3ffff83 0xf3fffffff87ffff0

def z149 : W := mkw 0x0944009d42688680 0x01288013a84d10d0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z150 : W := mkw 0x49f000d9836e8781 0x093e001b306dd0f0 0x858000f003ff8783 0xd0b0001e007ff0f0

def z151 : W := mkw 0x0400401000c04440 0x0080080200180888 0x4400000003c06662 0x0880000000780ccc

def z152 : W := mkw 0x41f400ccc3260000 0x083e80199864c000 0x1dfc00ffc3ff8003 0xc3bf801ff87ff000

def z153 : W := mkw 0x9f42ecbb33ff7e62 0xd3e85d97667fefcc 0x5fc3fcff33fffe63 0xebf87f9fe67fffcc

def z154 : W := mkw 0x23ff3b0654000000 0x047fe760ca800000 0x1bffff0ffc000004 0x037fffe1ff800000

def z155 : W := mkw 0x33fb770103bffaa8 0xc67f6ee02077ff55 0xf7ffff0003fffffb 0xfeffffe0007fffff

def z156 : W := mkw 0xe3ff3b8e54000000 0x3c7fe771ca800000 0x13ffff0f00000000 0x027fffe1e0000000

def z157 : W := mkw 0x20b9130000000000 0x0417226000000000 0x003c030000000000 0x0007806000000000

def z158 : W := mkw 0x00040c075419aaa8 0x00008180ea833555 0xec00000ffc3ffffd 0xfd800001ff87ffff

def z159 : W := mkw 0x4950008802220001 0x092a001100444000 0x0000000000000000 0x0000000000000000

def z160 : W := mkw 0x1001420000805000 0x0200284000100a00 0x0203c30000007800 0x2040786000000f00

def z161 : W := mkw 0x14a5c275e9ccd7d0 0x0294b84ebd399afa 0xffffc3ffffffffff 0xfffff87fffffffff

def z162 : W := mkw 0xebf7a2fdeb6e8781 0x3d7ef45fbd6dd0f0 0x9dffc0ffc3ff8783 0xd3bff81ff87ff0f0

def z163 : W := mkw 0x41f582ece8000000 0x083eb05d9d000000 0x1bffc3fffc000004 0x037ff87fff800000

def z164 : W := mkw 0xc346a8eefc000000 0x3868d51ddf800000 0x1bc3fcfffc000004 0x03787f9fff800000

def z165 : W := mkw 0xf3f3e2e8aba65000 0xfe7e7c5d1574ca00 0x0183c0f003c00002 0x0030781e00780000

def z166 : W := mkw 0xb3fbff223fb77800 0xf67f7fe447f6ef00 0x17ffff003ffff807 0xe2ffffe007ffff00

def z167 : W := mkw 0xe3f3a2e8a8000000 0x3c7e745d15000000 0x1ba3c3f0fc000004 0x0374787e1f800000

def z168 : W := mkw 0xebffbbfffe680600 0x3d7ff77fffcd00c0 0x1ffffffffff80607 0x03ffffffffff00c0

def z169 : W := mkw 0x41f400ccc0000000 0x083e801998000000 0x19fc00ffc0000000 0x033f801ff8000000

def z170 : W := mkw 0x69fd13ddcf6e8781 0x2d3fa27bb9edd0f0 0x9dfc03ffcfff8787 0xd3bf807ff9fff0f0

def z171 : W := mkw 0x03426c0312b86220 0x40684d8062570c44 0x5fc3fc0f33f86663 0x0bf87f81e67f0ccc

def z172 : W := mkw 0x8b422c9b12782622 0x51684593624f04c4 0x1dc03cff03f80603 0x03b8079fe07f00c0

def z173 : W := mkw 0x37fb771003f77d50 0xc6ff6ee2007eefaa 0xf7ffff0003fffffb 0xfeffffe0007fffff

def z174 : W := mkw 0x5ca5c2fde9ccd7d1 0x0b94b85fbd399afa 0xffa3c3ffffc47ffe 0xbff4787ffff88fff

def z175 : W := mkw 0xe3ffbbeffc0882a8 0x3c7ff77dff811055 0xfbfffffffc0007fc 0x1f7fffffff8000ff

def z176 : W := mkw 0x41f400cdc0088280 0x083e8019b8011050 0x9dfc00ffc03f8781 0xd3bf801ff807f0f0

def z177 : W := mkw 0x0008150000112800 0x000102a000022500 0x02003f0000007800 0x204007e000000f00

def z178 : W := mkw 0x10a1020001041000 0x0214204000208200 0x0020030000041800 0xa004006000008300

def z179 : W := mkw 0xbff3e2b823e65442 0xd7fe7c57047cca88 0x0183c0f003c00002 0x0030781e00780000

def z180 : W := mkw 0x40040044cc000000 0x2800800899800000 0x00000000cc000004 0x0000000019800000

def z181 : W := mkw 0x0940009802600400 0x01280013004c0080 0x018000f003c00002 0x0030001e00780000

def z182 : W := mkw 0x60b1024088000000 0x2c16204811000000 0x0000000000000000 0x0000000000000000

def z183 : W := mkw 0x59f542ddc3eed781 0x0b3ea85bb87ddaf0 0x9fffc3ffc3ffff83 0xf3fff87ff87ffff0

def z184 : W := mkw 0x8f42a8bb30480662 0x11e85517660900cc 0x5bc3fcff30000660 0x0b787f9fe60000cc

def z185 : W := mkw 0x1401c23028c05450 0x0280384605180a8a 0x7f83c3f03fc07e7e 0x2ff0787e07f80fcf

def z186 : W := mkw 0x04048877fc4887f8 0x0080910eff8910ff 0xe80000fffc0007fc 0x1d00001fff8000ff

def z187 : W := mkw 0x30b9134089071910 0x861722681120e322 0xa03c0300cc07999c 0xf40780601980f333

def z188 : W := mkw 0xf7f3e2f8a9c45550 0x3efe7c5f15388aaa 0x0183c0f003c00002 0x0030781e00780000

def z189 : W := mkw 0x4804008d40088281 0x09008011a8011050 0x0000000f00000000 0x00000001e0000000

def z190 : W := mkw 0x00a0005081440500 0x0014000a102880a0 0x9da000f0c3c40782 0x93b4001e187880f0

def z191 : W := mkw 0x31f9130003271800 0x863f22600064e300 0x15fc030003ff9803 0xe2bf8060007ff300

def z192 : W := mkw 0x0000040000112800 0x0000008000022500 0x04000000003ff801 0xe08000000007ff00

def z193 : W := mkw 0xebffbfeffe382222 0x7d7ff7fdffc70444 0x1bfffffffc380005 0x037fffffff870000

def z194 : W := mkw 0x00040c075418a2a8 0x00008180ea831455 0xfe403c0ffc3867fd 0x1fc80781ff870cff

def z195 : W := mkw 0x0000000000000000 0x0000000000000000 0x620003003c00787c 0x2c40006007800f0f

def z196 : W := mkw 0x2352200002220000 0xc46a440000444000 0x0000000000000000 0x0000000000000000

def z197 : W := mkw 0x08000011036e8781 0x01000002206dd0f0 0x8400000003ff8783 0xd0800000007ff0f0

def z198 : W := mkw 0x23f3220000000000 0x047e644000000000 0x0183c00000000000 0x0030780000000000

def z199 : W := mkw 0x495400ddc26a8781 0x092a801bb84d50f0 0x885c00ffc03b8781 0x510b801ff80770f0

def z200 : W := mkw 0x36abf770a9d57d50 0xc6d57eee153aafaa 0xffa3fff0ffc47ffe 0xbff47ffe1ff88fff

def z201 : W := mkw 0x14a1421001c45550 0x0294284200388aaa 0xf7a3c30003c47ffa 0xbef4786000788fff

def z202 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0xffffff00ffffffff 0xffffffe01fffffff

def z203 : W := mkw 0x0000000000000000 0x0000000000000000 0xe8000000fc0007fc 0x1d0000001f8000ff

def z204 : W := mkw 0x0000005080400500 0x0000000a100800a0 0x880000f0c0000780 0x1100001e180000f0

def z205 : W := mkw 0xc1f488eefc000000 0x383e911ddf800000 0x19fc00fffc000004 0x033f801fff800000

def z206 : W := mkw 0x000c110544098a88 0x00018220a8813151 0xbc7c030fcc3f9f9d 0xf78f8061f987f3f3

def z207 : W := mkw 0x320b7f0214917828 0xc6416fe042922f05 0x6203ff003c00787c 0x2c407fe007800f0f

def z208 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0xa07c3f0fcc3f999d 0xf40f87e1f987f333

def z209 : W := mkw 0x0c0c5d1756f9eeea 0x41818ba2eadf3ddd 0xfe7c3f0fffffffff 0xffcf87e1ffffffff

def z210 : W := mkw 0x0000440002b06000 0x4000088000560c00 0x0400000003f86003 0x00800000007f0c00

def z211 : W := mkw 0xc00488effc0882a8 0x3800911dff811055 0xe80000fffc0007fc 0x1d00001fff8000ff

def z212 : W := mkw 0xa203a22028000000 0x3440744405000000 0x0003c00000000000 0x0000780000000000

def z213 : W := mkw 0x49fc1ddfd77fafa9 0x093f83bbfaeff5f5 0xfffc3fffffffffff 0xffff87ffffffffff

def z214 : W := mkw 0x73ff77ccc3b77800 0xce7feef99876ef00 0x1fffffffc3fff803 0xe3fffffff87fff00

def z215 : W := mkw 0x0140008800000000 0x0028001100000000 0x19c000ff00000000 0x0338001fe0000000

def z216 : W := mkw 0x00081d0214112828 0x000103a042822505 0x00003c0000000000 0x0000078000000000

def z217 : W := mkw 0xcf46ecfffef86662 0x79e8dd9fffdf0ccc 0x5fc3fcfffff86667 0x0bf87f9fffff0ccc

def z218 : W := mkw 0x10a18260a9041110 0x0214304c15208222 0xbba3c3f0fc04199c 0xb774787e1f808333

def z219 : W := mkw 0x9fe3eefbbbfc7772 0x53fc7ddf777f8eee 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z220 : W := mkw 0x0000040000102000 0x0000008000020400 0x16403c0000386001 0x02c8078000070c00

def z221 : W := mkw 0x00000c031019aaa8 0x0000018062033555 0xfe403c0f303ffff9 0xffc80781e607ffff

def z222 : W := mkw 0x8b42208802200002 0x5168441100440000 0x0000000000000000 0x0000000000000000

def z223 : W := mkw 0xe3fbbbeabc000000 0x3c7f777d57800000 0x0383fff03c000004 0x00707ffe07800000

def z224 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0xe583c0f003c47ffa 0xbcb0781e00788fff

def z225 : W := mkw 0x33fb775083f77d00 0xc67f6eea107eefa0 0x9ffffff0c3ffff83 0xf3fffffe187ffff0

def z226 : W := mkw 0xebffbbeffe2a8281 0x3d7ff77dffc55050 0x1bfffffffc3b8005 0x437fffffff877000

def z227 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0x5e5c3c0f303be661 0x4bcb8781e6077ccc

def z228 : W := mkw 0x480400ddc36e8781 0x0900801bb86dd0f0 0x8c0000ffc3ff8783 0xd180001ff87ff0f0

def z229 : W := mkw 0xc3f6a8eef0000000 0x187ed51dde000000 0x1bfffcfff0000000 0x037fff9ffe000000

def z230 : W := mkw 0x000c190754088280 0x00018320ea811050 0x9e7c3f0ffc3f8785 0xd3cf87e1ff87f0f0

def z231 : W := mkw 0x60bd1344cd068181 0x2c17a26899a0d030 0x803c0300cc078184 0xd00780601980f030

def z232 : W := mkw 0x000c1d0654112828 0x000183a0ca822505 0x7a7c3f0ffc00787c 0x2f4f87e1ff800f0f

def z233 : W := mkw 0x1401c23029c45550 0x0280384605388aaa 0xe603c3003fc47ffe 0xbcc0786007f88fff

def z234 : W := mkw 0xa20bbf223c112828 0x344177e447822505 0x6203ff003c00787c 0x2c407fe007800f0f

def z235 : W := mkw 0x37f3e270abe65550 0xc6fe7c4e157ccaaa 0x0183c0f003c00002 0x0030781e00780000

def z236 : W := mkw 0x1401c270a8c05550 0x0280384e15180aaa 0xea03c3f0fc007ffc 0x3d40787e1f800fff

def z237 : W := mkw 0x48b400ddc14e8781 0x0916801bb829d0f0 0x883c00ffc0078780 0xd107801ff800f0f0

def z238 : W := mkw 0x01f40005432e8280 0x003e8000a865d050 0x9dfc000fc3ff8783 0xd3bf8001f87ff0f0

def z239 : W := mkw 0x49f408dfd76e87a9 0x093e811bfaedd0f5 0xfdfc00ffffff87ff 0xdfbf801ffffff0ff

def z240 : W := mkw 0x00081d0214112828 0x000103a042822505 0x62003f003c00787c 0x2c4007e007800f0f

def z241 : W := mkw 0x100c5d0757bffaa8 0xc2018ba0eaf7ff55 0xfe7c3f0fffffffff 0xffcf87e1ffffffff

def z242 : W := mkw 0x000c190654000000 0x00018320ca800000 0x005c3c0f00000000 0x000b8781e0000000

def z243 : W := mkw 0x0400802028000050 0x008010040500000a 0x600000003c00007c 0x0c0000000780000f

def z244 : W := mkw 0xaf4bffbb3ef86662 0x75e97ff767df0ccc 0x5fc3ffff3ff86667 0x0bf87fffe7ff0ccc

def z245 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z246 : W := mkw 0x00ac1d57d55dafa8 0x001583aafaabb5f5 0xfffc3fffffffffff 0xffff87ffffffffff

def z247 : W := mkw 0x59f502ddcb6e9791 0x0b3ea05bb96dd2f2 0xbdfc03ffcfff9f9f 0xf7bf807ff9fff3f3

def z248 : W := mkw 0xa3fbbbaa30000000 0x147f777546000000 0x1bffffff30000000 0x037fffffe6000000

def z249 : W := mkw 0x800088aa30000000 0x1000111546000000 0x080000ff30000000 0x0100001fe6000000

def z250 : W := mkw 0x000c190654018888 0x00018320ca803111 0xba7c3f0ffc07999c 0xf74f87e1ff80f333

def z251 : W := mkw 0x00a0005081440500 0x0014000a102880a0 0xffa003f0ffc47ffe 0xbff4007e1ff88fff

def z252 : W := mkw 0x37fbf73023f77c40 0xc6ff7ee6047eef88 0x5ffffff033fffe63 0xebfffffe067fffcc

def z253 : W := mkw 0x14a18270a9441550 0x0294304e152882aa 0xe82003f0fc041ffc 0xbd04007e1f8083ff

def z254 : W := mkw 0x0342200000000000 0x0068440000000000 0x13c3fc0000000000 0x02787f8000000000

def z255 : W := mkw 0x0000040100182220 0x0000008020030444 0x4400000000386661 0x0880000000070ccc

def z256 : W := mkw 0x00081d0314192a28 0x000103a062832545 0x7e403f0f3c387e7d 0x2fc807e1e7870fcf

def z257 : W := mkw 0xe3ffffeefeb06000 0x7c7ffffddfd60c00 0x1ffffffffff86007 0x03ffffffffff0c00

def z258 : W := mkw 0x00a18260a8000000 0x0014304c15000000 0xffa3c3f0fc047ffc 0xbff4787e1f808fff

def z259 : W := mkw 0x034a750002b16800 0x40694ea000562d00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z260 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0xe85c3c0ffc3b87fd 0x5d0b8781ff8770ff

def z261 : W := mkw 0x4954009d436e8781 0x092a8013a86dd0f0 0x845c000f03ff8783 0xd08b8001e07ff0f0

def z262 : W := mkw 0x70bd1344cd041110 0x2e17a26899a08222 0xa03c0300cc04199c 0xb407806019808333

def z263 : W := mkw 0x8b42acab32382222 0x5168559566470444 0x1bc3fcff30380001 0x03787f9fe6070000

def z264 : W := mkw 0xe3ffbbeefd068181 0x3c7ff77ddfa0d030 0x9bfffffffc078184 0xd37fffffff80f030

def z265 : W := mkw 0xebf3a2f8ab660501 0x3d7e745f156cc0a0 0x0183c0f003c00002 0x0030781e00780000

def z266 : W := mkw 0x82022c0210102022 0x5040458042020404 0x00003c0000000000 0x0000078000000000

def z267 : W := mkw 0x23fb370002332800 0xc47f66e000466500 0x13ffff00003b8001 0x427fffe000077000

def z268 : W := mkw 0xfffffffff3ffffe3 0xdffffffffe7ffffc 0xdffffffff3ffffe3 0xfbfffffffe7ffffc

def z269 : W := mkw 0x8f42e0b922e84642 0x51e85c17245d08c8 0x1dc3c0ff03f80603 0x03b8781fe07f00c0

def z270 : W := mkw 0x63ff33ccc0000000 0x0c7fe67998000000 0x1bffffffc0000000 0x037ffffff8000000

def z271 : W := mkw 0x495c1d8f563baaa9 0x092b83b1eac77555 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z272 : W := mkw 0xe35eb9ae74000000 0x3c6bd735ce800000 0x1bdffcff30000000 0x037bff9fe6000000

def z273 : W := mkw 0x01f0000000000000 0x003e000000000000 0x11fc000000000000 0x023f800000000000

def z274 : W := mkw 0x03f2640003b66000 0x407e4c800076cc00 0x17fffc0003ffe003 0xc2ffff80007ffc00

def z275 : W := mkw 0xe35e398e54000000 0x3c6bc731ca800000 0x1a7c3f0ffc000004 0x034f87e1ff800000

def z276 : W := mkw 0x08000411037fafa9 0x01000082206ff5f5 0xe400000003fffffb 0xfc800000007fffff

def z277 : W := mkw 0x0400c03020c04440 0x0080180604180888 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z278 : W := mkw 0xe3ffbbeefc018888 0x3c7ff77ddf803111 0xbbfffffffc07999c 0xf77fffffff80f333

def z279 : W := mkw 0x49fc19dfd76e8781 0x093f833bfaedd0f0 0x9ffc3fffffff8787 0xd3ff87fffffff0f0

def z280 : W := mkw 0xcff6ecfff2f86662 0x59fedd9ffe5f0ccc 0x5ffffcfff3f86663 0x0bffff9ffe7f0ccc

def z281 : W := mkw 0x235a310000000000 0x046b462000000000 0x005c3c0000000000 0x000b878000000000

def z282 : W := mkw 0xe20fbbeefc000000 0x3c41f77ddf800000 0x0a03fffffc000004 0x01407fffff800000

def z283 : W := mkw 0x10a1420001845000 0x0214284000308a00 0x0183c00003c00002 0x0030780000780000

def z284 : W := mkw 0x8f42e4b822f06442 0x51e85c97045e0c88 0x17c3fcf003f86003 0x02f87f9e007f0c00

def z285 : W := mkw 0x00081d0214112828 0x000103a042822505 0xfe203f00fc047ffc 0xbfc407e01f808fff

def z286 : W := mkw 0x8e02ecbb30d86662 0x51c05d97661b0ccc 0x4a03fcff30006660 0x09407f9fe6000ccc

def z287 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x01dc00ff03fb8003 0x403b801fe07f7000

def z288 : W := mkw 0x000004010019aaa8 0x0000008020033555 0x00000000003b8001 0x4000000000077000

def z289 : W := mkw 0x0940008902280200 0x0128001120450040 0x0040000f00380001 0x00080001e0070000

def z290 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0xffe3fffffffc7fff 0xbffc7fffffff8fff

def z291 : W := mkw 0x0008150000112800 0x000102a000022500 0x005c3c00003b8001 0x400b878000077000

def z292 : W := mkw 0x60bd1344cc018888 0x2c17a26899803111 0xa03c0300cc07999c 0xf40780601980f333

def z293 : W := mkw 0x220a350000112800 0xc44146a000022500 0x00003c0000000000 0x0000078000000000

def z294 : W := mkw 0xcff2ecfbb3fe6763 0x59fe5d9f767fccec 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z295 : W := mkw 0x8800088b10080222 0x1100011162010044 0x0000000f00000000 0x00000001e0000000

def z296 : W := mkw 0x140c5d1755ddfff8 0x02818ba2eabbbfff 0xfe7c3f0fffffffff 0xffcf87e1ffffffff

def z297 : W := mkw 0x73ff7744c3b7f981 0xce7feee89876ff30 0x97ffff00c3fff983 0xf2ffffe0187fff30

def z298 : W := mkw 0xc80488fffc488781 0x3900911fff8910f0 0x880000fffc000784 0x1100001fff8000f0

def z299 : W := mkw 0x33fb770000917800 0xc67f6ee000122f00 0x13ffff0000007800 0x227fffe000000f00

def z300 : W := mkw 0x8f4efdbf76f9eeea 0x51e9dfb7eedf3ddd 0x5fdffcff33fbe663 0x4bfbff9fe67f7ccc

def z301 : W := mkw 0x0400c03020c04440 0x0080180604180888 0x0183c0f003c00002 0x0030781e00780000

def z302 : W := mkw 0x860afd223491686a 0x50c15fa446922d0d 0x6203ff003c00787c 0x2c407fe007800f0f

def z303 : W := mkw 0x7bf362d883e65501 0xcf7e6c5b107ccaa0 0x0183c0f003c00002 0x0030781e00780000

def z304 : W := mkw 0xaffbffbb32f86662 0x55ff7ff7665f0ccc 0x5fffffff33f86663 0x0bffffffe67f0ccc

def z305 : W := mkw 0x10a1024089041110 0x0214204811208222 0x0000000000000000 0x0000000000000000

def z306 : W := mkw 0x0140000002200000 0x0028000000440000 0x15c0000003f80003 0x02b80000007f0000

def z307 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x0383ff0003c07802 0x20707fe000780f00

def z308 : W := mkw 0x140ddf277c99faf8 0x0281bbe4ef933f5f 0xfe7fff0ffc3ffffd 0xffcfffe1ff87ffff

def z309 : W := mkw 0x000c190654000000 0x00018320ca800000 0xfe7c3f0ffc047ffc 0xbfcf87e1ff808fff

def z310 : W := mkw 0x0004000540088280 0x00008000a8011050 0x005c000f003b8001 0x400b8001e0077000

def z311 : W := mkw 0x1401c22028805050 0x0280384405100a0a 0xfe23c300fc047ffc 0xbfc478601f808fff

def z312 : W := mkw 0x8f42e4b922f86662 0x51e85c97245f0ccc 0x4583c0f003f86663 0x08b0781e007f0ccc

def z313 : W := mkw 0x0c00c43122f86662 0x41801886245f0ccc 0x5f83c0f033f86663 0x0bf0781e067f0ccc

def z314 : W := mkw 0x1342640003b77800 0xc2684c800076ef00 0x17c3fc0003fff803 0xe2f87f80007fff00

def z315 : W := mkw 0x14a1c671a9ddfff8 0x029438ce353bbfff 0xffa3c3f0ffffffff 0xfff4787e1fffffff

def z316 : W := mkw 0x1400400000805050 0x0280080000100a0a 0x6000000000007878 0x2c00000000000f0f

def z317 : W := mkw 0xcc0488fff04887e3 0x1980911ffe0910fc 0xc80000fff00007e0 0x1900001ffe0000fc

def z318 : W := mkw 0x0c00441103fee7e3 0x41800882207fdcfc 0xc400000003ffe7e3 0xd8800000007ffcfc

def z319 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0xfffc03ffffffffff 0xffff807fffffffff

def z320 : W := mkw 0x04008070a8400550 0x0080100e150800aa 0x000000f000000000 0x0000001e00000000

def z321 : W := mkw 0x0000400000804000 0x0000080000100800 0x1783c00003c06002 0x02f0780000780c00

def z322 : W := mkw 0x8fe2ecfbb3fc6762 0x51fc5d9f767f8cec 0xdfe3fcfff3fc67e3 0x9bfc7f9ffe7f8cfc

def z323 : W := mkw 0x0d40c0b922e84640 0x01a81817245d08c8 0x5fc3c0ff33f86663 0x0bf8781fe67f0ccc

def z324 : W := mkw 0xe3ffb3ecec000000 0x3c7ff67d9d800000 0x01bfc3f0cc000004 0x0037f87e19800000

def z325 : W := mkw 0x8f46ecbf76f8e6ea 0x51e8dd97eedf1cdd 0xffc3fcfffff867ff 0x1ff87f9fffff0cff

def z326 : W := mkw 0x6b5e358d423baa81 0xcd6bc6b1a8477550 0x005c3c0f003b8001 0x400b8781e0077000

def z327 : W := mkw 0xc004088e54000000 0x38008111ca800000 0x0000000f00000000 0x00000001e0000000

def z328 : W := mkw 0x14a1ce73b9dc7770 0x029439ce773b8eee 0xffe3fffffffc7fff 0xbffc7fffffff8fff

def z329 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0x5f83c0f033c06662 0x0bf0781e06780ccc

def z330 : W := mkw 0x1409df223c917878 0x02813be447922f0f 0x6203ff003c00787c 0x2c407fe007800f0f

def z331 : W := mkw 0x10a1424089845110 0x0214284811308a22 0xb7a3c300cfc4799e 0xb6f4786019f88f33

def z332 : W := mkw 0x09f00011036e8781 0x013e0002206dd0f0 0x95fc000003ff8783 0xd2bf8000007ff0f0

def z333 : W := mkw 0x0000000000000000 0x0000000000000000 0x1620030000047800 0xa2c4006000008f00

def z334 : W := mkw 0xb20bff223c917800 0xf6417fe447922f00 0x0203ff003c007804 0x20407fe007800f00

def z335 : W := mkw 0x11f0440003b77800 0xc23e08800076ef00 0x15fc000003fff803 0xe2bf8000007fff00

def z336 : W := mkw 0x01f8150003372800 0x003f02a00066e500 0x17fc3f0003fff803 0xe2ff87e0007fff00

def z337 : W := mkw 0x0004000440008080 0x0000800088001010 0x803c0000c0078180 0xd00780001800f030

def z338 : W := mkw 0x23ff3f075419aaa8 0x047fe7e0ea833555 0xffffff0ffc3ffffd 0xffffffe1ff87ffff

def z339 : W := mkw 0x37ffff77fffffff8 0xc6ffffeeffffffff 0xffffffffffffffff 0xffffffffffffffff

def z340 : W := mkw 0x40bc1144c5078989 0x0817822898a0f131 0xa03c0300cc07999c 0xf40780601980f333

def z341 : W := mkw 0xb60bff2230917862 0xd6c17fe446122f0c 0x4203ff0030007860 0x28407fe006000f0c

def z342 : W := mkw 0x0f42641102f86662 0x41e84c82205f0ccc 0x57c3fc0003f86663 0x0af87f80007f0ccc

def z343 : W := mkw 0xf7f3e2f8a9c45550 0x3efe7c5f15388aaa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z344 : W := mkw 0x334b770002b17800 0xc6696ee000562f00 0x17c3ff0003f87803 0x22f87fe0007f0f00

def z345 : W := mkw 0x1400c03021c45550 0x0280180604388aaa 0xff83c0f033c47ffa 0xbff0781e06788fff

def z346 : W := mkw 0x33ff7f0757bffaa8 0xc67fefe0eaf7ff55 0x17ffff0f03fff803 0xe2ffffe1e07fff00

def z347 : W := mkw 0x37fbf7202bb77850 0xc6ff7ee40576ef0a 0x77ffff003ffff87f 0xeeffffe007ffff0f

def z348 : W := mkw 0x40b40054c1468581 0x0816800a9828d0b0 0x9dbc00f0c3c78782 0xd3b7801e1878f0f0

def z349 : W := mkw 0xeffffffffef86662 0x7dffffffffdf0ccc 0x5ffffffffff86667 0x0bffffffffff0ccc

def z350 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0xe983c0f0ffc007fe 0x1d30781e1ff800ff

def z351 : W := mkw 0x1c00401103eed7d1 0x03800802207ddafa 0xe400000003fffffb 0xfc800000007fffff

def z352 : W := mkw 0x000004010019aaa8 0x0000008020033555 0xfe200300fc3ffffd 0xffc400601f87ffff

def z353 : W := mkw 0x10a9570001957800 0x02152ae00032af00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z354 : W := mkw 0x1de1c2f9abec5750 0x03bc385f357d8aea 0xffe3c3fffffc7fff 0xbffc787fffff8fff

def z355 : W := mkw 0x320b770003b77800 0xc6416ee00076ef00 0x0603ff0003fff803 0xe0c07fe0007fff00

def z356 : W := mkw 0x8e02ec3332f86662 0x51c05d86665f0ccc 0x4603fc0033f86663 0x08c07f80067f0ccc

def z357 : W := mkw 0xaf5afdbb32fb6e62 0xd5eb5fb7665f6dcc 0x5fdffcff33fbe663 0x4bfbff9fe67f7ccc

def z358 : W := mkw 0xa3fbbb223c000000 0x347f776447800000 0x13ffff003c000004 0x027fffe007800000

def z359 : W := mkw 0x0000000000000000 0x0000000000000000 0xa0200300cc04199c 0xb404006019808333

def z360 : W := mkw 0x0000000100088280 0x0000000020011050 0x84000000003f8781 0xd08000000007f0f0

def z361 : W := mkw 0x495c1d8f563baaa9 0x092b83b1eac77555 0x005c3c0f003b8001 0x400b8781e0077000

def z362 : W := mkw 0x1001020008001010 0x0200204001000202 0x200003000c00181c 0x2400006001800303

def z363 : W := mkw 0xef5efdbf76f86662 0x7debdfb7eedf0ccc 0x5fdffcff33f86663 0x0bfbff9fe67f0ccc

def z364 : W := mkw 0x8c00ccbb32f86662 0x51801997665f0ccc 0x4c0000ff33f86663 0x0980001fe67f0ccc

def z365 : W := mkw 0x0400440000906062 0x4080088000120c0c 0x4000000000006060 0x0800000000000c0c

def z366 : W := mkw 0x37fbf770abf77d50 0xc6ff7eee157eefaa 0x17fffff003fff803 0xe2fffffe007fff00

def z367 : W := mkw 0x000c110444000000 0x0001822088800000 0x003c0300cc000004 0x0007806019800000

def z368 : W := mkw 0x9fe3e2f8abe45552 0x53fc7c5f157c8aaa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z369 : W := mkw 0x320b770000917800 0xc6416ee000122f00 0x0203ff0000007800 0x20407fe000000f00

def z370 : W := mkw 0x000c190754098aa8 0x00018320ea813155 0xe83c030ffc079ffc 0xfd078061ff80f3ff

def z371 : W := mkw 0x79fd13ddc36f9f81 0x8f3fa27bb86df3f0 0x9dfc03ffc3ff9f83 0xf3bf807ff87ff3f0

def z372 : W := mkw 0x49f000d883660501 0x093e001b106cc0a0 0x15fc00f003ff8003 0xc2bf801e007ff000

def z373 : W := mkw 0x0004000540088280 0x00008000a8011050 0xfe7c030ffc3ffffd 0xffcf8061ff87ffff

def z374 : W := mkw 0x235a750002b36800 0xc46b4ea000566d00 0x17dffc0003fbe003 0x42fbff80007f7c00

def z375 : W := mkw 0xeff3e2f8aae04442 0x7dfe7c5f155c0888 0x0183c0f003c00002 0x0030781e00780000

def z376 : W := mkw 0x7ffff7fdebffffd1 0xcffffeffbd7ffffa 0xffffffffffffffff 0xffffffffffffffff

def z377 : W := mkw 0x0000000000000000 0x0000000000000000 0x5e00000030006660 0x0bc0000006000ccc

def z378 : W := mkw 0x14add374edc5ddd8 0x0295ba6e9db8bbbb 0xffbfc3f0ffc7fffe 0xfff7f87e1ff8ffff

def z379 : W := mkw 0x17e3e670abf47550 0x42fc7cce157e8eaa 0xffe3fff0fffc7fff 0xbffc7ffe1fff8fff

def z380 : W := mkw 0x48b40055c36e8781 0x0916800ab86dd0f0 0x843c0000c3ff8783 0xd0878000187ff0f0

def z381 : W := mkw 0x00000c0210102020 0x0000018042020404 0x42003c0030006060 0x0840078006000c0c

def z382 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0x167c3f0f003ff801 0xe2cf87e1e007ff00

def z383 : W := mkw 0x48a400ddc14c8781 0x0914801bb82990f0 0x9da000ffc3c40782 0x93b4001ff87880f0

def z384 : W := mkw 0x9f43eebb3af87672 0x53e87dd7675f0ece 0x7fc3ffff3ff87e7f 0x2ff87fffe7ff0fcf

def z385 : W := mkw 0x30b9570003b77800 0xc6172ae00076ef00 0x043c030003fff803 0xe0878060007fff00

def z386 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x01dffc0003fb8003 0x403bff80007f7000

def z387 : W := mkw 0x33fb730003a75800 0xc67f6e600074eb00 0x01bfc30003c79802 0xe037f8600078f300

def z388 : W := mkw 0x0b42649902f86600 0x41684c93205f0cc0 0x1fc3fcff03f86603 0x03f87f9fe07f0cc0

def z389 : W := mkw 0x1ca1c271abeed7d1 0x0394384e357ddafa 0xffa3c3f0ffffffff 0xfff4787e1fffffff

def z390 : W := mkw 0xbfffffbf77fffeea 0xd7fffff7eeffffdd 0xffffffffffffffff 0xffffffffffffffff

def z391 : W := mkw 0x41fc19ced4000000 0x083f8339da800000 0x1bfc3ffffc000004 0x037f87ffff800000

def z392 : W := mkw 0x23fb370000112800 0x047f66e000022500 0x17ffff00003ff801 0xe2ffffe00007ff00

def z393 : W := mkw 0x0800040102382222 0x4100008020470444 0x0000000000380001 0x0000000000070000

def z394 : W := mkw 0x1000440103bffaa8 0xc20008802077ff55 0xe400000003fffffb 0xfc800000007fffff

def z395 : W := mkw 0x8342a0a820000000 0x1068541504000000 0x0183c0f000000000 0x0030781e00000000

def z396 : W := mkw 0x4bf664ddc3fee781 0x497ecc9bb87fdcf0 0x9ffffcffc3ffe783 0xd3ffff9ff87ffcf0

def z397 : W := mkw 0xeb5e3d8f56382222 0x7d6bc7b1eac70444 0x005c3c0f00380001 0x000b8781e0070000

def z398 : W := mkw 0x14addb76fdc45550 0x0295bb6edfb88aaa 0xffffffffffc47ffe 0xbffffffffff88fff

def z399 : W := mkw 0x33ff7f0657b77800 0xc67fefe0caf6ef00 0x1fffff0ffffff807 0xe3ffffe1ffffff00

def z400 : W := mkw 0x8742ec2232b06062 0x50e85d8446560c0c 0x57c3fc0033f86063 0x0af87f80067f0c0c

def z401 : W := mkw 0x0008110000010800 0x0001022000002100 0x003c030000079800 0xe00780600000f300

def z402 : W := mkw 0x9fe3e2f8abe45552 0x53fc7c5f157c8aaa 0x0183c0f003c00002 0x0030781e00780000

def z403 : W := mkw 0x41f400dcc1440500 0x083e801b982880a0 0x9dfc00ffc3c40782 0x93bf801ff87880f0

def z404 : W := mkw 0x000c1907540882a8 0x00018320ea811055 0xfa7c3f0ffc0007fc 0x1f4f87e1ff8000ff

def z405 : W := mkw 0x8c0488bf744886ea 0x11809117ee8910dd 0xe80000fffc0007fc 0x1d00001fff8000ff

def z406 : W := mkw 0x33fbf760abb77800 0xc67f7eec1576ef00 0x1ffffff0fffff807 0xe3fffffe1fffff00

def z407 : W := mkw 0x5dfddffffffffff9 0x0bbfbbffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z408 : W := mkw 0x1800441103ffff81 0xc3000882207ffff0 0x8400000003ffff83 0xf0800000007ffff0

def z409 : W := mkw 0x00008060a8000000 0x0000100c15000000 0x080000f0fc000004 0x0100001e1f800000

def z410 : W := mkw 0xc40488fefc400550 0x3880911fdf8800aa 0xe80000fffc0007fc 0x1d00001fff8000ff

def z411 : W := mkw 0x00040807540882a8 0x00008100ea811055 0xfc7c000ffc3f87fd 0xdf8f8001ff87f0ff

def z412 : W := mkw 0xf3ffffeefc917800 0xfe7ffffddf922f00 0x1bfffffffc007804 0x237fffffff800f00

def z413 : W := mkw 0x00a1024088000000 0x0014204811000000 0x00200300cc000004 0x0004006019800000

def z414 : W := mkw 0x11f1420003a65000 0x023e28400074ca00 0x17ffc30003fff803 0xe2fff860007fff00

def z415 : W := mkw 0x01fc1d07573faaa8 0x003f83a0eae7f555 0xfffc3f0fffffffff 0xffff87e1ffffffff

def z416 : W := mkw 0x33f3660003b77800 0xc67e6cc00076ef00 0x0583c00003fff803 0xe0b07800007fff00

def z417 : W := mkw 0x0000004088000110 0x0000000811000022 0xa0000000cc00019c 0x1400000019800033

def z418 : W := mkw 0x23fa350003372800 0xc47f46a00066e500 0x15fc3c0003ff8003 0xc2bf8780007ff000

def z419 : W := mkw 0xeb5e398f562a8281 0x3d6bc731eac55050 0x005c3c0f003b8001 0x400b8781e0077000

def z420 : W := mkw 0xa20fbf277c19aaa8 0x3441f7e4ef833555 0xfe7fff0ffc3ffffd 0xffcfffe1ff87ffff

def z421 : W := mkw 0x0008110000000000 0x0001022000000000 0x127c3f0000000000 0x024f87e000000000

def z422 : W := mkw 0x14a1c260a9845150 0x0294384c15308a2a 0xe223c300fc0479fc 0xbc4478601f808f3f

def z423 : W := mkw 0x37fbf370a9c45550 0x06ff7e6e15388aaa 0xfffffff0ffc47ffe 0xbffffffe1ff88fff

def z424 : W := mkw 0x00040807540882a8 0x00008100ea811055 0x0000000f00000000 0x00000001e0000000

def z425 : W := mkw 0x0000000000000000 0x0000000000000000 0x147c0000003f8001 0xc28f80000007f000

def z426 : W := mkw 0xe3ffbfeefc112800 0x3c7ff7fddf822500 0x1ffffffffc3ff805 0xe3ffffffff87ff00

def z427 : W := mkw 0x04a1c270a8c04440 0x0094384e15180888 0x5fa3c3f0ffc06666 0x0bf4787e1ff80ccc

def z428 : W := mkw 0x4954008d422a8281 0x092a8011a8455050 0x9c7c000fc03f8781 0xd38f8001f807f0f0

def z429 : W := mkw 0x8202a82230000000 0x1040550446000000 0x0203fc0030000000 0x00407f8006000000

def z430 : W := mkw 0xf7fffbfefdc45550 0x3effff7fdfb88aaa 0x1bffffffffc00006 0x037ffffffff80000

def z431 : W := mkw 0x8c0080b820400442 0x1180101704080088 0x000000f000000000 0x0000001e00000000

def z432 : W := mkw 0xf3ff7f8e57b77800 0xfe7feff1caf6ef00 0x17ffff0f03fff803 0xe2ffffe1e07fff00

def z433 : W := mkw 0x1400441101ddfff8 0x02800882203bbfff 0xe400000003fffffb 0xfc800000007fffff

def z434 : W := mkw 0x8f4afdbb32f96e62 0x51e95fb7665f2dcc 0x5fffffff33fffe63 0xebffffffe67fffcc

def z435 : W := mkw 0x10a1420001845000 0x0214284000308a00 0xffa3c300ffc47ffe 0xbff478601ff88fff

def z436 : W := mkw 0x3bfb771103ffff81 0xc77f6ee2207ffff0 0x97ffff0003ffff83 0xf2ffffe0007ffff0

def z437 : W := mkw 0xa60bff223c906062 0x74c17fe447920c0c 0x4203ff003c006064 0x08407fe007800c0c

def z438 : W := mkw 0x00a18270a9440500 0x0014304e152880a0 0x9fa3c3f0ffc40786 0x93f4787e1ff880f0

def z439 : W := mkw 0x41f40044c3268181 0x083e80089864d030 0x95fc0000c3ff8183 0xd2bf8000187ff030

def z440 : W := mkw 0x200913000c000000 0x2401226001800000 0x000003000c000004 0x0000006001800000

def z441 : W := mkw 0x00ad9f67fc19aaa8 0x0015b3ecff833555 0xfffffffffc3ffffd 0xffffffffff87ffff

def z442 : W := mkw 0x4df444ddc3fee7e3 0x49be889bb87fdcfc 0xddfc00ffc3ffe7e3 0xdbbf801ff87ffcfc

def z443 : W := mkw 0x8342288a10000000 0x1068451142000000 0x00403c0f00000000 0x00080781e0000000

def z444 : W := mkw 0xd4a5cafefdc45550 0x3a94b95fdfb88aaa 0xffa3c3ffffc47ffe 0xbff4787ffff88fff

def z445 : W := mkw 0x8d4088bb32680662 0x11a81117664d00cc 0x5dc000ff33f80663 0x0bb8001fe67f00cc

def z446 : W := mkw 0xcff2e0f8a3e64543 0x59fe5c1f147cc8a8 0x0183c0f003c00002 0x0030781e00780000

def z447 : W := mkw 0x8b422c8b12382222 0x5168459162470444 0x5e403c0f30386661 0x0bc80781e6070ccc

def z448 : W := mkw 0x33fb370003373800 0xc67f66e00066e700 0x007c3f00003f9801 0xe00f87e00007f300

def z449 : W := mkw 0xbf4bffbb32f97e62 0xd7e97ff7665f2fcc 0x5fc3ffff33f87e63 0x2bf87fffe67f0fcc

def z450 : W := mkw 0x97e3eafab9c45550 0x12fc7d5f57388aaa 0xffe3ffffffc47ffe 0xbffc7ffffff88fff

def z451 : W := mkw 0x0400cc3330d86660 0x00801986661b0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z452 : W := mkw 0xc00080e8a8000000 0x3800101d15000000 0x000000f000000000 0x0000001e00000000

def z453 : W := mkw 0x0342600002a04000 0x40684c0000540800 0x0183c00003c00002 0x0030780000780000

def z454 : W := mkw 0x000815010019aaa8 0x000102a020033555 0xf67c3f00003ffff9 0xfecf87e00007ffff

def z455 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x898000ffc3c00782 0x1130001ff87800f0

def z456 : W := mkw 0x13e3660003b47000 0x427c6cc000768e00 0x17e3ff0003fc7803 0xa2fc7fe0007f8f00

def z457 : W := mkw 0x601c110444000000 0x2c03822088800000 0x001c000000000000 0x0003800000000000

def z458 : W := mkw 0xe3f7a2ece8000000 0x3c7ef45d9d000000 0x19ffc0ffc0000000 0x033ff81ff8000000

def z459 : W := mkw 0x33fb7f0313bf7a20 0xc67f6fe06277ef44 0x5fffff0f33fffe63 0xebffffe1e67fffcc

def z460 : W := mkw 0x8c008cbb30582662 0x11801197660b04cc 0x5e403cff30386661 0x0bc8079fe6070ccc

def z461 : W := mkw 0x0000001001440500 0x00000002002880a0 0x8400000003c40782 0x90800000007880f0

def z462 : W := mkw 0x09400099036e8781 0x01280013206dd0f0 0x9dc000ff03ff8783 0xd3b8001fe07ff0f0

def z463 : W := mkw 0x40b0004081060101 0x081600081020c020 0x0000000000000000 0x0000000000000000

def z464 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0xe45c3c0f003ffff9 0xfc8b8781e007ffff

def z465 : W := mkw 0xe35e3d8e56332800 0xfc6bc7b1cac66500 0x005c3c0f003b8001 0x400b8781e0077000

def z466 : W := mkw 0x49f400dcc3668581 0x093e801b986cd0b0 0x81bc00f0c3c78182 0xd037801e1878f030

def z467 : W := mkw 0x0c00441102f9eeea 0x41800882205f3ddd 0xe400000003fffffb 0xfc800000007fffff

def z468 : W := mkw 0x49f582fdeb6e8781 0x093eb05fbd6dd0f0 0x9fffc3ffffff8787 0xd3fff87ffffff0f0

def z469 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0x9da3c0f0c3c40782 0x93b4781e187880f0

def z470 : W := mkw 0x000c15044411a888 0x000182a088823511 0xb67c3f00cc3ff99d 0xf6cf87e01987ff33

def z471 : W := mkw 0x9ca1cafbb9cc5772 0x1394395f77398aee 0xffa3c3ffffc47ffe 0xbff4787ffff88fff

def z472 : W := mkw 0x335a750003b77800 0xc66b4ea00076ef00 0x045c3c0003fff803 0xe08b8780007fff00

def z473 : W := mkw 0xfbffffffffffff81 0xff7ffffffffffff0 0x9fffffffffffff87 0xf3fffffffffffff0

def z474 : W := mkw 0x3bfb779903ff7e00 0xc77f6ef3207fefc0 0x1fffffff03fffe03 0xe3ffffffe07fffc0

def z475 : W := mkw 0x30b1020001061000 0x861620400020c200 0x0000000000000000 0x0000000000000000

def z476 : W := mkw 0x00040807540882a8 0x00008100ea811055 0xfe20030ffc047ffc 0xbfc40061ff808fff

def z477 : W := mkw 0x83e3aaeab8000000 0x107c755d57000000 0x1be3fffffc000004 0x037c7fffff800000

def z478 : W := mkw 0x00b0000001060000 0x001600000020c000 0x003c000000078000 0xc00780000000f000

def z479 : W := mkw 0x235e3d07563baaa8 0xc46bc7a0eac77555 0x005c3c0f003b8001 0x400b8781e0077000

def z480 : W := mkw 0x0000802020000000 0x0000100404000000 0x1b83c0f030000000 0x0370781e06000000

def z481 : W := mkw 0x0000000001068181 0x000000000020d030 0x8000000000078180 0xd00000000000f030

def z482 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x01dffcff00000000 0x003bff9fe0000000

def z483 : W := mkw 0x00ad9b66fc000000 0x0015b36cdf800000 0x1bfffffffc000004 0x037fffffff800000

def z484 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0x6383c3f03fc0787e 0x2c70787e07f80f0f

def z485 : W := mkw 0x14a5ca77fdccd7f8 0x0294b94effb99aff 0xffa3c3ffffc47ffe 0xbff4787ffff88fff

def z486 : W := mkw 0xebffbbfeff660501 0x3d7ff77fdfecc0a0 0x1bffffffffc00006 0x037ffffffff80000

def z487 : W := mkw 0xf3fbf7e8abb77800 0xfe7f7efd1576ef00 0x17fffff003fff803 0xe2fffffe007fff00

def z488 : W := mkw 0x0800009900480600 0x01000013200900c0 0x080000ff00000600 0x0100001fe00000c0

def z489 : W := mkw 0x1000000001041110 0x0200000000208222 0xa000000000041998 0xb400000000008333

def z490 : W := mkw 0x8742e8ba30c04440 0x10e85d1746180888 0x5fc3fcff33c06662 0x0bf87f9fe6780ccc

def z491 : W := mkw 0xcdf488fff36e87e3 0x19be911ffe6dd0fc 0xddfc00fff3ff87e3 0xdbbf801ffe7ff0fc

def z492 : W := mkw 0x49fc11ddc76f8f89 0x093f823bb8edf1f1 0xbdfc03ffcfff9f9f 0xf7bf807ff9fff3f3

def z493 : W := mkw 0x7bff778d43bffa81 0xcf7feef1a877ff50 0x17ffff0f03fff803 0xe2ffffe1e07fff00

def z494 : W := mkw 0x14a9df72bdd57d78 0x02953bee57baafaf 0xffa3fff0ffc47ffe 0xbff47ffe1ff88fff

def z495 : W := mkw 0xe0bd9beefc000000 0x3c17b37ddf800000 0x083c03fffc000004 0x0107807fff800000

def z496 : W := mkw 0x60bd1f47dc19aaa8 0x2c17a3e8fb833555 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z497 : W := mkw 0x0800001003660501 0x01000002006cc0a0 0x0000000003c00002 0x0000000000780000

def z498 : W := mkw 0x8f42ecbb32f9eeea 0x51e85d97665f3ddd 0xffc3fcff33fffffb 0xfff87f9fe67fffff

def z499 : W := mkw 0x50b50244c9069191 0x0a16a0489920d232 0xa03c0300cc07999c 0xf40780601980f333

def z500 : W := mkw 0x74bdd374edc45550 0x2e97ba6e9db88aaa 0xffbfc3f0ffc47ffe 0xbff7f87e1ff88fff

def z501 : W := mkw 0x235e3d07563baaa8 0xc46bc7a0eac77555 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z502 : W := mkw 0x0000000000000000 0x0000000000000000 0x9c200000c0040780 0x93840000180080f0

def z503 : W := mkw 0xf3ffbbeefd041110 0x3e7ff77ddfa08222 0xbbfffffffc04199c 0xb77fffffff808333

def z504 : W := mkw 0x8f42e0b822e04442 0x51e85c17045c0888 0x5f83c0f033c06662 0x0bf0781e06780ccc

def z505 : W := mkw 0x335b770002b37800 0xc66b6ee000566f00 0x025fff00003bf801 0x604bffe000077f00

def z506 : W := mkw 0x0000000003260000 0x000000000064c000 0x0400000003ff8003 0xc0800000007ff000

def z507 : W := mkw 0x0202640000906000 0x40404c8000120c00 0x0203fc0000006000 0x00407f8000000c00

def z508 : W := mkw 0xebffbbfffc488781 0x3d7ff77fff8910f0 0x9bfffffffc000784 0x137fffffff8000f0

def z509 : W := mkw 0x094c1d9f5679aea8 0x012983b3eacf35d5 0xfffc3fffffffffff 0xffff87ffffffffff

def z510 : W := mkw 0x0004000444008088 0x0000800088801011 0xa0000000cc00019c 0x1400000019800033

def z511 : W := mkw 0x000c15054019aa80 0x000182a0a8033550 0x9e7c3f0fc03fff81 0xf3cf87e1f807fff0

def z512 : W := mkw 0x8400882230000062 0x108011044600000c 0x4000000030000060 0x080000000600000c

def z513 : W := mkw 0x49f000d9836e0701 0x093e001b306dc0e0 0x1dc000ff03f80603 0x03b8001fe07f00c0

def z514 : W := mkw 0x494400ddc2688781 0x0928801bb84d10f0 0x9dc000ffc3f80783 0x13b8001ff87f00f0

def z515 : W := mkw 0x49f000d883660501 0x093e001b106cc0a0 0x9da000f0c3c40782 0x93b4001e187880f0

def z516 : W := mkw 0x8602e02020804042 0x50c05c0404100808 0x0003c00000000000 0x0000780000000000

def z517 : W := mkw 0x49f400ddc0488781 0x093e801bb80910f0 0x99fc00ffc0000780 0x133f801ff80000f0

def z518 : W := mkw 0x0000040000112828 0x0000008000022505 0x6000000000007878 0x2c00000000000f0f

def z519 : W := mkw 0xebfe39dfd76e8781 0x3d7fc73bfaedd0f0 0x9dfc3cffc3ff8783 0xd3bf879ff87ff0f0

def z520 : W := mkw 0x6bfe35ddc37faf81 0xcd7fc6bbb86ff5f0 0x9dfc3cffc3ff8783 0xd3bf879ff87ff0f0

def z521 : W := mkw 0xf7fffffefff77d50 0xfeffffffdffeefaa 0xffffffffffffffff 0xffffffffffffffff

def z522 : W := mkw 0x00a0004081040100 0x0014000810208020 0x80200000c0040180 0x9004000018008030

def z523 : W := mkw 0x8b4e3d8f5639aaaa 0x5169c7b1eac73555 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z524 : W := mkw 0x09f00099036e0600 0x013e0013206dc0c0 0x1dfc00ff03ff8603 0xc3bf801fe07ff0c0

def z525 : W := mkw 0xf3ffbbeefd071800 0xbe7ff77ddfa0e300 0x1bfffffffc079804 0xe37fffffff80f300

def z526 : W := mkw 0x8f426c9b12f86662 0x51e84d93625f0ccc 0x44403c0f03f86663 0x08880781e07f0ccc

def z527 : W := mkw 0x08a00051836e8781 0x0114000a306dd0f0 0x9da000f0c3ff8783 0xd3b4001e187ff0f0

def z528 : W := mkw 0x33ff770543bffa80 0xc67feee0a877ff50 0x9fffff0fc3ffff83 0xf3ffffe1f87ffff0

def z529 : W := mkw 0x480408dfd44887a9 0x0900811bfa8910f5 0xe80000fffc0007fc 0x1d00001fff8000ff

def z530 : W := mkw 0x49f40cdfd37ea7a1 0x093e819bfa6fd4f4 0xdffc3cfff3ffe7e3 0xdbff879ffe7ffcfc

def z531 : W := mkw 0x0000000000018888 0x0000000000003111 0xa000000000079998 0xf40000000000f333

def z532 : W := mkw 0x9f42ecbb33fc7772 0x53e85d97667f8eee 0xffc3fcff33fc7ffb 0xbff87f9fe67f8fff

def z533 : W := mkw 0x14a1c22029845050 0x0294384405308a0a 0x77a3c3003fc4787e 0xaef4786007f88f0f

def z534 : W := mkw 0x41fc1dcfd419aaa8 0x083f83b9fa833555 0xfffc3ffffc3ffffd 0xffff87ffff87ffff

def z535 : W := mkw 0x000c110444018888 0x0001822088803111 0x001c000000038000 0x4003800000007000

def z536 : W := mkw 0x235a350002332800 0xc46b46a000466500 0x167c3f00003ff801 0xe2cf87e00007ff00

def z537 : W := mkw 0x360bf72028917850 0xc6c17ee405122f0a 0x6203ff003c00787c 0x2c407fe007800f0f

def z538 : W := mkw 0x14a1c260a8805050 0x0294384c15100a0a 0x7ba3c3f0fc00787c 0x2f74787e1f800f0f

def z539 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0x9c7c3c0fc03f8781 0xd38f8781f807f0f0

def z540 : W := mkw 0xe3f7aaeefc000000 0x3c7ef55ddf800000 0x0983c0fffc000004 0x0130781fff800000

def z541 : W := mkw 0x8f42ecfbbaf86772 0x51e85d9f775f0cee 0xffc3fcfffff867ff 0x1ff87f9fffff0cff

def z542 : W := mkw 0xcf56ecbf72fae6e3 0x59eadd97ee5f5cdc 0x5fdffcff33fbe663 0x4bfbff9fe67f7ccc

def z543 : W := mkw 0x34b9d370a9c75d50 0x86973a6e1538ebaa 0xffbfc3f0ffc7fffe 0xfff7f87e1ff8ffff

def z544 : W := mkw 0x49fc1ddfd77fafa9 0x093f83bbfaeff5f5 0x9dfc3cffc3ff8783 0xd3bf879ff87ff0f0

def z545 : W := mkw 0x30b9530001875800 0x86172a600030eb00 0x17bfc30003c7f802 0xe2f7f8600078ff00

def z546 : W := mkw 0x04a0c070a1c44540 0x0094180e143888a8 0xdfa3c0f0f3c467e2 0x9bf4781e1e788cfc

def z547 : W := mkw 0x40bc1d47d51faba9 0x081783a8faa3f575 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z548 : W := mkw 0x9feffffffffdfffa 0x53fdffffffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z549 : W := mkw 0x8602ec2330986262 0x50c05d8466130c4c 0x5e43fc0f30386661 0x0bc87f81e6070ccc

def z550 : W := mkw 0x6bff33ddc36e8781 0x0d7fe67bb86dd0f0 0x9fffffffc3ff8783 0xd3fffffff87ff0f0

def z551 : W := mkw 0x480000d880400501 0x0900001b100800a0 0x000000f000000000 0x0000001e00000000

def z552 : W := mkw 0x0004000540088280 0x00008000a8011050 0x8800000fc0000780 0x11000001f80000f0

def z553 : W := mkw 0x0008110004010808 0x0001022000802101 0x200003000c00181c 0x2400006001800303

def z554 : W := mkw 0x5df5c2fdebeed7d1 0x0bbeb85fbd7ddafa 0x9dffc0ffc3ff8783 0xd3bff81ff87ff0f0

def z555 : W := mkw 0x8f46ecbf72f8e6e2 0x51e8dd97ee5f1cdc 0xdffffcfff3ffe7e3 0xdbffff9ffe7ffcfc

def z556 : W := mkw 0x8c00c8bb30c84662 0x11801917661908cc 0x5f83c0ff33c06662 0x0bf0781fe6780ccc

def z557 : W := mkw 0x000c15054419aaa8 0x000182a0a8833555 0xe43c0300cc3ffffd 0xfc8780601987ffff

def z558 : W := mkw 0x60bd9364ec000000 0x2c17b26c9d800000 0x1bbfc3f0fc000004 0x0377f87e1f800000

def z559 : W := mkw 0xe7ffbbfefc400550 0x3cfff77fdf8800aa 0xfbfffffffc0007fc 0x1f7fffffff8000ff

def z560 : W := mkw 0xc0a58aeefc000000 0x3814b15ddf800000 0x1ba3c3fffc000004 0x0374787fff800000

def z561 : W := mkw 0xb6abfb72bdc45550 0x36d57f6e57b88aaa 0xffa3fff0ffc47ffe 0xbff47ffe1ff88fff

def z562 : W := mkw 0xa20fbb267c000000 0x3441f764cf800000 0x1a7fff0ffc000004 0x034fffe1ff800000

def z563 : W := mkw 0xf3fffbeeffa65000 0xfe7fff7ddff4ca00 0x1bffffffffc00006 0x037ffffffff80000

def z564 : W := mkw 0x0008190214000000 0x0001032042800000 0x02003f003c000004 0x004007e007800000

def z565 : W := mkw 0xfffffffffffc7772 0x7fffffffffff8eee 0xfffffffffffc7fff 0xbfffffffffff8fff

def z566 : W := mkw 0x8f42ecbb33fee7e3 0x51e85d97667fdcfc 0xdfc3fcff33ffe7e3 0xdbf87f9fe67ffcfc

def z567 : W := mkw 0x8342acab30182220 0x1068559566030444 0x5fc3fcff30386661 0x0bf87f9fe6070ccc

def z568 : W := mkw 0x49f404ddc37fafa9 0x093e809bb86ff5f5 0xfdfc00ffc3fffffb 0xffbf801ff87fffff

def z569 : W := mkw 0x01f0005083660500 0x003e000a106cc0a0 0x9dfc00f0c3ff8783 0xd3bf801e187ff0f0

def z570 : W := mkw 0x0400803020400440 0x0080100604080088 0x480000f030000660 0x0900001e060000cc

def z571 : W := mkw 0x0400001000400550 0x00800002000800aa 0xe0000000000007f8 0x1c000000000000ff

def z572 : W := mkw 0x0001822028000000 0x0000304405000000 0x0203c3003c000004 0x0040786007800000

def z573 : W := mkw 0x5df440ddc3eed7d1 0x0bbe881bb87ddafa 0xfdfc00ffc3fffffb 0xffbf801ff87fffff

def z574 : W := mkw 0x30bd1f07551fbaa8 0x8617a3e0eaa3f755 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z575 : W := mkw 0xb3fbffaa33b77800 0xd67f7ff54676ef00 0x1fffffff33fff803 0xe3ffffffe67fff00

def z576 : W := mkw 0x0000000000000000 0x0000000000000000 0xe400000000047ff8 0xbc80000000008fff

def z577 : W := mkw 0xb7fbff2233b77862 0xd6ff7fe44676ef0c 0x57ffff0033fff863 0xeaffffe0067fff0c

def z578 : W := mkw 0xe352208800000000 0x3c6a441100000000 0x0000000000000000 0x0000000000000000

def z579 : W := mkw 0x7bff7fdfd7ffffa9 0xcf7feffbfafffff5 0xffffffffffffffff 0xffffffffffffffff

def z580 : W := mkw 0xbffbf7b823f77c42 0xd7ff7ef7047eef88 0x17fffff003fff803 0xe2fffffe007fff00

def z581 : W := mkw 0x0800001100488781 0x01000002200910f0 0x8000000000000780 0x10000000000000f0

def z582 : W := mkw 0x1000400003a65000 0xc20008000074ca00 0x0000000003c00002 0x0000000000780000

def z583 : W := mkw 0x8f42ecba32f06462 0x51e85d97465e0c8c 0x4383fcf033c06062 0x08707f9e06780c0c

def z584 : W := mkw 0x10ad5f07559dfaa8 0x0215abe0eab3bf55 0xffffff0fffffffff 0xffffffe1ffffffff

def z585 : W := mkw 0x96a3ee72b9d47572 0x52d47dce573a8eae 0xffa3fff0ffc47ffe 0xbff47ffe1ff88fff

def z586 : W := mkw 0x000c110444018888 0x0001822088803111 0xfe3c0300fc07fffc 0xffc780601f80ffff

def z587 : W := mkw 0x000c1d065411a8a8 0x000183a0ca823515 0xe23c3f00fc07f9fc 0xfc4787e01f80ff3f

def z588 : W := mkw 0x23fb770002b06000 0x447f6ee000560c00 0x17ffff0003f86003 0x02ffffe0007f0c00

def z589 : W := mkw 0x00a0005081440500 0x0014000a102880a0 0x018000f003c00002 0x0030001e00780000

def z590 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0x17a3c3f003c47802 0xa2f4787e00788f00

def z591 : W := mkw 0xcff6e0fde3eec7c3 0x59fedc1fbc7dd8f8 0x9dffc0ffc3ff8783 0xd3bff81ff87ff0f0

def z592 : W := mkw 0x09400c9b12782620 0x01280193624f04c4 0x5fc03cff33f86663 0x0bf8079fe67f0ccc

def z593 : W := mkw 0x040cdd3774d9eee8 0x00819ba6ee9b3ddd 0xffffffffffffffff 0xffffffffffffffff

def z594 : W := mkw 0xe3ff3bcedc000000 0x3c7fe779db800000 0x007c3f0fcc000004 0x000f87e1f9800000

def z595 : W := mkw 0x3ffb771103ff7e62 0xc7ff6ee2207fefcc 0x57ffff0003fffe63 0xeaffffe0007fffcc

def z596 : W := mkw 0x00a18260a8000000 0x0014304c15000000 0x0183c0f000000000 0x0030781e00000000

def z597 : W := mkw 0x10a1024089041110 0x0214204811208222 0xfe200300fc047ffc 0xbfc400601f808fff

def z598 : W := mkw 0xbffbfffbbbff7f72 0xd7ff7fff777fefee 0xffffffffffffffff 0xffffffffffffffff

def z599 : W := mkw 0x8f42ecab32b86262 0x51e85d9566570c4c 0x4243fc0f30386061 0x08487f81e6070c0c

def z600 : W := mkw 0x33fb730001845000 0x067f6e6000308a00 0x17ffff0003c47802 0xa2ffffe000788f00

def z601 : W := mkw 0xffffffffffff7e62 0xffffffffffffefcc 0x5ffffffffffffe67 0xebffffffffffffcc

def z602 : W := mkw 0xcffefdfff7ffefeb 0x59ffdfbffefffdfd 0xffffffffffffffff 0xffffffffffffffff

def z603 : W := mkw 0x49f400cdc22a8281 0x093e8019b8455050 0x19fc00ffc03b8001 0x433f801ff8077000

def z604 : W := mkw 0x49fc15ddc37faf81 0x093f82bbb86ff5f0 0x9ffc3fffc3ffff83 0xf3ff87fff87ffff0

def z605 : W := mkw 0x32ab770001957800 0xc6556ee00032af00 0x17a3ff0003c47802 0xa2f47fe000788f00

def z606 : W := mkw 0x04008070a8400550 0x0080100e150800aa 0xfe2003f0fc047ffc 0xbfc4007e1f808fff

def z607 : W := mkw 0x41f000c880000000 0x083e001910000000 0x018000f000000000 0x0030001e00000000

def z608 : W := mkw 0x0000001000400400 0x0000000200080080 0x1d8000f003c00602 0x03b0001e007800c0

def z609 : W := mkw 0xc00c9deffc19aaa8 0x380193bdff833555 0xfe7c3ffffc3ffffd 0xffcf87ffff87ffff

def z610 : W := mkw 0x00081d031419aaa8 0x000103a062833555 0xe6003f003c3ffffd 0xfcc007e00787ffff

def z611 : W := mkw 0x4df4c0fde3eec7c1 0x09be981fbc7dd8f8 0xdfffc0fff3ffe7e3 0xdbfff81ffe7ffcfc

def z612 : W := mkw 0x834ebdaf7419aaa8 0x1069d7b5ee833555 0xfffffffffc3ffffd 0xffffffffff87ffff

def z613 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0xa1a3c3f0cfc4199e 0xb434787e19f88333

def z614 : W := mkw 0x30b9170001173800 0x861722e00022e700 0x167c3f00003ff801 0xe2cf87e00007ff00

def z615 : W := mkw 0xa20a390214000000 0x3441472042800000 0x00003c0000000000 0x0000078000000000

def z616 : W := mkw 0x0004000440000000 0x0000800088000000 0x187c000fc0000000 0x030f8001f8000000

def z617 : W := mkw 0x49f400dcc3660501 0x093e801b986cc0a0 0x19fc00ffc3c00002 0x033f801ff8780000

def z618 : W := mkw 0xe3ffbbeffc088280 0x3c7ff77dff811050 0x9ffffffffc3f8785 0xd3ffffffff87f0f0

def z619 : W := mkw 0x7bfb77d883f77d01 0xcf7f6efb107eefa0 0x17fffff003fff803 0xe2fffffe007fff00

def z620 : W := mkw 0x1400441003f77d50 0xc2800882007eefaa 0xe400000003fffffb 0xfc800000007fffff

def z621 : W := mkw 0x40040044c0008181 0x0800800898001030 0x80000000c0000180 0x1000000018000030

def z622 : W := mkw 0xf3ffffefffbffaa8 0xfe7ffffdfff7ff55 0xffffffffffffffff 0xffffffffffffffff

def z623 : W := mkw 0xe3ffbfeefc112828 0x3c7ff7fddf822505 0x7bfffffffc00787c 0x2f7fffffff800f0f

def z624 : W := mkw 0x1400401001c45550 0x0280080200388aaa 0x0000000003c00002 0x0000000000780000

def z625 : W := mkw 0x8f42acbb32782662 0x51e85597664f04cc 0x48403cff30380661 0x0908079fe60700cc

def z626 : W := mkw 0x860efd277499eaea 0x50c1dfa4ee933d5d 0xfe7fff0ffc3ffffd 0xffcfffe1ff87ffff

def z627 : W := mkw 0x0000000100080200 0x0000000020010040 0x1c40000f00380601 0x03880001e00700c0

def z628 : W := mkw 0x220b330000000000 0x0441666000000000 0x0203ff0000000000 0x00407fe000000000

def z629 : W := mkw 0x00000c0310182220 0x0000018062030444 0x00403c0f00380001 0x00080781e0070000

def z630 : W := mkw 0x1401c22028805050 0x0280384405100a0a 0x0003c00000000000 0x0000780000000000

def z631 : W := mkw 0x08040015436e8781 0x01008002a86dd0f0 0x9c7c000fc3ff8783 0xd38f8001f87ff0f0

def z632 : W := mkw 0x480c1ddfd459afa9 0x090183bbfa8b35f5 0xfe7c3ffffc3ffffd 0xffcf87ffff87ffff

def z633 : W := mkw 0xf7fffffffdddfff8 0x3effffffffbbbfff 0xffffffffffffffff 0xffffffffffffffff

def z634 : W := mkw 0x10a1425081c45500 0x0214284a10388aa0 0x9fa3c3f0c3c47f82 0xb3f4787e18788ff0

def z635 : W := mkw 0x0c004c1312f86662 0x41800982625f0ccc 0x5e403c0f33f86663 0x0bc80781e67f0ccc

def z636 : W := mkw 0x49f4008d432e8281 0x093e8011a865d050 0x15fc000f03ff8003 0xc2bf8001e07ff000

def z637 : W := mkw 0xab5a3d8b123b2a22 0xd56b47b162476544 0x005c3c0f003b8001 0x400b8781e0077000

def z638 : W := mkw 0x00a0000001040000 0x0014000000208000 0x15a0000003c40002 0x82b4000000788000

def z639 : W := mkw 0x0742e43022f06440 0x40e85c86045e0c88 0x5fc3fcf033f86663 0x0bf87f9e067f0ccc

def z640 : W := mkw 0x0d40449902f86662 0x41a80893205f0ccc 0x5dc000ff03f86663 0x0bb8001fe07f0ccc

def z641 : W := mkw 0x00a0004080000000 0x0014000810000000 0x19a000f0c0000000 0x0334001e18000000

def z642 : W := mkw 0x00000001000882a8 0x0000000020011055 0xe0000000000007f8 0x1c000000000000ff

def z643 : W := mkw 0x000404054019aaa8 0x00008080a8033555 0xfc7c000fc03ffff9 0xff8f8001f807ffff

def z644 : W := mkw 0x3203620000805000 0xc6406c4000100a00 0x0003c00000000000 0x0000780000000000

def z645 : W := mkw 0x4c0480fde84887d1 0x0980901fbd0910fa 0xe80000fffc0007fc 0x1d00001fff8000ff

def z646 : W := mkw 0x4df480fdeb6e87d1 0x09be901fbd6dd0fa 0xfdfc00ffffff87ff 0xdfbf801ffffff0ff

def z647 : W := mkw 0xe3fe39ced4000000 0x3c7fc739da800000 0x19fc3cffc0000000 0x033f879ff8000000

def z648 : W := mkw 0x400400ccc0000000 0x0800801998000000 0x080000ffc0000000 0x0100001ff8000000

def z649 : W := mkw 0x33fb7f0217b77828 0xc67f6fe042f6ef05 0x77ffff003ffff87f 0xeeffffe007ffff0f

def z650 : W := mkw 0x33fb730003a65000 0xc67f6e600074ca00 0x13ffff0003c00002 0x027fffe000780000

def z651 : W := mkw 0x00081d0214112828 0x000103a042822505 0x767c3f003c3ff87d 0xeecf87e00787ff0f

def z652 : W := mkw 0x00040c075018a2a0 0x00008180ea031454 0xde7c3c0ff03fe7e1 0xdbcf8781fe07fcfc

def z653 : W := mkw 0x73ff7744cfb77800 0xee7feee899f6ef00 0x17ffff00cffff807 0xe2ffffe019ffff00

def z654 : W := mkw 0x14a9d770a9d57d50 0x02953aee153aafaa 0xfffffff0ffffffff 0xfffffffe1fffffff

def z655 : W := mkw 0xcb562c8f523aa2a3 0x596ac591ea475454 0x005c3c0f003b8001 0x400b8781e0077000

def z656 : W := mkw 0xa34bbbaa3c000000 0x3469777547800000 0x1bc3ffff3c000004 0x03787fffe7800000

def z657 : W := mkw 0x49f400ddc2680600 0x093e801bb84d00c0 0x1dfc00ffc3f80603 0x03bf801ff87f00c0

def z658 : W := mkw 0x8ff2ecbb33fe6662 0x51fe5d97667fcccc 0x5ffffcff33ffe663 0xcbffff9fe67ffccc

def z659 : W := mkw 0x40b40045c10e8381 0x08168008b821d070 0x9c7c000fc03f8781 0xd38f8001f807f0f0

def z660 : W := mkw 0xb60bfb223c805050 0x36c17f6447900a0a 0x6203ff003c00787c 0x2c407fe007800f0f

def z661 : W := mkw 0xf7fffbeefc805050 0x3effff7ddf900a0a 0x7bfffffffc00787c 0x2f7fffffff800f0f

def z662 : W := mkw 0xe7fffbfefcc04440 0x3cffff7fdf980888 0x5fffffffffc06666 0x0bfffffffff80ccc

def z663 : W := mkw 0xeff3eefbbaf86662 0x7dfe7ddf775f0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z664 : W := mkw 0xe3ffbbfefd440500 0x3c7ff77fdfa880a0 0x9fffffffffc40786 0x93fffffffff880f0

def z665 : W := mkw 0x4154008c40000000 0x082a801188000000 0x005c000f00000000 0x000b8001e0000000

def z666 : W := mkw 0x00000c0310182220 0x0000018062030444 0xfe603f0ffc3c7ffd 0xbfcc07e1ff878fff

def z667 : W := mkw 0x14a1c23021c45440 0x0294384604388a88 0x5fa3c3f033c47e62 0xabf4787e06788fcc

def z668 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0x1ba3c3f0ffc00006 0x0374787e1ff80000

def z669 : W := mkw 0xbbfb7f8b13bf7a22 0xd77f6ff16277ef44 0x17ffff0f03fff803 0xe2ffffe1e07fff00

def z670 : W := mkw 0x0400c070a8c04550 0x0080180e151808aa 0xff83c0f0ffc067fe 0x1ff0781e1ff80cff

def z671 : W := mkw 0x000c1d0754182220 0x000183a0ea830444 0x5e7c3f0ffc386665 0x0bcf87e1ff870ccc

def z672 : W := mkw 0xbff3eebb33fe7662 0xd7fe7dd7667fcecc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z673 : W := mkw 0x0000040002332800 0xc000008000466500 0x00000000003b8001 0x4000000000077000

def z674 : W := mkw 0xa2abbb62bc000000 0x3455776c57800000 0x1ba3fff0fc000004 0x03747ffe1f800000

def z675 : W := mkw 0x800088223c000000 0x3000110447800000 0x000000003c000004 0x0000000007800000

def z676 : W := mkw 0x1000000001071800 0x820000000020e300 0x0000000000079800 0xe00000000000f300

def z677 : W := mkw 0x2018110000030800 0x8403022000006100 0x001c000000038000 0x4003800000007000

def z678 : W := mkw 0x8602ec3230d06462 0x50c05d86461a0c8c 0x5f83fcf033c06662 0x0bf07f9e06780ccc

def z679 : W := mkw 0x33f3620003a65000 0xc67e6c400074ca00 0x17a3c30003c47802 0xa2f4786000788f00

def z680 : W := mkw 0x33f3660003b67000 0xc67e6cc00076ce00 0x17c3fc0003f86003 0x02f87f80007f0c00

def z681 : W := mkw 0xebffbfffff7fafa9 0x3d7ff7ffffeff5f5 0xffffffffffffffff 0xffffffffffffffff

def z682 : W := mkw 0x9603ee2238907072 0x52c07dc447120e0e 0x6203ff003c00787c 0x2c407fe007800f0f

def z683 : W := mkw 0x8c0c9dbf7459aeea 0x118193b7ee8b35dd 0xfe7c3ffffc3ffffd 0xffcf87ffff87ffff

def z684 : W := mkw 0x04a08070a9440550 0x0094100e152880aa 0xfda000f0ffc407fe 0x9fb4001e1ff880ff

def z685 : W := mkw 0xe7ffffeefc906062 0x7cfffffddf920c0c 0x5bfffffffc006064 0x0b7fffffff800c0c

def z686 : W := mkw 0x08000001022a8281 0x0100000020455050 0x00000000003b8001 0x4000000000077000

def z687 : W := mkw 0x0000080214000028 0x0000010042800005 0x600000003c00007c 0x0c0000000780000f

def z688 : W := mkw 0x00081d0310192a20 0x000103a062032544 0x5e7c3f0f303ffe61 0xebcf87e1e607ffcc

def z689 : W := mkw 0x30bd130445079888 0x8617a26088a0f311 0xa03c0300cc07999c 0xf40780601980f333

def z690 : W := mkw 0x0400c02020804040 0x0080180404100808 0x4203c00030006060 0x0840780006000c0c

def z691 : W := mkw 0xcbf62cdfd37ea7a3 0x597ec59bfa6fd4f4 0x9dfc3cffc3ff8783 0xd3bf879ff87ff0f0

def z692 : W := mkw 0x1000400001845000 0x0200080000308a00 0x0400000003c47802 0xa080000000788f00

def z693 : W := mkw 0x000c1d075419aaa8 0x000183a0ea833555 0x625c3f0f3c3bf87d 0x6c4b87e1e7877f0f

def z694 : W := mkw 0x5df1c2f8abe65551 0x0bbe385f157ccaaa 0x0183c0f003c00002 0x0030781e00780000

def z695 : W := mkw 0xc9f488ffff6e8781 0x393e911fffedd0f0 0x9dfc00ffffff8787 0xd3bf801ffffff0f0

def z696 : W := mkw 0x01f0000003260000 0x003e00000064c000 0x0180000003c00002 0x0030000000780000

def z697 : W := mkw 0xeffffbfefee04442 0x7dffff7fdfdc0888 0x1bffffffffc00006 0x037ffffffff80000

def z698 : W := mkw 0x3009130000011800 0x8601226000002300 0x0000030000001800 0x2000006000000300

def z699 : W := mkw 0x000c1d0654112800 0x000183a0ca822500 0x1e7c3f0ffc3ff805 0xe3cf87e1ff87ff00

def z700 : W := mkw 0x8f42e8bb32e84662 0x51e85d17665d08cc 0x4983c0ff33c00662 0x0930781fe67800cc

def z701 : W := mkw 0x034e7d0756b9eaa8 0x4069cfa0ead73d55 0xffffff0fffffffff 0xffffffe1ffffffff

def z702 : W := mkw 0x63ff3344cc000000 0x2c7fe66899800000 0x13ffff00cc000004 0x027fffe019800000

def z703 : W := mkw 0xcc0488fffc480662 0x3980911fff8900cc 0x480000fffc000664 0x0900001fff8000cc

def z704 : W := mkw 0xe35fbbae7c000000 0x3c6bf775cf800000 0x025fff0f3c000004 0x004bffe1e7800000

def z705 : W := mkw 0x09e000d9836c0700 0x013c001b306d80e0 0x9de000ffc3fc0783 0x93bc001ff87f80f0

def z706 : W := mkw 0x61fd13cccc000000 0x2c3fa27999800000 0x19fc03ffcc000004 0x033f807ff9800000

def z707 : W := mkw 0xf3fb778803b77800 0xfe7f6ef10076ef00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z708 : W := mkw 0xe3ffbbeefc010800 0x3c7ff77ddf802100 0x1bfffffffc079804 0xe37fffffff80f300

def z709 : W := mkw 0x8342a8aa32200000 0x1068551546440000 0x1fc3fcff33f80003 0x03f87f9fe67f0000

def z710 : W := mkw 0xc3f6a8eefc000000 0x387ed51ddf800000 0x1bfffcfffc000004 0x037fff9fff800000

def z711 : W := mkw 0x49f81dda97772d29 0x093f03bb52eee5a5 0x63803ff03fc0787e 0x2c7007fe07f80f0f

def z712 : W := mkw 0x4df400ddc36e87d1 0x09be801bb86dd0fa 0xfdfc00ffc3ff87fb 0xdfbf801ff87ff0ff

def z713 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0xdffc00fff3ffe7e3 0xdbff801ffe7ffcfc

def z714 : W := mkw 0xe35eb9ae74000000 0x3c6bd735ce800000 0x01dffcff00000000 0x003bff9fe0000000

def z715 : W := mkw 0x01f0008803260000 0x003e00110064c000 0x1dfc00ff03ff8003 0xc3bf801fe07ff000

def z716 : W := mkw 0x834ab9aa34000000 0x1069573546800000 0x1bc3ffff3c000004 0x03787fffe7800000

def z717 : W := mkw 0x83e3aaaa30000000 0x107c755546000000 0x1be3ffff30000000 0x037c7fffe6000000

def z718 : W := mkw 0x60bd1344cd060101 0x2c17a26899a0c020 0x003c0300cc000004 0x0007806019800000

def z719 : W := mkw 0x00a18270a9440500 0x0014304e152880a0 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z720 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x1dc3fcff03f80603 0x03b87f9fe07f00c0

def z721 : W := mkw 0x09f000d9836e0700 0x013e001b306dc0e0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z722 : W := mkw 0x60bd9b66fc000000 0x2c17b36cdf800000 0x1bfffffffc000004 0x037fffffff800000

def z723 : W := mkw 0x8f42e8bb32e84662 0x51e85d17665d08cc 0x5bc3fcff33c00662 0x0b787f9fe67800cc

def z724 : W := mkw 0x33f76a0757aed2a8 0xc67eed40eaf5da55 0xe983c00fffc007fe 0x1d307801fff800ff

def z725 : W := mkw 0x834eb9ae74018888 0x1069d735ce803111 0xbbfffffffc07999c 0xf77fffffff80f333

def z726 : W := mkw 0x70bd1344cd041000 0x2e17a26899a08200 0x003c0300cc041804 0xa007806019808300

def z727 : W := mkw 0x63ff33cccc000000 0x2c7fe67999800000 0x1bffffffcc000004 0x037ffffff9800000

def z728 : W := mkw 0xd004cceeffb77800 0xfa00999ddff6ef00 0x0c0000fffffff807 0xe180001fffffff00

def z729 : W := mkw 0xf75e799e55c45550 0x3eebcf33cab88aaa 0xe45c3c0f03c47ffa 0xbc8b8781e0788fff

def z730 : W := mkw 0x7a0f77ddc0d9ff81 0xcf41eefbb81b3ff0 0x8a03ffffc0007f80 0x31407ffff8000ff0

def z731 : W := mkw 0x13eb770003b57800 0x427d6ee00076af00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z732 : W := mkw 0xe3ffbbeefc008080 0x3c7ff77ddf801010 0x9bfffffffc078184 0xd37fffffff80f030

def z733 : W := mkw 0xe3ffbbeefd040000 0x3c7ff77ddfa08000 0x1fffffffffc40006 0x83fffffffff88000

def z734 : W := mkw 0x8f52ecbb32fa6662 0x51ea5d97665f4ccc 0x5fdffcff33fbe663 0x4bfbff9fe67f7ccc

def z735 : W := mkw 0x13f3660003b67000 0x427e6cc00076ce00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z736 : W := mkw 0x41f400ddc14c8780 0x083e801bb82990f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z737 : W := mkw 0x8f42e8ba32e04442 0x51e85d17465c0888 0x5fc3fcff33c06662 0x0bf87f9fe6780ccc

def z738 : W := mkw 0x10a54a07558cd2a8 0x0214a940eab19a55 0xffa3c30fffc47ffe 0xbff47861fff88fff

def z739 : W := mkw 0x275ab570aa732d50 0xc4eb56ae154e65aa 0xe85c3cf0fc3b87fd 0x5d0b879e1f8770ff

def z740 : W := mkw 0x0c00441102f96e62 0x41800882205f2dcc 0x4400000003fffe63 0xe8800000007fffcc

def z741 : W := mkw 0x1ca146518bfc7772 0x439428ca317f8eee 0xe4200300cffc7fff 0xbc84006019ff8fff

def z742 : W := mkw 0xa3fbbbaa3c000000 0x347f777547800000 0x1bffffff3c000004 0x037fffffe7800000

def z743 : W := mkw 0x8c0488bf704886e2 0x11809117ee0910dc 0xc80000fff00007e0 0x1900001ffe0000fc

def z744 : W := mkw 0x8f4ef1bc66e1ccca 0x51e9de378cdc3999 0xa1bfc3f0cfc7999e 0xf437f87e19f8f333

def z745 : W := mkw 0x235a750002b36800 0xc46b4ea000566d00 0x01dffc0003fb8003 0x403bff80007f7000

def z746 : W := mkw 0xbcb99bbb314f1e62 0x979733776629e3cc 0x483c03ff30079e60 0xe907807fe600f3cc

def z747 : W := mkw 0xc6b6ec66f196e1e3 0x58d6dd8cde32dc3c 0xc23ffc00f007e1e0 0xd847ff801e00fc3c

def z748 : W := mkw 0x8f42ecba32f06442 0x51e85d97465e0c88 0x1fc3fcff33f86003 0x03f87f9fe67f0c00

def z749 : W := mkw 0x79f502ddc36e9781 0x8f3ea05bb86dd2f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z750 : W := mkw 0x48b400ddc36e8781 0x0916801bb86dd0f0 0x8c3c00ffc3ff8783 0xd187801ff87ff0f0

def z751 : W := mkw 0x49f400cdc32e8281 0x093e8019b865d050 0x1dfc00ffc3ff8003 0xc3bf801ff87ff000

def z752 : W := mkw 0x10a9570003b77800 0xc2152ae00076ef00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z753 : W := mkw 0x33fb330003271800 0x867f66600064e300 0x17ffff0003ff9803 0xe2ffffe0007ff300

def z754 : W := mkw 0x0800441102f86600 0x41000882205f0cc0 0x0400000003f86603 0x00800000007f0cc0

def z755 : W := mkw 0x93e3aaeab9041110 0x127c755d57208222 0xbbe3fffffc04199c 0xb77c7fffff808333

def z756 : W := mkw 0x1c00441103ffffe3 0xc3800882207ffffc 0xc400000003ffffe3 0xf8800000007ffffc

def z757 : W := mkw 0x23fb770003b66000 0x447f6ee00076cc00 0x17ffff0003ffe003 0xc2ffffe0007ffc00

def z758 : W := mkw 0xcc0488fffc4887e3 0x3980911fff8910fc 0xc80000fffc0007e4 0x1900001fff8000fc

def z759 : W := mkw 0xebffbbeefe200002 0x7d7ff77ddfc40000 0x1bfffffffc000004 0x037fffffff800000

def z760 : W := mkw 0x48a400ddc14c8781 0x0914801bb82990f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z761 : W := mkw 0x9be32ecb9b3c3332 0x537c65d973678666 0xa0603f0fcc3c199d 0xb40c07e1f9878333

def z762 : W := mkw 0x1c00441103ff7f72 0xc3800882207fefee 0xe400000003fffffb 0xfc800000007fffff

def z763 : W := mkw 0xaa0bbb333f6e8781 0x3541776667edd0f0 0x8603ff003fff8787 0xd0c07fe007fff0f0

def z764 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0xfdfc00ffffff87ff 0xdfbf801ffffff0ff

def z765 : W := mkw 0x495400ddc36e8781 0x092a801bb86dd0f0 0x8c5c00ffc3ff8783 0xd18b801ff87ff0f0

def z766 : W := mkw 0xe3f3a6e9a819aaa8 0x3c7e74dd35033555 0xe583c0f0003ffff9 0xfcb0781e0007ffff

def z767 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0xffc3fcff33fc7ffb 0xbff87f9fe67f8fff

def z768 : W := mkw 0x0000882230000000 0x0000110446000000 0x1bc3fcff30000000 0x03787f9fe6000000

def z769 : W := mkw 0x41f400ccc3268181 0x083e80199864d030 0x9dfc00ffc3ff8183 0xd3bf801ff87ff030

def z770 : W := mkw 0xc80488fffc4887a9 0x3900911fff8910f5 0xe80000fffc0007fc 0x1d00001fff8000ff

def z771 : W := mkw 0x5d55c2ad6aaad2d1 0x0baab855ad555a5a 0x625fc30f3c3bf87d 0x6c4bf861e7877f0f

def z772 : W := mkw 0xe34fbbeefc000000 0x3c69f77ddf800000 0x1bc3fffffc000004 0x03787fffff800000

def z773 : W := mkw 0x8b42ecbb32f86600 0x51685d97665f0cc0 0x1fc3fcff33f86603 0x03f87f9fe67f0cc0

def z774 : W := mkw 0x3cb9571103ff7e62 0xc7972ae2207fefcc 0x443c030003fffe63 0xe8878060007fffcc

def z775 : W := mkw 0x73fb77408bb77800 0xee7f6ee81176ef00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z776 : W := mkw 0xe3ffbbeefd060101 0x3c7ff77ddfa0c020 0x1bfffffffc000004 0x037fffffff800000

def z777 : W := mkw 0x8f42e8bb32e84640 0x11e85d17665d08c8 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z778 : W := mkw 0x0c00441102fae6e3 0x41800882205f5cdc 0x4400000003fbe663 0x48800000007f7ccc

def z779 : W := mkw 0xb3fbbbaa31071800 0x967f77754620e300 0x1bffffff30079800 0xe37fffffe600f300

def z780 : W := mkw 0xb20bff2230917800 0xd6417fe446122f00 0x0203ff0030007800 0x20407fe006000f00

def z781 : W := mkw 0x32bb770003b77800 0xc6576ee00076ef00 0x063fff0003fff803 0xe0c7ffe0007fff00

def z782 : W := mkw 0x0c00441103fe6662 0x41800882207fcccc 0x4400000003ffe663 0xc8800000007ffccc

def z783 : W := mkw 0xdff3e2f8abe65553 0x5bfe7c5f157ccaaa 0x0183c0f003c00002 0x0030781e00780000

def z784 : W := mkw 0x37fb770003b77850 0xc6ff6ee00076ef0a 0x77ffff0003fff87b 0xeeffffe0007fff0f

def z785 : W := mkw 0xf3ffbbeefd061000 0xbe7ff77ddfa0c200 0x1bfffffffc000004 0x037fffffff800000

def z786 : W := mkw 0x1405c2256888d2d0 0x0280b844ad111a5a 0xfe7fc30ffc3ffffd 0xffcff861ff87ffff

def z787 : W := mkw 0xe3f7aaeefc000000 0x3c7ef55ddf800000 0x1bc3fcfffc000004 0x03787f9fff800000

def z788 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x1ddc00ff03fb8603 0x43bb801fe07f70c0

def z789 : W := mkw 0xe3ffbbeefc010808 0x3c7ff77ddf802101 0x3bfffffffc00181c 0x277fffffff800303

def z790 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x5fe3ffff33fc7e63 0xabfc7fffe67f8fcc

def z791 : W := mkw 0x494400ddc2688781 0x0928801bb84d10f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z792 : W := mkw 0x60bd1344cd078989 0x2c17a26899a0f131 0xa03c0300cc07999c 0xf40780601980f333

def z793 : W := mkw 0x33fb770007b77808 0xc67f6ee000f6ef01 0x37ffff000ffff81f 0xe6ffffe001ffff03

def z794 : W := mkw 0x834ab9aa30000000 0x1069573546000000 0x1bffffff30000000 0x037fffffe6000000

def z795 : W := mkw 0x14b1c270a9c65550 0x0296384e1538caaa 0xffbfc3f0ffc7fffe 0xfff7f87e1ff8ffff

def z796 : W := mkw 0xb60bff223491786a 0xd6c17fe446922f0d 0x6203ff003c00787c 0x2c407fe007800f0f

def z797 : W := mkw 0xa3f3aaaa30000000 0x147e755546000000 0x1bc3fcff30000000 0x03787f9fe6000000

def z798 : W := mkw 0x495400ddc26a8781 0x092a801bb84d50f0 0x9ddc00ffc3fb8783 0x53bb801ff87f70f0

def z799 : W := mkw 0x83efbbeefc000000 0x107df77ddf800000 0x1bfffffffc000004 0x037fffffff800000

def z800 : W := mkw 0x33fb770001957800 0x067f6ee00032af00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z801 : W := mkw 0x1c00441103fdfffa 0x43800882207fbfff 0xe400000003fffffb 0xfc800000007fffff

def z802 : W := mkw 0x335b770003b77800 0xc66b6ee00076ef00 0x065fff0003fff803 0xe0cbffe0007fff00

def z803 : W := mkw 0x6cbd5755cef86662 0x6d97aaeab9df0ccc 0x443c0300cff86667 0x0887806019ff0ccc

def z804 : W := mkw 0x0944009d42688680 0x01288013a84d10d0 0x1ddc00ff03fb8603 0x43bb801fe07f70c0

def z805 : W := mkw 0xe3ffbbeefc018888 0x3c7ff77ddf803111 0x1bfffffffc038004 0x437fffffff807000

def z806 : W := mkw 0x0c00441103fe6763 0x41800882207fccec 0x4400000003f86663 0x08800000007f0ccc

def z807 : W := mkw 0xc3f6a8eef1068181 0x187ed51dde20d030 0x9bfffcfff0078180 0xd37fff9ffe00f030

def z808 : W := mkw 0xcc0488fffc4887d1 0x3980911fff8910fa 0xe80000fffc0007fc 0x1d00001fff8000ff

def z809 : W := mkw 0x8c0488fffc4887fa 0x1180911fff8910ff 0xe80000fffc0007fc 0x1d00001fff8000ff

def z810 : W := mkw 0x33fb774083b77800 0xc67f6ee81076ef00 0x1ffffff0c3fff803 0xe3fffffe187fff00

def z811 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x5fffff0033fffe63 0xebffffe0067fffcc

def z812 : W := mkw 0x10a1425081c45500 0x0214284a10388aa0 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z813 : W := mkw 0xe3f7aaeef8000000 0x3c7ef55ddf000000 0x1bfffcfff0000000 0x037fff9ffe000000

def z814 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x1ffffffffc047804 0xa3ffffffff808f00

def z815 : W := mkw 0xcf52ecbb32fa6663 0x59ea5d97665f4ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z816 : W := mkw 0x0940009902680600 0x01280013204d00c0 0x1dfc00ff03ff8603 0xc3bf801fe07ff0c0

def z817 : W := mkw 0x73fb774083b77901 0xce7f6ee81076ef20 0x17ffff0003fff803 0xe2ffffe0007fff00

def z818 : W := mkw 0x41fd9beefc000000 0x083fb37ddf800000 0x1bfffffffc000004 0x037fffffff800000

def z819 : W := mkw 0x8b42acbb32782622 0x51685597664f04c4 0x1fc3fcff33f80603 0x03f87f9fe67f00c0

def z820 : W := mkw 0x4cb44455c3fee7e3 0x4996888ab87fdcfc 0xc43c0000c3ffe7e3 0xd8878000187ffcfc

def z821 : W := mkw 0x1800441103ffffa9 0xc3000882207ffff5 0xe400000003fffffb 0xfc800000007fffff

def z822 : W := mkw 0x000c992674000000 0x00019324ce800000 0x1bfffffffc000004 0x037fffffff800000

def z823 : W := mkw 0xa20bbbaa3c000000 0x3441777547800000 0x0a03ffff3c000004 0x01407fffe7800000

def z824 : W := mkw 0x0342648802b06000 0x40684c9100560c00 0x1fc3fcff03f86003 0x03f87f9fe07f0c00

def z825 : W := mkw 0x0c00cc3332f86662 0x41801986665f0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z826 : W := mkw 0x59f502ddcb6e9791 0x0b3ea05bb96dd2f2 0xfffc03ffffffffff 0xffff807fffffffff

def z827 : W := mkw 0xbff3e2f8abe65552 0xd7fe7c5f157ccaaa 0x0183c0f003c00002 0x0030781e00780000

def z828 : W := mkw 0x8b42ecab32b86222 0x51685d9566570c44 0x1fc3fcff33f86003 0x03f87f9fe67f0c00

def z829 : W := mkw 0x8c00cc3332f86662 0x51801986665f0ccc 0x4400000033f86663 0x08800000067f0ccc

def z830 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x17c3fcff03f86003 0x02f87f9fe07f0c00

def z831 : W := mkw 0x960bff223c91787a 0x52c17fe447922f0f 0x6203ff003c00787c 0x2c407fe007800f0f

def z832 : W := mkw 0x83f2a8aa33260000 0x107e55154664c000 0x1ffffcff33ff8003 0xc3ffff9fe67ff000

def z833 : W := mkw 0x49f400ddc36e0600 0x093e801bb86dc0c0 0x1dfc00ffc3ff8603 0xc3bf801ff87ff0c0

def z834 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0xdfe3fcfff3fc67e3 0x9bfc7f9ffe7f8cfc

def z835 : W := mkw 0x0c00441102f96e6a 0x41800882205f2dcd 0x6400000003f87e7b 0x2c800000007f0fcf

def z836 : W := mkw 0x23fa750003b76800 0xc47f4ea00076ed00 0x17fffc0003ffe003 0xc2ffff80007ffc00

def z837 : W := mkw 0x7ff3e2f8abe65551 0xcffe7c5f157ccaaa 0x0183c0f003c00002 0x0030781e00780000

def z838 : W := mkw 0x335a750003b77800 0xc66b4ea00076ef00 0x17dffc0003fff803 0xe2fbff80007fff00

def z839 : W := mkw 0x8f42a8bb32680662 0x11e85517664d00cc 0x5fc3fcff33f80663 0x0bf87f9fe67f00cc

def z840 : W := mkw 0xe3ffbbeefc008181 0x3c7ff77ddf801030 0x9bfffffffc000184 0x137fffffff800030

def z841 : W := mkw 0x0800441103fee781 0x41000882207fdcf0 0x8400000003ffe783 0xd0800000007ffcf0

def z842 : W := mkw 0xe3ffbbeeff268181 0x3c7ff77ddfe4d030 0x9fffffffffff8187 0xd3fffffffffff030

def z843 : W := mkw 0x74b1c270a9c45550 0x2e96384e15388aaa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z844 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x19fffcffc0000000 0x033fff9ff8000000

def z845 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0xbbfffffffc04199c 0xb77fffffff808333

def z846 : W := mkw 0x360bff223c917878 0xc6c17fe447922f0f 0x6203ff003c00787c 0x2c407fe007800f0f

def z847 : W := mkw 0x8346a8ae74000000 0x1068d515ce800000 0x1bc3fcfffc000004 0x03787f9fff800000

def z848 : W := mkw 0x8342e8aa32a04000 0x50685d1546540800 0x1bc3fcff33c00002 0x03787f9fe6780000

def z849 : W := mkw 0x13f2640003b77800 0xc27e4c800076ef00 0x17fffc0003fff803 0xe2ffff80007fff00

def z850 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x13ffffff00000000 0x027fffffe0000000

def z851 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x5ffffffffc006664 0x0bffffffff800ccc

def z852 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x45c3fcff03f86663 0x08b87f9fe07f0ccc

def z853 : W := mkw 0x49f400ddc76e8789 0x093e801bb8edd0f1 0xbdfc00ffcfff879f 0xd7bf801ff9fff0f3

def z854 : W := mkw 0x8742ecba30d06462 0x50e85d97461a0c8c 0x5fc3fcff33c06662 0x0bf87f9fe6780ccc

def z855 : W := mkw 0x41f400dcc3660500 0x083e801b986cc0a0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z856 : W := mkw 0x235a750002b36800 0xc46b4ea000566d00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z857 : W := mkw 0x09f4009d436e8680 0x013e8013a86dd0d0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z858 : W := mkw 0x8f42ecbb32f8e6ea 0x51e85d97665f1cdd 0xffc3fcff33f867fb 0x1ff87f9fe67f0cff

def z859 : W := mkw 0x1401c23028c05450 0x0280384605180a8a 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z860 : W := mkw 0x73fb77c883b77800 0xce7f6ef91076ef00 0x17fffff003fff803 0xe2fffffe007fff00

def z861 : W := mkw 0xe3f3aaeab8000000 0x3c7e755d57000000 0x01c3fcff00000000 0x00387f9fe0000000

def z862 : W := mkw 0x49f400ddcb6e8791 0x093e801bb96dd0f2 0xbdfc00ffcfff879f 0xd7bf801ff9fff0f3

def z863 : W := mkw 0xb60bff2238917872 0xd6c17fe447122f0e 0x6203ff003c00787c 0x2c407fe007800f0f

def z864 : W := mkw 0x04089570a8512d50 0x008112ae150a25aa 0xfe7c3ff0fc3ffffd 0xffcf87fe1f87ffff

def z865 : W := mkw 0x0342640002b06000 0x40684c8000560c00 0x17fffc0003ffe003 0xc2ffff80007ffc00

def z866 : W := mkw 0x0d40ccbb32f86660 0x01a81997665f0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z867 : W := mkw 0xe3ffbbeefc000028 0x3c7ff77ddf800005 0x7bfffffffc00007c 0x0f7fffffff80000f

def z868 : W := mkw 0x0008550000916800 0x00010aa000122d00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z869 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0xf7ffff0003fffffb 0xfeffffe0007fffff

def z870 : W := mkw 0xe35e3d8f563baaa8 0xfc6bc7b1eac77555 0x005c3c0f003b8001 0x400b8781e0077000

def z871 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0xfbfffffffc0007fc 0x1f7fffffff8000ff

def z872 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x1bc3fcff33f80003 0x03787f9fe67f0000

def z873 : W := mkw 0xaf52ecbb32fa6662 0xd5ea5d97665f4ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z874 : W := mkw 0xc342a8eab8000000 0x3868551d57000000 0x1bc3fcff30000000 0x03787f9fe6000000

def z875 : W := mkw 0xbbfb778803b77802 0xd77f6ef10076ef00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z876 : W := mkw 0xebf620ddc36e8781 0x3d7ec41bb86dd0f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z877 : W := mkw 0x8f42ecbb32f96e6a 0x51e85d97665f2dcd 0x7fc3fcff33f87e7b 0x2ff87f9fe67f0fcf

def z878 : W := mkw 0xeb5e3d8f5639aaaa 0x7d6bc7b1eac73555 0x005c3c0f003b8001 0x400b8781e0077000

def z879 : W := mkw 0x14addf77fdddfff8 0x0295bbeeffbbbfff 0x01dffcff03fb8003 0x403bff9fe07f7000

def z880 : W := mkw 0x49f4009d436e8681 0x093e8013a86dd0d0 0x1dfc00ff03ff8603 0xc3bf801fe07ff0c0

def z881 : W := mkw 0x09f00099036e8781 0x013e0013206dd0f0 0x9dfc00ff03ff8783 0xd3bf801fe07ff0f0

def z882 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x17dffc0003fbe003 0x42fbff80007f7c00

def z883 : W := mkw 0xfff3e2f8abe65551 0x3ffe7c5f157ccaaa 0x0183c0f003c00002 0x0030781e00780000

def z884 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x49c3fcff33f80663 0x09387f9fe67f00cc

def z885 : W := mkw 0x0400441100d86660 0x00800882201b0ccc 0x4400000003f86663 0x08800000007f0ccc

def z886 : W := mkw 0x00040c075018a2a0 0x00008180ea031454 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z887 : W := mkw 0xcc0488bf704886e3 0x19809117ee0910dc 0x480000ff30000660 0x0900001fe60000cc

def z888 : W := mkw 0x4bf620ddc36e8781 0x097ec41bb86dd0f0 0x9ffffcffc3ff8783 0xd3ffff9ff87ff0f0

def z889 : W := mkw 0xa34fbbae7c000000 0x3469f775cf800000 0x1bfffffffc000004 0x037fffffff800000

def z890 : W := mkw 0xf3ffbbeefd059998 0x3e7ff77ddfa0b333 0xbbfffffffc07999c 0xf77fffffff80f333

def z891 : W := mkw 0x4954009d426a8681 0x092a8013a84d50d0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z892 : W := mkw 0x0400c83230c04440 0x0080190646180888 0x5fc3fcff33c06662 0x0bf87f9fe6780ccc

def z893 : W := mkw 0xc3e7aaeefc000000 0x387cf55ddf800000 0x1be3fffffc000004 0x037c7fffff800000

def z894 : W := mkw 0xf3ffbbeefc001010 0x3e7ff77ddf800202 0x3bfffffffc00181c 0x277fffffff800303

def z895 : W := mkw 0xc346a8eef0000000 0x1868d51dde000000 0x1bc3fcfff0000000 0x03787f9ffe000000

def z896 : W := mkw 0x59f502ddc36e9781 0x0b3ea05bb86dd2f0 0x9dfc03ffc3ff9f83 0xf3bf807ff87ff3f0

def z897 : W := mkw 0x8742ecbb30d86660 0x10e85d97661b0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z898 : W := mkw 0xcc0488fff84887f3 0x1980911fff0910fe 0xe80000fffc0007fc 0x1d00001fff8000ff

def z899 : W := mkw 0x37fb770003b77862 0xc6ff6ee00076ef0c 0x57ffff0003fff863 0xeaffffe0007fff0c

def z900 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x9fffff00c3ffff83 0xf3ffffe0187ffff0

def z901 : W := mkw 0x33fb77408bb77910 0xc67f6ee81176ef22 0x17ffff0003fff803 0xe2ffffe0007fff00

def z902 : W := mkw 0x70bd1344cd041110 0x2e17a26899a08222 0x003c0300cc000004 0x0007806019800000

def z903 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0xffffc3f0ffffffff 0xfffff87e1fffffff

def z904 : W := mkw 0x10ad9b66fd059998 0x0215b36cdfa0b333 0xbbfffffffc07999c 0xf77fffffff80f333

def z905 : W := mkw 0x0004001540488680 0x00008002a80910d0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z906 : W := mkw 0x70bd1344cd079981 0xae17a26899a0f330 0x803c0300cc079984 0xf00780601980f330

def z907 : W := mkw 0x335b770002b37800 0xc66b6ee000566f00 0x17dfff0003fbf803 0x62fbffe0007f7f00

def z908 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0xffc3fcfffff867ff 0x1ff87f9fffff0cff

def z909 : W := mkw 0x70bd1344cd061000 0xae17a26899a0c200 0x003c0300cc000004 0x0007806019800000

def z910 : W := mkw 0x0d40441102f86662 0x41a80882205f0ccc 0x55c0000003f86663 0x0ab80000007f0ccc

def z911 : W := mkw 0x73ff33ccc1079981 0x8e7fe6799820f330 0x9bffffffc0079980 0xf37ffffff800f330

def z912 : W := mkw 0x8f42ecbb36f8666a 0x51e85d9766df0ccd 0x7fc3fcff3ff8667f 0x0ff87f9fe7ff0ccf

def z913 : W := mkw 0x140c591655c45550 0x02818b22cab88aaa 0xfe7c3f0fffc47ffe 0xbfcf87e1fff88fff

def z914 : W := mkw 0xa34bbbaa30000000 0x1469777546000000 0x1bc3ffff30000000 0x03787fffe6000000

def z915 : W := mkw 0x8342a8aa30000000 0x1068551546000000 0x01c3fcff00000000 0x00387f9fe0000000

def z916 : W := mkw 0x1c00441103fc7662 0x43800882207f8ecc 0x4400000003fc7e63 0xa8800000007f8fcc

def z917 : W := mkw 0x23fb338800000000 0x047f667100000000 0x1bffffff00000000 0x037fffffe0000000

def z918 : W := mkw 0x34b1c270a9c65550 0x8696384e1538caaa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z919 : W := mkw 0x000c15054019aa80 0x000182a0a8033550 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z920 : W := mkw 0x8346a8ae70000000 0x1068d515ce000000 0x1bfffcfff0000000 0x037fff9ffe000000

def z921 : W := mkw 0x0944009d436e8781 0x01288013a86dd0f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z922 : W := mkw 0xebffbbeefe220001 0x3d7ff77ddfc44000 0x1bfffffffc000004 0x037fffffff800000

def z923 : W := mkw 0x0c00441103ffefeb 0x41800882207ffdfd 0xe400000003fffffb 0xfc800000007fffff

def z924 : W := mkw 0x00a18a62b8000000 0x0014314c57000000 0x1be3fffffc000004 0x037c7fffff800000

def z925 : W := mkw 0xf3ffbbeefd041110 0x3e7ff77ddfa08222 0xfffffffffc047ffc 0xbfffffffff808fff

def z926 : W := mkw 0xcb5e3d8f563baaab 0x596bc7b1eac77555 0x005c3c0f003b8001 0x400b8781e0077000

def z927 : W := mkw 0x49f502ddc36e8781 0x093ea05bb86dd0f0 0x9fffc3ffc3ff8783 0xd3fff87ff87ff0f0

def z928 : W := mkw 0xc346a8ae74000000 0x3868d515ce800000 0x1bc3fcff30000000 0x03787f9fe6000000

def z929 : W := mkw 0xe3ffbbeefc028081 0x3c7ff77ddf805010 0x1bfffffffc038004 0x437fffffff807000

def z930 : W := mkw 0x8342a8aa3c000000 0x3068551547800000 0x1bc3fcff3c000004 0x03787f9fe7800000

def z931 : W := mkw 0xa3ebbbeabc000000 0x347d777d57800000 0x1be3fffffc000004 0x037c7fffff800000

def z932 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x5fe3fffffff86667 0x0bfc7fffffff0ccc

def z933 : W := mkw 0x03fa750003b76800 0x407f4ea00076ed00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z934 : W := mkw 0x00081d0310192a20 0x000103a062032544 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z935 : W := mkw 0x54b1c270a9c65551 0x0a96384e1538caaa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z936 : W := mkw 0xa2afbb66fc000000 0x3455f76cdf800000 0x1bfffffffc000004 0x037fffffff800000

def z937 : W := mkw 0x00a81d5295552d28 0x001503aa52aaa5a5 0xffa03ff0ffc47ffe 0xbff407fe1ff88fff

def z938 : W := mkw 0xe3ffbbeefc000110 0x3c7ff77ddf800022 0xbbfffffffc00019c 0x177fffffff800033

def z939 : W := mkw 0x000c190754088280 0x00018320ea811050 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z940 : W := mkw 0x8602ec3330d86662 0x50c05d86661b0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z941 : W := mkw 0xc40488fffc4887f8 0x3880911fff8910ff 0xe80000fffc0007fc 0x1d00001fff8000ff

def z942 : W := mkw 0x4df400ddc36e87e3 0x09be801bb86dd0fc 0xddfc00ffc3ff87e3 0xdbbf801ff87ff0fc

def z943 : W := mkw 0xc3feb9eef4000000 0x187fd73dde800000 0x1bfffffffc000004 0x037fffffff800000

def z944 : W := mkw 0xe3ffbbeefc008088 0x3c7ff77ddf801011 0xbbfffffffc00019c 0x177fffffff800033

def z945 : W := mkw 0x49f400ddc36e87a9 0x093e801bb86dd0f5 0xfdfc00ffc3ff87fb 0xdfbf801ff87ff0ff

def z946 : W := mkw 0x1c00441102f87672 0x43800882205f0ece 0x6400000003f87e7b 0x2c800000007f0fcf

def z947 : W := mkw 0xe352a8aa30000000 0x3c6a551546000000 0x1bc3fcff30000000 0x03787f9fe6000000

def z948 : W := mkw 0x8342a8eab8000000 0x1068551d57000000 0x1bc3fcfffc000004 0x03787f9fff800000

def z949 : W := mkw 0xe7ffbbeefc000062 0x3cfff77ddf80000c 0x5bfffffffc000064 0x0b7fffffff80000c

def z950 : W := mkw 0x0408dd2234916868 0x00811ba446922d0d 0x6203ff003c00787c 0x2c407fe007800f0f

def z951 : W := mkw 0x1c00441103ffffd1 0xc3800882207ffffa 0xe400000003fffffb 0xfc800000007fffff

def z952 : W := mkw 0x09500099026a0600 0x012a0013204d40c0 0x1ddc00ff03fb8603 0x43bb801fe07f70c0

def z953 : W := mkw 0x04a0c070a1c44540 0x0094180e143888a8 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z954 : W := mkw 0x0c00441102f8e7e3 0x41800882205f1cfc 0xc400000003f867e3 0x18800000007f0cfc

def z955 : W := mkw 0x33fb770003b77910 0xc67f6ee00076ef22 0xb7ffff0003fff99b 0xf6ffffe0007fff33

def z956 : W := mkw 0x09e400ddc36c8780 0x013c801bb86d90f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z957 : W := mkw 0xf7f3e2f8abe65550 0xfefe7c5f157ccaaa 0x0183c0f003c00002 0x0030781e00780000

def z958 : W := mkw 0x10a10e43991c3330 0x021421c873238666 0xfe603f0ffc3c7ffd 0xbfcc07e1ff878fff

def z959 : W := mkw 0x49f400ddc2688680 0x093e801bb84d10d0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z960 : W := mkw 0xe3ffbbeefc030800 0xbc7ff77ddf806100 0x1bfffffffc038004 0x437fffffff807000

def z961 : W := mkw 0xe2bfbbeefc000000 0x3c57f77ddf800000 0x0a3ffffffc000004 0x0147ffffff800000

def z962 : W := mkw 0x8f42649902f86662 0x51e84c93205f0ccc 0x4400000003f86663 0x08800000007f0ccc

def z963 : W := mkw 0x1c00441103fffeea 0xc3800882207fffdd 0xe400000003fffffb 0xfc800000007fffff

def z964 : W := mkw 0xcc0488fffc4886ea 0x3980911fff8910dd 0xe80000fffc0007fc 0x1d00001fff8000ff

def z965 : W := mkw 0x6bf620ddc36e8781 0xcd7ec41bb86dd0f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z966 : W := mkw 0x8b42a8ba32600400 0x11685517464c0080 0x1bc3fcff33c00002 0x03787f9fe6780000

def z967 : W := mkw 0xa34ab9aa34000000 0x3469573546800000 0x1bc3fcff30000000 0x03787f9fe6000000

def z968 : W := mkw 0x83f2a8aa30000000 0x107e551546000000 0x1bfffcff30000000 0x037fff9fe6000000

def z969 : W := mkw 0x1c00441103fffff9 0x03800882207fffff 0xe400000003fffffb 0xfc800000007fffff

def z970 : W := mkw 0xcc0488fff44887eb 0x1980911ffe8910fd 0xe80000fffc0007fc 0x1d00001fff8000ff

def z971 : W := mkw 0x0342208800000000 0x0068441100000000 0x1bc3fcff00000000 0x03787f9fe0000000

def z972 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x7bfffffffc00787c 0x2f7fffffff800f0f

def z973 : W := mkw 0x860afd2230916862 0x50c15fa446122d0c 0x4203ff0030007860 0x28407fe006000f0c

def z974 : W := mkw 0x8f42ecbb3af86672 0x51e85d97675f0cce 0x7fc3fcff3ff8667f 0x0ff87f9fe7ff0ccf

def z975 : W := mkw 0xb60bff223c917878 0x36c17fe447922f0f 0x6203ff003c00787c 0x2c407fe007800f0f

def z976 : W := mkw 0xab5e3d8f563baaaa 0xd56bc7b1eac77555 0x005c3c0f003b8001 0x400b8781e0077000

def z977 : W := mkw 0x8f42ecbb32f8e6e2 0x51e85d97665f1cdc 0xdfc3fcff33ffe7e3 0xdbf87f9fe67ffcfc

def z978 : W := mkw 0xc80488fff0488781 0x1900911ffe0910f0 0x880000fff0000780 0x1100001ffe0000f0

def z979 : W := mkw 0x32ab770001957800 0xc6556ee00032af00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z980 : W := mkw 0x8b42a8aa32200002 0x5168551546440000 0x1bc3fcff30000000 0x03787f9fe6000000

def z981 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x4b83fcff33c06662 0x09707f9fe6780ccc

def z982 : W := mkw 0x9f42ecbb32f97e62 0xd3e85d97665f2fcc 0x5fc3fcff33f87e63 0x2bf87f9fe67f0fcc

def z983 : W := mkw 0x8f42e8bb32e84642 0x51e85d17665d08c8 0x1fc3fcff33f80603 0x03f87f9fe67f00c0

def z984 : W := mkw 0x33fb77000bb77810 0xc67f6ee00176ef02 0x37ffff000ffff81f 0xe6ffffe001ffff03

def z985 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x09dffcfffc000004 0x013bff9fff800000

def z986 : W := mkw 0x41f400cdc32e8280 0x083e8019b865d050 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z987 : W := mkw 0x0c00441102f86772 0x41800882205f0cee 0xe400000003f867fb 0x1c800000007f0cff

def z988 : W := mkw 0xa60bff223c91686a 0x74c17fe447922d0d 0x6203ff003c00787c 0x2c407fe007800f0f

def z989 : W := mkw 0x33fb778803b77800 0xc67f6ef10076ef00 0x1fffffff03fff803 0xe3ffffffe07fff00

def z990 : W := mkw 0x2bfb3311036e8781 0x057f6662206dd0f0 0x97ffff0003ff8783 0xd2ffffe0007ff0f0

def z991 : W := mkw 0x8f42ecbb32f96e62 0x51e85d97665f2dcc 0x5fc3fcff33fffe63 0xebf87f9fe67fffcc

def z992 : W := mkw 0x8202a8aa30000000 0x1040551546000000 0x0a03fcff30000000 0x01407f9fe6000000

def z993 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x15fffc0003ff8003 0xc2bfff80007ff000

def z994 : W := mkw 0xc0ad9beefc000000 0x3815b37ddf800000 0x1bfffffffc000004 0x037fffffff800000

def z995 : W := mkw 0x034a750002b16800 0x40694ea000562d00 0x17dffc0003fbe003 0x42fbff80007f7c00

def z996 : W := mkw 0xa60afd2230916862 0xd4c15fa446122d0c 0x4203fc0030006060 0x08407f8006000c0c

def z997 : W := mkw 0x0352640002b26000 0x406a4c8000564c00 0x17dffc0003fbe003 0x42fbff80007f7c00

def z998 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x43c3fcff33f86063 0x08787f9fe67f0c0c

def z999 : W := mkw 0x83e2a8eab0000000 0x107c551d56000000 0x1be3fcfff0000000 0x037c7f9ffe000000

def z1000 : W := mkw 0x1c00441103fc7772 0x43800882207f8eee 0x4400000003f86663 0x08800000007f0ccc

def z1001 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x7fc3ffff3ff87e7f 0x2ff87fffe7ff0fcf

def z1002 : W := mkw 0x4954009d426a8681 0x092a8013a84d50d0 0x01dc00ff03fb8003 0x403b801fe07f7000

def z1003 : W := mkw 0xe3ffbbeefe220000 0xfc7ff77ddfc44000 0x1bfffffffc000004 0x037fffffff800000

def z1004 : W := mkw 0x1c00441103fef7f3 0x43800882207fdefe 0xe400000003fffffb 0xfc800000007fffff

def z1005 : W := mkw 0x60bd1344c1068181 0x0c17a2689820d030 0x803c0300c0078180 0xd00780601800f030

def z1006 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x13ffff0003fb8003 0x427fffe0007f7000

def z1007 : W := mkw 0xe7ffbbeefc000050 0x3cfff77ddf80000a 0x7bfffffffc00007c 0x0f7fffffff80000f

def z1008 : W := mkw 0x49f400ddc26a8681 0x093e801bb84d50d0 0x1dfc00ffc3fb8603 0x43bf801ff87f70c0

def z1009 : W := mkw 0x8f42ecbb32f9eeea 0x51e85d97665f3ddd 0xffe3ffffffffffff 0xfffc7fffffffffff

def z1010 : W := mkw 0x480400ddc36e8781 0x0900801bb86dd0f0 0x9c7c00ffc3ff8783 0xd38f801ff87ff0f0

def z1011 : W := mkw 0x51f444ccc3b77800 0xca3e88999876ef00 0x1dfc00ffc3fff803 0xe3bf801ff87fff00

def z1012 : W := mkw 0x08a40055c36e8781 0x0114800ab86dd0f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z1013 : W := mkw 0x320b770003b77800 0xc6416ee00076ef00 0x167fff0003fff803 0xe2cfffe0007fff00

def z1014 : W := mkw 0x33fb730003a65000 0xc67f6e600074ca00 0x17ffff0003ff8003 0xc2ffffe0007ff000

def z1015 : W := mkw 0x0c00441102f8e6ea 0x41800882205f1cdd 0xe400000003f867fb 0x1c800000007f0cff

def z1016 : W := mkw 0x6bf722ddc36e8781 0x0d7ee45bb86dd0f0 0x9dffc0ffc3ff8783 0xd3bff81ff87ff0f0

def z1017 : W := mkw 0x8c00ccbb30d86662 0x11801997661b0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z1018 : W := mkw 0x30b9570001977800 0x86172ae00032ef00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1019 : W := mkw 0x4c0488fffc4887f9 0x0980911fff8910ff 0xe80000fffc0007fc 0x1d00001fff8000ff

def z1020 : W := mkw 0x14a1c23021c45440 0x0294384604388a88 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z1021 : W := mkw 0x0c00441102f86662 0x41800882205f0ccc 0x5e00000033f86663 0x0bc00000067f0ccc

def z1022 : W := mkw 0x0c0c551546f9eeea 0x41818aa2a8df3ddd 0xe43c0300cfffffff 0xfc87806019ffffff

def z1023 : W := mkw 0x30bd1344cd079998 0x8617a26899a0f333 0xa03c0300cc07999c 0xf40780601980f333

def z1024 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x9ffc03ffc3ffff83 0xf3ff807ff87ffff0

def z1025 : W := mkw 0x8342a8aa30000000 0x1068551546000000 0x1be3fffffc000004 0x037c7fffff800000

def z1026 : W := mkw 0xe35eb9ae74000000 0x3c6bd735ce800000 0x1bfffffffc000004 0x037fffffff800000

def z1027 : W := mkw 0x23fb770002b36800 0xc47f6ee000566d00 0x17ffff0003fbe003 0x42ffffe0007f7c00

def z1028 : W := mkw 0xe3ffbbeefd078989 0x3c7ff77ddfa0f131 0xbbfffffffc07999c 0xf77fffffff80f333

def z1029 : W := mkw 0x33fb770003b77828 0xc67f6ee00076ef05 0x77ffff0003fff87b 0xeeffffe0007fff0f

def z1030 : W := mkw 0x0c00441100d86662 0x41800882201b0ccc 0x4000000000006660 0x0800000000000ccc

def z1031 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x03dfff0003fbf803 0x607bffe0007f7f00

def z1032 : W := mkw 0xe3ffbbeefe220000 0x3c7ff77ddfc44000 0x1bfffffffc3b8005 0x437fffffff877000

def z1033 : W := mkw 0xeb5e3d8f563baaa9 0x3d6bc7b1eac77555 0x005c3c0f003b8001 0x400b8781e0077000

def z1034 : W := mkw 0xf3ffbbeefd041000 0x3e7ff77ddfa08200 0x1bfffffffc041804 0xa37fffffff808300

def z1035 : W := mkw 0x70bd1344c9079991 0x8e17a2689920f332 0xa03c0300cc07999c 0xf40780601980f333

def z1036 : W := mkw 0x40b40055c14e8781 0x0816800ab829d0f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z1037 : W := mkw 0xe3ffbbeef0000000 0x1c7ff77dde000000 0x1bfffffff0000000 0x037ffffffe000000

def z1038 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x15fc00ff03ff8003 0xc2bf801fe07ff000

def z1039 : W := mkw 0x60bd1344cd060000 0x2c17a26899a0c000 0x003c0300cc078004 0xc00780601980f000

def z1040 : W := mkw 0x0c00441102f8e6e2 0x41800882205f1cdc 0xc400000003ffe7e3 0xd8800000007ffcfc

def z1041 : W := mkw 0x14ad5755cdddfff8 0x0295aaeab9bbbfff 0xe43c0300cfffffff 0xfc87806019ffffff

def z1042 : W := mkw 0x000c1d0654112800 0x000183a0ca822500 0xfe7c3f0ffc3ffffd 0xffcf87e1ff87ffff

def z1043 : W := mkw 0x11f9570003b77800 0x023f2ae00076ef00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1044 : W := mkw 0x8742ecba32f06440 0x50e85d97465e0c88 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z1045 : W := mkw 0xa343aaaa38000000 0x3468755547000000 0x1bc3fcff30000000 0x03787f9fe6000000

def z1046 : W := mkw 0x8342a8aa30000000 0x1068551546000000 0xffe3fffffc047ffc 0xbffc7fffff808fff

def z1047 : W := mkw 0x0f42649902f86662 0x41e84c93205f0ccc 0x5fc3fcff03f86663 0x0bf87f9fe07f0ccc

def z1048 : W := mkw 0x8f42ecbb32f86772 0x51e85d97665f0cee 0xffc3fcff33f867fb 0x1ff87f9fe67f0cff

def z1049 : W := mkw 0x33fb774083b77900 0xc67f6ee81076ef20 0x97ffff00c3fff983 0xf2ffffe0187fff30

def z1050 : W := mkw 0x9f42ecbb32f87672 0x53e85d97665f0ece 0x7fc3fcff33f87e7b 0x2ff87f9fe67f0fcf

def z1051 : W := mkw 0xf3ffbbeefd079981 0xbe7ff77ddfa0f330 0x9bfffffffc079984 0xf37fffffff80f330

def z1052 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x77ffff003ffff87f 0xeeffffe007ffff0f

def z1053 : W := mkw 0x49f000d9836e0701 0x093e001b306dc0e0 0x1dfc00ff03ff8603 0xc3bf801fe07ff0c0

def z1054 : W := mkw 0x0c00441102fb6e62 0xc1800882205f6dcc 0x4400000003fbe663 0x48800000007f7ccc

def z1055 : W := mkw 0xc356a8ae70000000 0x186ad515ce000000 0x1bdffcff30000000 0x037bff9fe6000000

def z1056 : W := mkw 0x8f42e4b922f86642 0x51e85c97245f0cc8 0x1fc3fcff03f86603 0x03f87f9fe07f0cc0

def z1057 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0xbdfc03ffcfff9f9f 0xf7bf807ff9fff3f3

def z1058 : W := mkw 0x8f42ecbb32f9eeea 0x51e85d97665f3ddd 0x5fc3fcff33fbe663 0x4bf87f9fe67f7ccc

def z1059 : W := mkw 0xe3ffbbeeff260000 0x3c7ff77ddfe4c000 0x1bffffffffc00006 0x037ffffffff80000

def z1060 : W := mkw 0x8b426c9b12f86622 0x51684d93625f0cc4 0x1fc3fcff03f86603 0x03f87f9fe07f0cc0

def z1061 : W := mkw 0x8f42e8bb30c84662 0x11e85d17661908cc 0x5fc3fcff33c06662 0x0bf87f9fe6780ccc

def z1062 : W := mkw 0x33fb730003a65000 0x067f6e600074ca00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1063 : W := mkw 0xe35fbbae7c000000 0x3c6bf775cf800000 0x1bdfffff3c000004 0x037bffffe7800000

def z1064 : W := mkw 0x0f42e4b922f86640 0x41e85c97245f0cc8 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z1065 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x81fc00ffc3ff8183 0xd03f801ff87ff030

def z1066 : W := mkw 0x0c00441103fc6762 0x41800882207f8cec 0xc400000003fc67e3 0x98800000007f8cfc

def z1067 : W := mkw 0x1401c270a8c05550 0x0280384e15180aaa 0xff83c3f0ffc07ffe 0x3ff0787e1ff80fff

def z1068 : W := mkw 0x03f2200003260000 0x007e44000064c000 0x17fffc0003ff8003 0xc2ffff80007ff000

def z1069 : W := mkw 0xe3ffbbeefd040100 0x3c7ff77ddfa08020 0x9bfffffffc040184 0x937fffffff808030

def z1070 : W := mkw 0xb60bff223c917862 0xf6c17fe447922f0c 0x4203ff003c007864 0x28407fe007800f0c

def z1071 : W := mkw 0x33fb77408bb77800 0xc67f6ee81176ef00 0x17ffff00cffff807 0xe2ffffe019ffff00

def z1072 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x9ffffffffc040784 0x93ffffffff8080f0

def z1073 : W := mkw 0xe3ff3bced4000000 0x3c7fe779da800000 0x1bffffffc0000000 0x037ffffff8000000

def z1074 : W := mkw 0x43f620ccc0000000 0x087ec41998000000 0x1bfffcffc0000000 0x037fff9ff8000000

def z1075 : W := mkw 0x33fb77408bb77910 0xc67f6ee81176ef22 0xffffff00ffffffff 0xffffffe01fffffff

def z1076 : W := mkw 0xe35eb9eefc000000 0x3c6bd73ddf800000 0x1bdffcfffc000004 0x037bff9fff800000

def z1077 : W := mkw 0xe3feb9eef4000000 0x3c7fd73dde800000 0x1bfffcfff0000000 0x037fff9ffe000000

def z1078 : W := mkw 0x8f42ecbb32fae6e3 0x51e85d97665f5cdc 0x5fc3fcff33fbe663 0x4bf87f9fe67f7ccc

def z1079 : W := mkw 0xe3ffbbeefe200000 0x3c7ff77ddfc40000 0x1ffffffffff80007 0x03ffffffffff0000

def z1080 : W := mkw 0x8742e8ba30c04440 0x10e85d1746180888 0x1bc3fcff33c00002 0x03787f9fe6780000

def z1081 : W := mkw 0x00a18661a819aaa8 0x001430cc35033555 0xffa3c3f0fc3ffffd 0xfff4787e1f87ffff

def z1082 : W := mkw 0x60bd1344cd040100 0x2c17a26899a08020 0x803c0300cc040184 0x9007806019808030

def z1083 : W := mkw 0x70bd1344cd059998 0x2e17a26899a0b333 0xa03c0300cc07999c 0xf40780601980f333

def z1084 : W := mkw 0x69f502ddcb6e8781 0x2d3ea05bb96dd0f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z1085 : W := mkw 0x8742a8aa30000062 0x10e855154600000c 0x5bc3fcff30000060 0x0b787f9fe600000c

def z1086 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x1fffff00fffff807 0xe3ffffe01fffff00

def z1087 : W := mkw 0x8f42ecbb32f86662 0x51e85d97665f0ccc 0x5ffffcff33ffe663 0xcbffff9fe67ffccc

def z1088 : W := mkw 0x134a750003b77800 0xc2694ea00076ef00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1089 : W := mkw 0xe3ffbbeefc018888 0x3c7ff77ddf803111 0xfffffffffc07fffc 0xffffffffff80ffff

def z1090 : W := mkw 0xb20bff223c917828 0xf6417fe447922f05 0x6203ff003c00787c 0x2c407fe007800f0f

def z1091 : W := mkw 0x23fb370003372800 0xc47f66e00066e500 0x17ffff0003ff8003 0xc2ffffe0007ff000

def z1092 : W := mkw 0xcbf620ddc36e8783 0x597ec41bb86dd0f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z1093 : W := mkw 0x49f400ddcf6e8781 0x293e801bb9edd0f0 0x9dfc00ffcfff8787 0xd3bf801ff9fff0f0

def z1094 : W := mkw 0x23ffbb66fc000000 0x047ff76cdf800000 0x1bfffffffc000004 0x037fffffff800000

def z1095 : W := mkw 0x0b426c9b12f86620 0x41684d93625f0cc4 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z1096 : W := mkw 0x70bd1344cd079888 0xae17a26899a0f311 0xa03c0300cc07999c 0xf40780601980f333

def z1097 : W := mkw 0xa35ab9aa30000000 0x146b573546000000 0x1bdffcff30000000 0x037bff9fe6000000

def z1098 : W := mkw 0x59f400ddc36e9791 0x0b3e801bb86dd2f2 0xbdfc00ffc3ff9f9b 0xf7bf801ff87ff3f3

def z1099 : W := mkw 0x834eb9ae74000000 0x1069d735ce800000 0x1bdffcff30000000 0x037bff9fe6000000

def z1100 : W := mkw 0xc3f2a8eab0000000 0x187e551d56000000 0x1bc3fcff30000000 0x03787f9fe6000000

def z1101 : W := mkw 0x860afd223491686a 0x50c15fa446922d0d 0x4203fc0030006060 0x08407f8006000c0c

def z1102 : W := mkw 0x70bd1344c5079989 0x8e17a26898a0f331 0xa03c0300cc07999c 0xf40780601980f333

def z1103 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x03dfffff3c000004 0x007bffffe7800000

def z1104 : W := mkw 0x8742ecaa32b06062 0x50e85d9546560c0c 0x5fc3fcff33f86063 0x0bf87f9fe67f0c0c

def z1105 : W := mkw 0x1800441103ff7e00 0xc3000882207fefc0 0x0400000003fffe03 0xe0800000007fffc0

def z1106 : W := mkw 0x0df0441103fe6662 0x41be0882207fcccc 0x55fc000003ffe663 0xcabf8000007ffccc

def z1107 : W := mkw 0x33fb77000fb77800 0xe67f6ee001f6ef00 0x17ffff000ffff807 0xe2ffffe001ffff00

def z1108 : W := mkw 0x0c00441102f86662 0x41800882205f0ccc 0x0000000003f80003 0x00000000007f0000

def z1109 : W := mkw 0x0c00441102f9eeea 0x41800882205f3ddd 0x4400000003fbe663 0x48800000007f7ccc

def z1110 : W := mkw 0x49f400dcc3660501 0x093e801b986cc0a0 0x1dfc00ffc3ff8003 0xc3bf801ff87ff000

def z1111 : W := mkw 0xe3fbbbeabc000000 0x3c7f777d57800000 0x1bc3ffff3c000004 0x03787fffe7800000

def z1112 : W := mkw 0x70bd1344cd069191 0x2e17a26899a0d232 0xa03c0300cc07999c 0xf40780601980f333

def z1113 : W := mkw 0x6b5e3d8f563baaa9 0xcd6bc7b1eac77555 0x005c3c0f003b8001 0x400b8781e0077000

def z1114 : W := mkw 0x63ff3bced4000000 0x0c7fe779da800000 0x1bfffffffc000004 0x037fffffff800000

def z1115 : W := mkw 0x1400441103fffff8 0xc2800882207fffff 0xe400000003fffffb 0xfc800000007fffff

def z1116 : W := mkw 0x8f42ecba32f06462 0x51e85d97465e0c8c 0x5bc3fcff33c06062 0x0b787f9fe6780c0c

def z1117 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0xfdfc00ffc3fffffb 0xffbf801ff87fffff

def z1118 : W := mkw 0x8b42acbb32782620 0x11685597664f04c4 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z1119 : W := mkw 0x8e02ecbb30d86662 0x51c05d97661b0ccc 0x5f83fcff33c06662 0x0bf07f9fe6780ccc

def z1120 : W := mkw 0x0c00441102f86662 0x41800882205f0ccc 0xe400000003fc7ffb 0xbc800000007f8fff

def z1121 : W := mkw 0x7bfb778803b77801 0xcf7f6ef10076ef00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1122 : W := mkw 0xa3ffbbae74000000 0x147ff775ce800000 0x1bfffffffc000004 0x037fffffff800000

def z1123 : W := mkw 0x63ffb3ece8000000 0x0c7ff67d9d000000 0x1bfffffffc000004 0x037fffffff800000

def z1124 : W := mkw 0x8342a8aa30000000 0x1068551546000000 0x5fc3fcff30006660 0x0bf87f9fe6000ccc

def z1125 : W := mkw 0xf3ffbbeefd069191 0x3e7ff77ddfa0d232 0xbbfffffffc07999c 0xf77fffffff80f333

def z1126 : W := mkw 0x0742ec3332f86660 0x40e85d86665f0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z1127 : W := mkw 0x83e3aaeab8000000 0x107c755d57000000 0x1bc3fcff30000000 0x03787f9fe6000000

def z1128 : W := mkw 0xf3ffbbeefd041110 0x3e7ff77ddfa08222 0x1bfffffffc000004 0x037fffffff800000

def z1129 : W := mkw 0x04a1c270a8c04440 0x0094384e15180888 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z1130 : W := mkw 0x78bd5755c3ffff81 0xcf17aaeab87ffff0 0x843c0300c3ffff83 0xf0878060187ffff0

def z1131 : W := mkw 0x8342ecab32b86220 0x50685d9566570c44 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z1132 : W := mkw 0x49f502ddcb6e8781 0x093ea05bb96dd0f0 0x9dfc03ffcfff8787 0xd3bf807ff9fff0f0

def z1133 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x01ffff0003ff9803 0xe03fffe0007ff300

def z1134 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x1bdffcff30000000 0x037bff9fe6000000

def z1135 : W := mkw 0x50bd1344cd079999 0x0a17a26899a0f333 0xa03c0300cc07999c 0xf40780601980f333

def z1136 : W := mkw 0x1c00441103fe7662 0xc3800882207fcecc 0x4400000003f86663 0x08800000007f0ccc

def z1137 : W := mkw 0x1400441101dc7770 0x02800882203b8eee 0xe400000003fc7ffb 0xbc800000007f8fff

def z1138 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0xb7ffff00cffff99f 0xf6ffffe019ffff33

def z1139 : W := mkw 0x8f42ecbb32f8e7e3 0x51e85d97665f1cfc 0xdfc3fcff33f867e3 0x1bf87f9fe67f0cfc

def z1140 : W := mkw 0xb60bff223c917850 0xf6c17fe447922f0a 0x6203ff003c00787c 0x2c407fe007800f0f

def z1141 : W := mkw 0x04048837744886e8 0x00809106ee8910dd 0xe80000fffc0007fc 0x1d00001fff8000ff

def z1142 : W := mkw 0x10a1c260a9845000 0x0214384c15308a00 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z1143 : W := mkw 0xe3fbbbeab8000000 0x3c7f777d57000000 0x1bffffff30000000 0x037fffffe6000000

def z1144 : W := mkw 0x040cd13464c1ccc8 0x00819a268c983999 0xffbfc3f0ffc7fffe 0xfff7f87e1ff8ffff

def z1145 : W := mkw 0x33fb770003b77800 0xc67f6ee00076ef00 0x05dffc0003fff803 0xe0bbff80007fff00

def z1146 : W := mkw 0x14a1c270a9c45550 0x0294384e15388aaa 0xeb83c3f0ffc07ffe 0x3d70787e1ff80fff

def z1147 : W := mkw 0xe20fbbeefc000000 0x3c41f77ddf800000 0x1a7ffffffc000004 0x034fffffff800000

def z1148 : W := mkw 0x0400c070a8c04550 0x0080180e151808aa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z1149 : W := mkw 0x0b42209902680600 0x01684413204d00c0 0x1fc3fcff03f80603 0x03f87f9fe07f00c0

def z1150 : W := mkw 0xef52ecbb32f86662 0x7dea5d97665f0ccc 0x5fc3fcff33f86663 0x0bf87f9fe67f0ccc

def z1151 : W := mkw 0x8f42ecbb32fb6e62 0xd1e85d97665f6dcc 0x5fc3fcff33fbe663 0x4bf87f9fe67f7ccc

def z1152 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x9ffc03ffffff8787 0xd3ff807ffffff0f0

def z1153 : W := mkw 0xf3ffbbeefd071910 0xbe7ff77ddfa0e322 0xbbfffffffc07999c 0xf77fffffff80f333

def z1154 : W := mkw 0xc3f7aaeef8000000 0x187ef55ddf000000 0x1bfffffffc000004 0x037fffffff800000

def z1155 : W := mkw 0xe3f3aaeab8000000 0x3c7e755d57000000 0x1be3fffffc000004 0x037c7fffff800000

def z1156 : W := mkw 0x1400c03021c45550 0x0280180604388aaa 0xffa3c3f0ffc47ffe 0xbff4787e1ff88fff

def z1157 : W := mkw 0xf3ffbbeefd079888 0xbe7ff77ddfa0f311 0xbbfffffffc07999c 0xf77fffffff80f333

def z1158 : W := mkw 0x23fb370003372800 0x047f66e00066e500 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1159 : W := mkw 0x23fb770002b16800 0x447f6ee000562d00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1160 : W := mkw 0x0c00441102f86662 0x41800882205f0ccc 0xfe200300fffc7fff 0xbfc400601fff8fff

def z1161 : W := mkw 0x8343aaaa38000000 0x1068755547000000 0x1bc3ffff3c000004 0x03787fffe7800000

def z1162 : W := mkw 0xe3ffbbeefd060000 0x3c7ff77ddfa0c000 0x1bfffffffc078004 0xc37fffffff80f000

def z1163 : W := mkw 0xc206a8eefc000000 0x3840d51ddf800000 0x0a03fcfffc000004 0x01407f9fff800000

def z1164 : W := mkw 0x59f502ddcb6e9791 0x0b3ea05bb96dd2f2 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z1165 : W := mkw 0xe2afbbeefc000000 0x3c55f77ddf800000 0x1ba3fffffc000004 0x03747fffff800000

def z1166 : W := mkw 0x4954009d436e8781 0x092a8013a86dd0f0 0x9ddc00ff03ff8783 0xd3bb801fe07ff0f0

def z1167 : W := mkw 0x01f40055c36e8780 0x003e800ab86dd0f0 0x9dfc00ffc3ff8783 0xd3bf801ff87ff0f0

def z1168 : W := mkw 0xe35fbbeefc000000 0x3c6bf77ddf800000 0x0a5ffffffc000004 0x014bffffff800000

def z1169 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x01ffffffcc000004 0x003ffffff9800000

def z1170 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x19fc00ffc3fb8003 0x433f801ff87f7000

def z1171 : W := mkw 0x334b770002b17800 0xc6696ee000562f00 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1172 : W := mkw 0x8f42e8ba32e04442 0x51e85d17465c0888 0x01c3fcff03c00002 0x00387f9fe0780000

def z1173 : W := mkw 0x70bd1344cd071910 0xae17a26899a0e322 0xa03c0300cc07999c 0xf40780601980f333

def z1174 : W := mkw 0x8342a8ba30400400 0x1068551746080080 0x1fc3fcff33c00602 0x03f87f9fe67800c0

def z1175 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x85dc00ff03ff8783 0xd0bb801fe07ff0f0

def z1176 : W := mkw 0x8342e8aa30804000 0x10685d1546100800 0x1fc3fcff33c06002 0x03f87f9fe6780c00

def z1177 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x1ffffffffc3f8005 0xc3ffffffff87f000

def z1178 : W := mkw 0xc34eb9eefc000000 0x3869d73ddf800000 0x1bfffffffc000004 0x037fffffff800000

def z1179 : W := mkw 0x10ad1344cd041110 0x0215a26899a08222 0xa03c0300cc04199c 0xb407806019808333

def z1180 : W := mkw 0x8f42ecbb3ef86662 0x71e85d9767df0ccc 0x5fc3fcff3ff86667 0x0bf87f9fe7ff0ccc

def z1181 : W := mkw 0x1c00441102f97e62 0xc3800882205f2fcc 0x4400000003f87e63 0x28800000007f0fcc

def z1182 : W := mkw 0xf3ffbbeefc011800 0xbe7ff77ddf802300 0x1bfffffffc001804 0x237fffffff800300

def z1183 : W := mkw 0xf3ffbbeeff271800 0xbe7ff77ddfe4e300 0x1fffffffffff9807 0xe3fffffffffff300

def z1184 : W := mkw 0x70bd1344c1071800 0x8e17a2689820e300 0x003c0300c0079800 0xe00780601800f300

def z1185 : W := mkw 0x49f400ddc36e8781 0x093e801bb86dd0f0 0x89dc00ffc3fb8783 0x513b801ff87f70f0

def z1186 : W := mkw 0x0400441100d9eee8 0x00800882201b3ddd 0xe400000003fffffb 0xfc800000007fffff

def z1187 : W := mkw 0xe3ffb3ece8000000 0x3c7ff67d9d000000 0x1bffffffc0000000 0x037ffffff8000000

def z1188 : W := mkw 0xa3fbbbeab8000000 0x147f777d57000000 0x1bfffffffc000004 0x037fffffff800000

def z1189 : W := mkw 0xe3ffbbeefc000000 0x3c7ff77ddf800000 0x0b83fffffc000004 0x01707fffff800000

def z1190 : W := mkw 0x8c0488bf744886ea 0x11809117ee8910dd 0x480000ff30000660 0x0900001fe60000cc

def z1191 : W := mkw 0x33f3660003b67000 0xc67e6cc00076ce00 0x17fffc0003ffe003 0xc2ffff80007ffc00

def z1192 : W := mkw 0xe3ffbbae74000000 0x3c7ff775ce800000 0x1bffffff30000000 0x037fffffe6000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z7,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z8,z4,z9,z6]),(0,[z0,z1,z10,z2,z3,z4,z9]),(1,[z0,z1,z11,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z13]),(0,[z0,z1,z2,z3,z4,z14,z6]),(0,[z0,z12,z1,z15,z2,z3,z4])],[(0,[z16,z0,z1,z2,z3,z4,z17]),(0,[z0,z1,z2,z18,z3,z4,z6]),(0,[z0,z19,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z20,z6])],[(0,[z0,z1,z2,z3,z4,z21,z6]),(0,[z0,z1,z2,z3,z22,z4,z6]),(0,[z0,z23,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z24]),(0,[z0,z1,z2,z3,z25,z4,z6]),(0,[z26,z0,z27,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z28,z4,z6])],[(1,[z0,z1,z2,z29,z4,z6]),(0,[z0,z1,z2,z3,z30,z4,z6]),(0,[z0,z31,z1,z3,z4,z32,z6])],[(0,[z0,z33,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z35,z4,z36]),(0,[z0,z1,z2,z3,z34,z4,z37]),(0,[z0,z38,z12,z1,z2,z3,z4]),(0,[z0,z39,z12,z1,z2,z3,z4])],[(0,[z0,z40,z1,z41,z2,z3,z6]),(0,[z0,z12,z1,z41,z2,z3,z4]),(0,[z42,z0,z12,z1,z2,z3,z4]),(0,[z43,z0,z44,z1,z3,z4,z6]),(0,[z45,z0,z1,z2,z3,z34,z4]),(0,[z0,z1,z46,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z47]),(0,[z0,z48,z1,z2,z3,z4,z6]),(0,[z0,z49,z1,z2,z3,z4,z6])],[(0,[z50,z0,z1,z2,z3,z4,z6]),(0,[z0,z51,z1,z2,z3,z4,z6]),(0,[z0,z1,z52,z53,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z54,z6])]],
   [[(1,[z0,z1,z2,z3,z4,z17]),(0,[z0,z1,z55,z2,z3,z4,z6]),(0,[z0,z1,z2,z56,z57,z4,z6]),(0,[z0,z1,z2,z3,z4,z58,z6]),(0,[z0,z1,z59,z2,z3,z4,z6]),(0,[z0,z31,z1,z52,z3,z4,z6]),(0,[z0,z1,z2,z3,z60,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z4])],[(0,[z61,z0,z1,z2,z3,z4,z6]),(0,[z62,z0,z63,z1,z3,z4,z6]),(0,[z0,z44,z1,z46,z3,z4,z6]),(0,[z0,z64,z2,z56,z3,z4,z6]),(0,[z0,z1,z65,z2,z3,z4,z6]),(0,[z0,z31,z1,z2,z3,z34,z4])],[(0,[z66,z0,z1,z2,z3,z4,z67]),(0,[z0,z68,z1,z2,z3,z4,z6]),(0,[z0,z1,z69,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z70]),(0,[z0,z1,z2,z3,z71,z4,z6]),(0,[z0,z12,z1,z72,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z73,z6]),(0,[z26,z0,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z74,z6]),(0,[z0,z75,z1,z2,z3,z34,z6]),(1,[z0,z1,z2,z76,z3,z34]),(0,[z0,z1,z2,z77,z3,z4,z6])],[(0,[z0,z1,z2,z78,z3,z4,z6]),(0,[z0,z44,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z4,z79,z6]),(0,[z0,z1,z80,z2,z3,z4,z6])],[(1,[z62,z1,z81,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z82,z6]),(0,[z0,z1,z83,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z9,z6]),(0,[z0,z1,z2,z3,z4,z6,z84])],[(0,[z85,z0,z1,z2,z3,z4,z6]),(0,[z0,z86,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z30,z6,z87]),(1,[z0,z12,z1,z2,z3,z88])],[(0,[z0,z1,z2,z3,z4,z89,z90]),(1,[z91,z1,z2,z3,z4,z92]),(0,[z0,z12,z63,z1,z2,z3,z4]),(1,[z0,z1,z93,z2,z3,z4]),(0,[z0,z1,z2,z3,z94,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z95,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z96]),(0,[z0,z1,z2,z97,z3,z4,z6])],[(1,[z0,z98,z1,z2,z4,z6]),(0,[z0,z1,z53,z3,z4,z32,z6]),(0,[z0,z99,z1,z2,z3,z4,z6]),(0,[z0,z100,z1,z2,z3,z4,z6]),(1,[z0,z12,z1,z2,z3,z4])],[(0,[z43,z0,z63,z1,z3,z4,z6]),(0,[z0,z38,z1,z46,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z101,z6]),(0,[z102,z0,z1,z2,z3,z34,z4])],[(0,[z0,z1,z2,z3,z103,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z104]),(0,[z66,z0,z105,z1,z2,z3,z6]),(0,[z91,z0,z1,z2,z3,z106,z6]),(0,[z91,z0,z1,z2,z3,z4,z92]),(0,[z0,z107,z1,z2,z3,z4,z6]),(0,[z0,z108,z1,z2,z3,z34,z4])],[(0,[z109,z0,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z110,z4,z6]),(0,[z0,z111,z1,z2,z3,z4,z6]),(0,[z0,z112,z27,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z32,z13])],[(0,[z0,z1,z2,z3,z4,z6,z113]),(0,[z0,z1,z2,z114,z3,z4,z6]),(0,[z0,z1,z115,z2,z3,z34,z6]),(0,[z0,z12,z1,z2,z3,z34,z4])],[(1,[z0,z1,z2,z3,z116,z6]),(0,[z0,z1,z2,z3,z4,z6,z117]),(0,[z0,z1,z2,z3,z118,z4,z6]),(0,[z0,z105,z1,z2,z29,z4,z6]),(0,[z0,z119,z1,z2,z53,z4,z6]),(0,[z0,z120,z1,z2,z3,z4,z6])],[(0,[z66,z0,z121,z1,z2,z3,z6]),(0,[z0,z119,z1,z2,z3,z4,z6]),(0,[z0,z119,z1,z2,z3,z4,z122]),(0,[z0,z1,z2,z3,z4,z6,z123]),(0,[z0,z1,z2,z3,z124,z4,z6]),(0,[z0,z1,z125,z3,z4,z6,z13])]],
   [[(0,[z0,z1,z2,z126,z3,z4,z6]),(0,[z0,z1,z127,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z128,z3,z4]),(0,[z0,z1,z2,z3,z4,z129,z6]),(0,[z0,z1,z2,z3,z4,z130,z87]),(0,[z0,z131,z1,z2,z3,z4,z6])],[(0,[z42,z0,z2,z3,z8,z4,z6]),(0,[z62,z0,z1,z132,z3,z4,z6]),(1,[z0,z1,z2,z76,z60,z6])],[(0,[z45,z0,z1,z2,z57,z4,z6]),(0,[z0,z1,z2,z3,z4,z133,z6]),(0,[z109,z0,z1,z2,z3,z134,z6]),(0,[z0,z135,z1,z2,z3,z4,z6]),(0,[z136,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z56,z3,z4]),(0,[z137,z0,z1,z2,z3,z4,z6]),(0,[z138,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z139,z4,z6]),(0,[z0,z1,z2,z3,z140,z4,z6]),(0,[z0,z141,z12,z1,z2,z3,z4])],[(0,[z0,z1,z2,z57,z3,z34,z4]),(0,[z0,z1,z2,z3,z4,z6,z142]),(0,[z0,z1,z46,z3,z143,z4,z6]),(0,[z0,z144,z12,z1,z2,z3,z4])],[(0,[z42,z0,z33,z2,z3,z4,z6]),(0,[z0,z2,z3,z145,z4,z36,z6]),(0,[z0,z1,z2,z146,z3,z4,z6]),(0,[z0,z1,z2,z3,z147,z148,z6]),(0,[z0,z75,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z76,z3,z34,z6])],[(0,[z0,z149,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z150,z3,z4,z6]),(0,[z0,z151,z1,z2,z3,z4,z6]),(0,[z0,z112,z1,z2,z3,z4,z37]),(1,[z0,z1,z2,z152,z4,z6]),(0,[z0,z1,z2,z3,z4,z153,z6])],[(0,[z0,z1,z154,z2,z3,z4,z6]),(0,[z0,z1,z2,z155,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z156,z6]),(0,[z0,z1,z157,z2,z3,z4,z6]),(0,[z158,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z159,z3,z4,z6]),(0,[z0,z12,z1,z132,z2,z3,z4]),(0,[z0,z160,z1,z2,z3,z4,z6]),(0,[z0,z12,z64,z1,z2,z3,z4])]],
   [[(0,[z0,z1,z161,z2,z3,z4,z6]),(0,[z45,z0,z75,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z162]),(0,[z0,z1,z2,z163,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z164,z6]),(0,[z0,z1,z2,z3,z4,z6,z165]),(1,[z0,z1,z2,z3,z140,z6]),(0,[z0,z1,z2,z3,z4,z166,z6])],[(0,[z0,z1,z2,z3,z4,z167,z6]),(1,[z0,z1,z2,z3,z34,z134]),(0,[z0,z2,z56,z3,z22,z4,z6]),(0,[z0,z1,z10,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z168]),(0,[z0,z1,z2,z169,z3,z34,z4]),(0,[z0,z1,z2,z3,z170,z4,z6])],[(0,[z0,z171,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z172,z4,z6]),(0,[z0,z1,z2,z173,z3,z4,z6]),(0,[z0,z27,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z174,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z175]),(0,[z0,z1,z2,z176,z3,z4,z6]),(0,[z0,z44,z63,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z37])],[(0,[z177,z0,z1,z2,z3,z4,z6]),(0,[z0,z178,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z179,z6]),(0,[z0,z1,z2,z180,z3,z4,z6])],[(0,[z62,z0,z12,z1,z2,z3,z4]),(0,[z0,z181,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z36,z6]),(0,[z0,z1,z2,z3,z182,z4,z6]),(0,[z0,z1,z2,z3,z183,z4,z6]),(0,[z0,z38,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z184,z4,z6]),(0,[z0,z39,z1,z2,z3,z4,z6]),(0,[z0,z185,z1,z2,z3,z4,z6])],[(0,[z42,z0,z1,z2,z3,z4,z6]),(0,[z0,z186,z1,z41,z3,z4,z6]),(0,[z0,z1,z187,z2,z3,z4,z6]),(0,[z0,z112,z2,z3,z4,z6,z90]),(0,[z0,z1,z2,z3,z4,z6,z188]),(1,[z0,z1,z115,z3,z143,z6]),(0,[z0,z12,z1,z2,z3,z4,z4])],[(0,[z0,z1,z2,z189,z3,z4,z6]),(0,[z0,z190,z1,z2,z56,z4,z6]),(0,[z0,z1,z52,z3,z4,z6,z87]),(0,[z0,z1,z191,z2,z3,z4,z6])]],
   [[(0,[z192,z0,z1,z2,z3,z4,z6]),(0,[z1,z132,z2,z81,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z193]),(0,[z194,z0,z1,z2,z3,z4,z6]),(0,[z0,z75,z1,z2,z3,z88,z6]),(0,[z0,z12,z1,z2,z3,z4,z70])],[],[(0,[z195,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z53,z3,z4]),(1,[z0,z75,z1,z2,z70,z6])],[(0,[z0,z1,z196,z2,z3,z4,z6]),(0,[z26,z0,z1,z2,z3,z4,z6]),(1,[z0,z197,z1,z2,z4,z130])],[(0,[z0,z1,z198,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z92]),(0,[z0,z1,z2,z199,z3,z4,z6]),(0,[z0,z119,z1,z3,z143,z4,z6]),(0,[z0,z1,z2,z200,z3,z4,z6]),(0,[z0,z201,z1,z2,z3,z4,z6]),(0,[z0,z1,z72,z2,z3,z4,z6])],[(0,[z0,z1,z2,z202,z3,z4,z6]),(0,[z203,z0,z1,z2,z3,z4,z6]),(0,[z204,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z205,z6]),(0,[z0,z1,z2,z76,z3,z4,z6]),(0,[z0,z75,z1,z2,z4,z70,z6]),(0,[z206,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z169,z4,z13])],[(0,[z0,z1,z207,z2,z3,z4,z6]),(0,[z43,z0,z12,z1,z2,z3,z4]),(0,[z208,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z96]),(0,[z0,z12,z209,z1,z2,z3,z4]),(0,[z210,z0,z12,z1,z2,z3,z4])],[(0,[z66,z0,z1,z2,z3,z36,z6]),(0,[z0,z1,z2,z3,z4,z211,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z212,z6]),(0,[z0,z1,z2,z3,z213,z34,z4]),(0,[z0,z12,z1,z2,z3,z213,z4]),(0,[z0,z1,z2,z3,z36,z9,z6]),(0,[z0,z27,z1,z2,z3,z4,z37]),(0,[z0,z1,z2,z3,z214,z4,z6]),(0,[z0,z215,z1,z2,z3,z34,z4])],[(1,[z0,z1,z2,z3,z4,z6]),(0,[z216,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z122]),(0,[z0,z1,z2,z3,z4,z217,z6]),(0,[z0,z12,z218,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z219,z6]),(0,[z43,z62,z1,z2,z3,z4,z6]),(0,[z220,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z88,z36,z6]),(0,[z0,z190,z2,z3,z22,z4,z6]),(0,[z0,z105,z1,z2,z3,z34,z6]),(0,[z0,z1,z115,z2,z3,z88,z6]),(0,[z0,z12,z1,z2,z3,z88,z4]),(0,[z221,z0,z1,z2,z3,z4,z6])],[(0,[z16,z0,z121,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z222,z4,z6]),(0,[z0,z1,z2,z3,z4,z223,z6]),(0,[z0,z224,z1,z2,z3,z4,z6]),(0,[z0,z63,z1,z128,z3,z4,z6]),(0,[z0,z1,z2,z225,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z226]),(0,[z227,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z228,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z229,z6]),(0,[z230,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z231,z6,z13]),(0,[z232,z0,z1,z2,z3,z4,z6])],[(0,[z0,z233,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z234,z6]),(0,[z0,z63,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z235,z3,z4,z6]),(0,[z0,z1,z2,z3,z22,z34,z4]),(0,[z0,z236,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z237,z3,z4,z6])],[(0,[z0,z238,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z239,z4,z6]),(0,[z240,z0,z1,z2,z3,z34,z4]),(0,[z0,z105,z2,z3,z8,z4,z6]),(1,[z0,z1,z115,z2,z3,z34]),(0,[z0,z241,z1,z2,z3,z4,z6])],[(0,[z242,z0,z1,z2,z3,z4,z6]),(0,[z0,z243,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z244,z6])]],
   [[(0,[z245,z0,z12,z1,z2,z3,z4])],[(0,[z0,z1,z46,z2,z3,z34,z4]),(0,[z0,z246,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z247,z4,z6]),(0,[z0,z1,z2,z3,z4,z248,z6]),(0,[z0,z1,z2,z3,z249,z4,z6]),(0,[z0,z75,z1,z2,z76,z4,z6]),(0,[z0,z1,z2,z76,z3,z88,z6]),(0,[z250,z0,z1,z2,z3,z4,z6])],[(0,[z0,z251,z1,z2,z3,z4,z6]),(0,[z0,z190,z1,z2,z22,z4,z6]),(0,[z0,z1,z2,z252,z3,z4,z6]),(0,[z0,z253,z1,z2,z3,z4,z6]),(0,[z0,z254,z1,z2,z3,z4,z6]),(0,[z0,z141,z1,z2,z3,z4,z6]),(0,[z255,z0,z12,z1,z2,z3,z4])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(0,[z0,z144,z1,z2,z3,z4,z6]),(1,[z0,z75,z1,z2,z3,z34]),(0,[z256,z0,z1,z2,z3,z4,z6])],[(0,[z0,z12,z1,z2,z81,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z257])],[(0,[z62,z0,z1,z81,z3,z4,z6]),(0,[z0,z258,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z37,z6,z90])],[(0,[z0,z259,z1,z3,z4,z36,z6]),(0,[z260,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z8,z4,z6]),(0,[z0,z1,z2,z3,z34,z8,z4]),(0,[z0,z1,z2,z261,z3,z4,z6]),(1,[z0,z1,z2,z3,z262,z6]),(0,[z0,z1,z2,z3,z263,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z264]),(0,[z0,z1,z2,z3,z4,z6,z265]),(0,[z0,z1,z2,z3,z231,z4,z6])],[(0,[z0,z1,z2,z3,z266,z4,z6]),(0,[z0,z64,z1,z2,z56,z4,z6]),(0,[z0,z119,z1,z2,z4,z130,z6])]],
   [[(0,[z0,z1,z52,z2,z3,z4,z32])],[(0,[z0,z1,z2,z3,z34,z36,z6]),(0,[z0,z1,z2,z3,z34,z134,z4]),(0,[z0,z1,z267,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z268])],[(0,[z0,z1,z2,z3,z269,z4,z6]),(0,[z109,z0,z105,z1,z2,z3,z6]),(0,[z0,z149,z1,z2,z4,z36,z6]),(1,[z0,z1,z2,z3,z270,z4]),(1,[z0,z12,z1,z2,z3,z34])],[(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z26,z0,z1,z2,z3,z4,z89]),(0,[z0,z1,z2,z271,z3,z4,z6]),(0,[z0,z105,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z272]),(0,[z0,z273,z1,z2,z3,z4,z6]),(1,[z0,z274,z1,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z275,z6]),(0,[z0,z276,z1,z2,z3,z4,z6]),(0,[z109,z66,z1,z2,z3,z4,z6]),(1,[z0,z277,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z278]),(0,[z0,z1,z2,z3,z279,z4,z6]),(0,[z0,z197,z31,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z280,z6])],[(0,[z62,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z281,z2,z3,z4,z6]),(0,[z0,z27,z2,z3,z4,z37,z6]),(0,[z0,z119,z1,z2,z3,z4,z282]),(0,[z0,z119,z1,z3,z4,z32,z6])],[(0,[z0,z283,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z81,z3,z4,z6]),(0,[z0,z1,z2,z3,z284,z4,z6]),(0,[z109,z0,z121,z1,z2,z3,z6]),(0,[z285,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z286,z4,z6])],[(0,[z0,z1,z2,z287,z3,z4,z6]),(0,[z288,z0,z1,z2,z3,z4,z6]),(0,[z0,z289,z1,z2,z3,z4,z6]),(0,[z0,z38,z1,z2,z76,z3,z6]),(1,[z0,z1,z125,z3,z4,z6])]],
   [[(0,[z16,z0,z1,z2,z3,z290,z6]),(0,[z291,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z292,z4,z6]),(0,[z0,z1,z293,z2,z3,z4,z6]),(0,[z0,z1,z2,z169,z4,z6,z13])],[(0,[z0,z1,z2,z3,z4,z294,z6]),(0,[z0,z1,z2,z3,z295,z4,z6]),(0,[z0,z296,z1,z2,z3,z4,z6]),(0,[z0,z119,z1,z52,z3,z4,z6]),(0,[z0,z1,z2,z3,z297,z4,z6]),(0,[z0,z1,z2,z3,z4,z298,z6]),(0,[z0,z1,z299,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z300,z6]),(0,[z0,z301,z1,z2,z3,z4,z6]),(0,[z240,z0,z1,z2,z57,z4,z6]),(1,[z0,z1,z2,z302,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z92]),(0,[z0,z121,z105,z2,z3,z4,z6]),(0,[z0,z121,z2,z3,z4,z9,z6]),(1,[z0,z105,z1,z2,z3,z34]),(0,[z0,z119,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z303,z4,z6]),(0,[z0,z1,z3,z143,z4,z96,z6]),(0,[z0,z1,z2,z3,z4,z304,z6])],[(0,[z0,z1,z1,z2,z3,z4,z6]),(0,[z0,z305,z1,z2,z3,z4,z6]),(0,[z0,z306,z1,z2,z3,z4,z6])],[(0,[z0,z1,z307,z2,z3,z4,z6]),(0,[z0,z308,z1,z2,z3,z4,z6]),(0,[z309,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z169,z3,z4])],[(0,[z16,z0,z12,z1,z2,z3,z4]),(0,[z310,z0,z1,z2,z3,z4,z6]),(0,[z0,z311,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z312,z4,z6]),(0,[z0,z313,z1,z2,z3,z4,z6]),(0,[z0,z38,z1,z115,z3,z4,z6]),(1,[z0,z1,z2,z3,z231,z6]),(0,[z0,z314,z1,z2,z3,z4,z6])],[(0,[z43,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z315,z2,z3,z4,z6]),(0,[z0,z316,z1,z2,z3,z4,z6]),(1,[z0,z121,z1,z2,z3,z34]),(0,[z210,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z3,z4,z317,z6]),(0,[z0,z318,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z319,z4,z6]),(1,[z0,z1,z2,z3,z290,z6]),(0,[z0,z320,z1,z2,z3,z4,z6]),(0,[z321,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z322,z6]),(0,[z0,z323,z1,z2,z3,z4,z6]),(0,[z0,z105,z1,z2,z3,z88,z6]),(0,[z0,z75,z1,z2,z3,z34,z4])]],
   [[(0,[z240,z0,z75,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z324,z6]),(0,[z0,z1,z93,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z325,z6]),(0,[z0,z1,z2,z3,z326,z4,z6])],[(0,[z16,z0,z1,z2,z3,z116,z6]),(0,[z45,z1,z2,z3,z213,z4,z6]),(0,[z0,z1,z2,z3,z4,z327,z6]),(0,[z0,z64,z1,z2,z22,z4,z6]),(0,[z0,z112,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z4,z6,z90]),(0,[z0,z1,z2,z3,z140,z6,z13])],[(0,[z0,z1,z328,z2,z3,z4,z6]),(0,[z0,z329,z1,z2,z3,z4,z6])],[(1,[z16,z41,z2,z3,z4,z6]),(0,[z0,z330,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z35,z4,z6]),(0,[z0,z1,z2,z22,z60,z4,z6]),(0,[z0,z1,z2,z11,z3,z4,z6]),(1,[z0,z112,z2,z3,z4,z90]),(0,[z0,z1,z2,z3,z34,z4,z90]),(0,[z0,z331,z1,z2,z3,z4,z6]),(0,[z0,z332,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z70,z6])],[(0,[z333,z0,z1,z2,z3,z4,z6]),(0,[z0,z105,z1,z2,z3,z4,z272]),(0,[z0,z1,z2,z4,z334,z6,z87]),(0,[z0,z197,z1,z2,z3,z4,z130])],[(0,[z0,z1,z2,z3,z4,z6,z17]),(0,[z0,z335,z1,z2,z3,z4,z6])],[(0,[z0,z336,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z302,z4,z36,z6])]],
   [[(0,[z245,z0,z1,z2,z3,z4,z6]),(0,[z337,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z134,z4,z6]),(0,[z0,z46,z2,z128,z3,z4,z6]),(0,[z0,z38,z1,z2,z3,z34,z4]),(0,[z0,z1,z338,z2,z3,z4,z6])],[(0,[z0,z1,z2,z339,z3,z4,z6]),(0,[z0,z1,z2,z340,z3,z4,z6]),(0,[z0,z1,z2,z4,z341,z96,z6]),(0,[z0,z342,z1,z2,z3,z4,z6])],[(0,[z62,z0,z1,z3,z143,z4,z6]),(0,[z255,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z343]),(0,[z0,z1,z344,z2,z3,z4,z6]),(0,[z0,z345,z1,z2,z3,z4,z6])],[(0,[z33,z1,z41,z2,z3,z4,z6]),(0,[z0,z1,z2,z346,z3,z4,z6]),(0,[z0,z190,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z347,z3,z4,z6]),(0,[z0,z1,z2,z348,z3,z4,z6]),(0,[z0,z119,z1,z2,z148,z4,z6]),(0,[z0,z1,z2,z3,z88,z6,z349])],[(0,[z0,z350,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z302,z4,z6]),(0,[z0,z1,z351,z2,z3,z4,z6]),(1,[z0,z121,z2,z3,z9,z6]),(0,[z352,z0,z1,z2,z3,z4,z6]),(0,[z250,z0,z12,z1,z2,z3,z4])],[(0,[z0,z353,z1,z41,z3,z4,z6])],[(0,[z109,z0,z1,z2,z3,z36,z6]),(0,[z26,z0,z112,z1,z2,z3,z4]),(0,[z26,z0,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z4,z272,z6]),(0,[z0,z1,z2,z3,z4,z37,z6]),(0,[z0,z1,z354,z2,z3,z4,z6]),(0,[z0,z1,z355,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z356,z4,z6])],[(0,[z0,z1,z2,z3,z4,z357,z6]),(1,[z0,z1,z2,z3,z4,z282]),(0,[z0,z1,z53,z3,z148,z4,z6]),(0,[z0,z1,z2,z3,z4,z358,z6])]],
   [[(0,[z359,z0,z1,z2,z3,z4,z6]),(0,[z16,z0,z2,z3,z8,z4,z6]),(0,[z360,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z361,z3,z4,z6]),(0,[z0,z362,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z9]),(0,[z0,z1,z2,z3,z4,z6,z363]),(0,[z0,z1,z2,z3,z364,z4,z6]),(0,[z0,z365,z12,z1,z2,z3,z4])],[(0,[z0,z1,z2,z366,z3,z4,z6]),(0,[z367,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z368,z6]),(1,[z0,z190,z2,z22,z4,z6]),(0,[z0,z1,z369,z2,z60,z4,z6]),(0,[z370,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z371,z4,z6])],[(0,[z0,z1,z2,z372,z3,z4,z6]),(0,[z373,z0,z1,z2,z3,z4,z6])],[(0,[z16,z0,z33,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z116,z4,z6]),(0,[z43,z0,z1,z3,z143,z4,z6]),(1,[z0,z1,z374,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z375])],[(0,[z0,z1,z2,z57,z22,z4,z6]),(0,[z0,z1,z2,z3,z376,z4,z6]),(0,[z0,z119,z75,z1,z2,z4,z6])],[(0,[z377,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z132,z3,z4,z6]),(0,[z0,z1,z378,z2,z3,z4,z6]),(0,[z0,z63,z1,z46,z3,z4,z6]),(1,[z0,z1,z10,z2,z3,z4]),(0,[z0,z1,z379,z2,z3,z4,z6]),(0,[z0,z1,z2,z380,z3,z4,z6])],[(0,[z381,z0,z1,z2,z3,z4,z6]),(0,[z382,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z383,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z384,z6]),(0,[z0,z119,z1,z369,z3,z4,z6]),(0,[z0,z1,z369,z53,z3,z4,z6]),(0,[z0,z1,z385,z2,z3,z4,z6])],[(0,[z0,z1,z386,z2,z3,z4,z6]),(1,[z0,z1,z2,z287,z4,z6]),(0,[z0,z1,z387,z2,z3,z4,z6]),(1,[z0,z388,z1,z2,z3,z6]),(0,[z0,z1,z3,z4,z298,z6,z13]),(0,[z0,z1,z389,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z390,z6]),(0,[z0,z1,z2,z391,z3,z4,z6]),(0,[z0,z1,z392,z2,z3,z4,z6]),(0,[z91,z1,z2,z3,z4,z92,z6]),(0,[z0,z63,z1,z2,z3,z34,z4]),(0,[z0,z121,z12,z1,z2,z3,z4]),(0,[z0,z393,z12,z1,z2,z3,z4])],[(0,[z0,z40,z1,z2,z3,z4,z6]),(0,[z0,z394,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z395,z4,z6]),(0,[z0,z1,z115,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z396,z4,z6]),(0,[z0,z75,z1,z115,z2,z3,z6]),(0,[z0,z1,z2,z4,z130,z6,z13]),(0,[z0,z1,z2,z3,z4,z6,z397])],[(0,[z0,z1,z2,z3,z4,z67,z6]),(0,[z0,z1,z398,z2,z3,z4,z6]),(0,[z0,z1,z2,z399,z3,z4,z6]),(1,[z0,z1,z2,z247,z4,z6]),(0,[z0,z1,z2,z3,z400,z4,z6]),(0,[z0,z1,z2,z3,z34,z6,z349])],[(0,[z0,z186,z1,z2,z3,z4,z6]),(0,[z401,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z402,z6]),(0,[z0,z1,z2,z403,z3,z4,z6]),(0,[z404,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z130,z6])],[(0,[z0,z1,z2,z3,z405,z4,z6]),(1,[z0,z105,z2,z3,z8,z6]),(0,[z0,z1,z2,z406,z3,z4,z6]),(1,[z0,z1,z2,z3,z30,z6])],[(0,[z16,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z41,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z407,z4,z6]),(0,[z240,z1,z2,z57,z3,z4,z6]),(0,[z0,z1,z408,z2,z3,z4,z6]),(0,[z0,z254,z1,z2,z3,z34,z4])],[],[(0,[z409,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z410,z6]),(0,[z411,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z412]),(1,[z0,z38,z1,z2,z3,z34]),(0,[z0,z197,z1,z52,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z87]),(0,[z0,z1,z2,z3,z4,z334,z6]),(1,[z0,z1,z2,z3,z4,z229]),(0,[z0,z197,z1,z2,z169,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z270,z148,z4]),(0,[z0,z1,z52,z2,z3,z4,z87])],[(0,[z0,z413,z1,z2,z3,z4,z6]),(0,[z0,z197,z12,z1,z2,z3,z4])],[(1,[z0,z330,z1,z2,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z90])],[(1,[z0,z186,z1,z3,z4,z6]),(0,[z0,z414,z1,z2,z3,z4,z6]),(0,[z0,z415,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z115,z2,z3,z4])],[(0,[z0,z1,z416,z2,z3,z4,z6]),(0,[z417,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z418,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z419]),(0,[z0,z1,z2,z3,z4,z420,z6])],[(0,[z421,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z36]),(0,[z0,z105,z1,z374,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z37,z89]),(0,[z0,z422,z1,z2,z3,z4,z6])],[(0,[z66,z0,z1,z2,z3,z4,z278]),(0,[z0,z1,z2,z3,z8,z134,z6]),(0,[z0,z121,z1,z2,z3,z34,z6]),(0,[z0,z38,z75,z1,z2,z3,z6])]],
   [[(0,[z62,z0,z1,z2,z3,z34,z4]),(0,[z0,z119,z38,z1,z3,z4,z6]),(0,[z0,z1,z2,z423,z3,z4,z6])],[(0,[z16,z0,z1,z2,z319,z4,z6]),(0,[z424,z0,z1,z2,z3,z4,z6]),(0,[z425,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z426]),(1,[z0,z63,z128,z3,z4,z6]),(0,[z0,z105,z1,z2,z3,z8,z6]),(0,[z0,z1,z2,z3,z4,z229,z70]),(0,[z0,z427,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z428,z3,z4,z6]),(0,[z240,z0,z1,z2,z213,z4,z6]),(1,[z0,z64,z2,z56,z4,z6]),(0,[z0,z1,z369,z2,z169,z4,z6]),(0,[z0,z1,z2,z3,z429,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z430]),(0,[z0,z1,z2,z3,z431,z4,z6]),(0,[z0,z1,z2,z56,z213,z4,z6]),(0,[z0,z12,z1,z46,z2,z3,z4]),(0,[z0,z190,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z432]),(1,[z0,z1,z2,z3,z4,z248])],[(0,[z0,z433,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z434,z6]),(0,[z0,z435,z1,z2,z3,z4,z6]),(0,[z0,z105,z1,z2,z247,z4,z6]),(0,[z0,z1,z2,z436,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z437,z6])],[(0,[z0,z274,z1,z3,z4,z70,z6]),(0,[z0,z438,z1,z2,z3,z4,z6])],[(0,[z0,z12,z1,z2,z3,z4,z9]),(0,[z0,z1,z2,z3,z147,z4,z6]),(0,[z0,z1,z115,z3,z143,z4,z6]),(0,[z0,z1,z2,z439,z3,z4,z6]),(1,[z0,z31,z1,z3,z4,z32]),(0,[z0,z1,z440,z2,z3,z4,z6])],[(0,[z0,z441,z1,z2,z3,z4,z6]),(0,[z0,z27,z1,z2,z3,z4,z90]),(1,[z0,z1,z369,z53,z4,z6]),(0,[z0,z1,z2,z3,z4,z13,z87]),(0,[z0,z12,z1,z2,z3,z442,z4])]],
   [[(1,[z0,z1,z2,z319,z4,z6]),(1,[z240,z1,z2,z57,z4,z6]),(0,[z0,z277,z1,z2,z3,z4,z6]),(0,[z0,z1,z115,z2,z3,z96,z6]),(0,[z0,z1,z52,z2,z3,z4,z6]),(0,[z0,z365,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z443,z4,z6]),(0,[z0,z1,z2,z3,z4,z444,z6]),(1,[z0,z318,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z445,z4,z6]),(0,[z0,z1,z2,z3,z4,z446,z6])],[(0,[z0,z1,z2,z3,z4,z290,z6]),(0,[z0,z1,z2,z3,z447,z4,z6]),(0,[z91,z0,z27,z1,z2,z3,z4]),(0,[z0,z1,z448,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z449,z6]),(0,[z0,z31,z1,z2,z3,z4,z87]),(0,[z0,z1,z2,z3,z4,z450,z6])],[(0,[z0,z451,z1,z41,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z452,z6]),(0,[z45,z0,z64,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z32])],[(0,[z0,z453,z1,z2,z3,z4,z6]),(0,[z240,z0,z1,z2,z60,z4,z6]),(0,[z0,z1,z2,z3,z4,z248,z96]),(0,[z454,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z455,z3,z4,z6]),(0,[z0,z1,z2,z56,z60,z4,z6]),(0,[z0,z456,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z457,z4,z6])],[(0,[z62,z1,z2,z81,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z458,z6]),(0,[z0,z1,z2,z459,z3,z4,z6]),(0,[z26,z1,z2,z3,z4,z6,z89]),(0,[z0,z12,z105,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z148,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z460,z4,z6]),(0,[z0,z1,z2,z213,z22,z4,z6]),(0,[z240,z0,z190,z1,z2,z4,z6]),(0,[z461,z0,z1,z2,z3,z4,z6]),(0,[z0,z121,z1,z2,z3,z4,z6]),(0,[z0,z393,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z130]),(0,[z0,z1,z15,z2,z3,z4,z6]),(0,[z0,z462,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z67])],[(0,[z0,z1,z132,z128,z3,z4,z6]),(0,[z0,z1,z2,z463,z3,z4,z6]),(1,[z0,z149,z1,z2,z4,z6]),(0,[z0,z12,z1,z2,z3,z22,z4]),(0,[z464,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z465,z6])],[(0,[z42,z0,z41,z2,z3,z4,z6]),(0,[z0,z1,z2,z466,z3,z4,z6]),(1,[z0,z467,z1,z2,z3,z4]),(0,[z91,z0,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z468,z4,z6]),(0,[z0,z1,z2,z3,z4,z282,z6]),(0,[z0,z75,z1,z369,z2,z4,z6]),(0,[z0,z1,z115,z2,z76,z3,z6]),(0,[z0,z12,z1,z2,z76,z3,z4]),(0,[z245,z0,z1,z2,z3,z34,z4])],[(0,[z0,z1,z132,z2,z3,z4,z6]),(0,[z0,z469,z1,z2,z3,z4,z6]),(0,[z470,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z471,z6])],[(0,[z45,z0,z1,z2,z213,z4,z6]),(0,[z0,z1,z2,z3,z145,z4,z6]),(0,[z0,z1,z472,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z473]),(0,[z0,z1,z2,z474,z3,z4,z6])],[(0,[z0,z1,z475,z2,z3,z4,z6]),(0,[z476,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z374,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z270,z4,z6]),(0,[z0,z1,z2,z3,z442,z4,z6])],[(0,[z16,z0,z41,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z477,z4,z9]),(0,[z0,z478,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z152,z3,z4,z6])]],
   [[(0,[z0,z1,z479,z2,z3,z4,z6]),(0,[z480,z0,z1,z2,z3,z4,z6]),(0,[z481,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z60,z4])],[(1,[z0,z1,z2,z3,z4,z482]),(0,[z0,z483,z1,z2,z3,z4,z6]),(0,[z0,z484,z1,z2,z3,z4,z6]),(0,[z0,z197,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z349])],[(1,[z0,z433,z1,z2,z3,z4]),(0,[z0,z1,z485,z2,z3,z4,z6]),(0,[z66,z0,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z53,z3,z4,z6]),(0,[z0,z1,z408,z2,z3,z148,z4])],[(0,[z0,z1,z2,z3,z4,z6,z486]),(0,[z0,z12,z1,z2,z3,z4,z36]),(0,[z26,z0,z1,z2,z3,z4,z92]),(0,[z0,z1,z128,z3,z143,z4,z6]),(0,[z0,z64,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z349])],[(0,[z0,z98,z1,z41,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z487]),(0,[z0,z44,z46,z2,z3,z4,z6]),(0,[z0,z121,z1,z2,z3,z88,z6]),(0,[z0,z388,z1,z2,z3,z148,z6]),(0,[z0,z488,z1,z2,z3,z4,z6])],[(0,[z0,z489,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z490,z6,z90]),(0,[z0,z12,z31,z1,z2,z3,z4])],[(1,[z0,z1,z202,z3,z4,z6]),(0,[z0,z1,z2,z3,z262,z6,z90]),(0,[z0,z1,z2,z3,z4,z491,z6]),(1,[z0,z1,z52,z3,z4,z87]),(0,[z0,z31,z1,z2,z3,z4,z32])],[(0,[z0,z467,z1,z2,z3,z4,z36]),(0,[z0,z1,z2,z3,z492,z4,z6]),(0,[z0,z1,z2,z3,z493,z4,z6])]],
   [[(0,[z45,z240,z1,z2,z3,z4,z6]),(0,[z45,z0,z1,z2,z60,z4,z6]),(0,[z0,z1,z494,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z495,z6]),(0,[z0,z1,z2,z380,z3,z34,z4]),(0,[z0,z1,z2,z3,z496,z4,z6])],[(0,[z0,z1,z2,z3,z4,z482,z6]),(0,[z0,z497,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z498,z6]),(0,[z0,z1,z2,z3,z499,z4,z6]),(1,[z0,z1,z2,z3,z147,z6]),(0,[z0,z1,z2,z3,z500,z4,z6])],[(0,[z0,z1,z501,z2,z3,z4,z6]),(0,[z0,z12,z1,z369,z2,z3,z4])],[(0,[z502,z0,z1,z2,z3,z4,z6]),(0,[z45,z0,z190,z1,z2,z4,z6]),(1,[z0,z1,z2,z3,z4,z503]),(0,[z0,z1,z369,z2,z53,z4,z6])],[(0,[z42,z0,z1,z2,z3,z34,z4]),(0,[z0,z1,z369,z2,z3,z4,z6]),(0,[z0,z1,z93,z2,z3,z4,z96]),(0,[z0,z1,z115,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z395,z34,z4])],[(0,[z0,z1,z2,z3,z504,z4,z6]),(0,[z0,z277,z2,z3,z4,z36,z6]),(0,[z0,z1,z505,z2,z3,z4,z6]),(0,[z506,z0,z1,z2,z3,z4,z6]),(0,[z0,z507,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z508]),(0,[z0,z509,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z60,z4,z70,z6]),(0,[z0,z1,z2,z3,z4,z6,z13])],[(1,[z26,z1,z2,z3,z4,z89])],[(0,[z16,z1,z41,z2,z3,z4,z6]),(0,[z510,z0,z1,z2,z3,z4,z6]),(0,[z43,z1,z132,z2,z3,z4,z6]),(1,[z0,z44,z46,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z8,z4]),(0,[z511,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z512,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z13])]],
   [[(0,[z16,z0,z1,z2,z3,z34,z4]),(0,[z0,z433,z1,z41,z2,z3,z4]),(0,[z0,z1,z41,z2,z3,z34,z4]),(0,[z240,z0,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z513,z3,z4,z6]),(0,[z0,z1,z2,z514,z3,z4,z6]),(1,[z0,z1,z2,z4,z334,z6])],[(0,[z0,z1,z2,z515,z3,z4,z6])],[(0,[z0,z353,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z516,z4,z6]),(0,[z0,z12,z1,z2,z3,z134,z4]),(0,[z0,z1,z2,z517,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z32]),(0,[z0,z1,z2,z3,z4,z317,z6])],[(0,[z16,z0,z1,z2,z287,z4,z6]),(0,[z518,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z519]),(0,[z0,z1,z2,z76,z3,z34,z4])],[(0,[z0,z75,z1,z2,z3,z60,z6])],[(0,[z0,z1,z2,z57,z3,z4,z6]),(0,[z0,z1,z2,z3,z520,z4,z6])],[(0,[z62,z0,z38,z1,z3,z4,z6]),(0,[z0,z1,z3,z405,z4,z36,z6]),(0,[z0,z1,z2,z3,z4,z6,z521]),(0,[z0,z522,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z523,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z130])],[(0,[z0,z524,z1,z2,z4,z96,z6]),(1,[z0,z1,z2,z3,z4,z525]),(0,[z0,z1,z52,z2,z169,z3,z4]),(1,[z0,z1,z2,z3,z34,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z4,z6]),(0,[z0,z105,z1,z2,z3,z9,z6]),(0,[z0,z1,z2,z3,z526,z4,z6]),(0,[z0,z527,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z528,z3,z4,z6]),(0,[z0,z1,z2,z529,z3,z4,z6]),(0,[z0,z1,z2,z3,z530,z4,z6]),(0,[z531,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z532,z6]),(0,[z0,z533,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z534,z3,z4,z6])],[(0,[z535,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z536,z2,z3,z4,z6]),(0,[z0,z1,z2,z537,z3,z4,z6]),(1,[z0,z27,z2,z3,z4,z37]),(0,[z0,z538,z1,z2,z3,z4,z6])],[(0,[z91,z0,z1,z2,z3,z4,z6])],[(1,[z0,z40,z1,z2,z3,z6]),(0,[z539,z0,z1,z2,z3,z4,z6]),(0,[z0,z38,z1,z53,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z540,z6]),(0,[z0,z1,z2,z3,z4,z541,z6]),(0,[z0,z1,z2,z3,z4,z542,z6]),(0,[z0,z105,z1,z2,z3,z4,z503]),(0,[z0,z1,z2,z543,z3,z4,z6]),(0,[z0,z1,z2,z3,z429,z34,z4])],[(0,[z0,z1,z2,z3,z544,z4,z6]),(1,[z45,z1,z2,z213,z4,z6]),(0,[z0,z190,z1,z2,z3,z34,z4]),(0,[z0,z1,z545,z2,z3,z4,z6]),(0,[z0,z546,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z547,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z60,z4]),(0,[z0,z218,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z548,z6]),(0,[z0,z1,z2,z3,z549,z4,z6]),(0,[z0,z112,z1,z2,z3,z4,z90]),(0,[z0,z38,z1,z2,z3,z143,z6]),(0,[z0,z197,z1,z2,z3,z4,z13]),(0,[z0,z1,z2,z3,z249,z34,z4])]],
   [[(1,[z0,z259,z1,z3,z4,z6]),(0,[z0,z63,z2,z128,z3,z4,z6]),(0,[z0,z1,z2,z3,z477,z4,z6]),(0,[z0,z1,z2,z3,z550,z4,z6])],[(0,[z0,z1,z2,z551,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z349])],[(0,[z552,z0,z1,z2,z3,z4,z6]),(0,[z553,z0,z1,z2,z3,z4,z6]),(0,[z66,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z124,z6]),(0,[z0,z1,z2,z169,z3,z4,z130]),(1,[z0,z1,z3,z4,z298,z6])],[(0,[z0,z1,z2,z3,z554,z4,z6]),(0,[z0,z1,z2,z3,z4,z555,z6]),(0,[z45,z0,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z106,z4,z6]),(0,[z0,z1,z2,z3,z556,z4,z6]),(0,[z0,z1,z52,z2,z3,z34,z4]),(0,[z0,z209,z1,z2,z3,z4,z6])],[(0,[z240,z0,z64,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z87]),(0,[z0,z1,z2,z3,z443,z34,z4]),(0,[z557,z0,z1,z2,z3,z4,z6])],[(0,[z0,z12,z1,z2,z57,z3,z4]),(0,[z0,z1,z2,z3,z558,z4,z6]),(0,[z0,z1,z53,z3,z143,z4,z6]),(0,[z0,z1,z2,z76,z3,z60,z6]),(0,[z0,z1,z2,z3,z88,z4,z6])],[(0,[z0,z1,z81,z128,z3,z4,z6]),(1,[z0,z2,z3,z145,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z559]),(0,[z0,z1,z2,z3,z4,z560,z6]),(0,[z0,z1,z2,z3,z4,z561,z6])],[(0,[z0,z1,z2,z3,z4,z562,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z563]),(0,[z564,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z565]),(0,[z0,z1,z2,z3,z4,z566,z6])],[(0,[z0,z98,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z567,z4,z6]),(0,[z0,z1,z2,z3,z568,z4,z6]),(0,[z0,z569,z1,z2,z3,z4,z6]),(0,[z0,z44,z12,z1,z2,z3,z4]),(0,[z0,z105,z1,z2,z3,z34,z4]),(0,[z0,z197,z1,z2,z4,z130,z6])],[(0,[z0,z570,z1,z2,z3,z4,z6]),(0,[z0,z571,z1,z2,z3,z4,z6]),(0,[z572,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z573,z4,z6]),(0,[z0,z1,z2,z3,z148,z34,z4]),(0,[z0,z1,z574,z2,z3,z4,z6]),(0,[z0,z215,z1,z2,z3,z4,z6])],[(0,[z0,z12,z33,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z8,z36,z6]),(0,[z0,z1,z2,z152,z4,z6,z87]),(0,[z0,z1,z2,z3,z34,z4,z575])],[(0,[z576,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z35,z4]),(0,[z0,z112,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z577,z6])],[(0,[z0,z1,z2,z3,z4,z578,z6]),(0,[z42,z33,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z579,z4,z6]),(0,[z0,z1,z2,z3,z134,z9,z6]),(0,[z0,z1,z2,z3,z4,z580,z6]),(0,[z91,z26,z1,z2,z3,z4,z6]),(0,[z0,z581,z1,z2,z3,z4,z6])],[(0,[z0,z582,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z583,z4,z6]),(0,[z0,z584,z1,z2,z3,z4,z6]),(0,[z0,z121,z1,z2,z3,z8,z6]),(0,[z0,z1,z2,z3,z4,z585,z6])],[(0,[z0,z1,z132,z2,z3,z34,z4]),(0,[z586,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z96,z6])]],
   [[(0,[z0,z1,z2,z81,z3,z4,z6]),(0,[z240,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z52,z2,z3,z4]),(0,[z587,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z588,z2,z3,z4,z6])],[(0,[z0,z589,z1,z2,z3,z4,z6]),(0,[z0,z590,z1,z2,z3,z4,z6]),(0,[z109,z0,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z591,z6]),(0,[z0,z1,z2,z56,z3,z4,z6])],[(0,[z0,z592,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z0,z593,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z594,z6]),(0,[z0,z1,z2,z3,z4,z6,z122]),(0,[z0,z12,z12,z1,z2,z3,z4])],[(0,[z91,z0,z1,z2,z3,z4,z89]),(0,[z480,z0,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z595,z3,z4,z6])],[(0,[z0,z596,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z34,z4]),(0,[z0,z597,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z598,z6]),(0,[z0,z1,z2,z3,z599,z4,z6]),(0,[z0,z1,z600,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z148,z4]),(0,[z0,z1,z369,z2,z4,z130,z6]),(0,[z0,z1,z2,z3,z4,z6,z601]),(0,[z0,z197,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z34,z4,z6])],[(0,[z0,z1,z2,z53,z3,z34,z4])],[(1,[z0,z483,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z602,z6]),(0,[z0,z1,z2,z3,z4,z37,z92]),(0,[z0,z1,z2,z128,z3,z4,z6]),(0,[z0,z64,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z603,z3,z4,z6])],[(0,[z0,z1,z2,z3,z604,z4,z6]),(0,[z0,z1,z605,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z0,z606,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z607,z3,z4,z6]),(0,[z608,z0,z1,z2,z3,z4,z6]),(0,[z0,z75,z1,z2,z56,z4,z6]),(1,[z0,z1,z2,z3,z477,z4]),(1,[z0,z1,z408,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z341,z6]),(0,[z0,z1,z2,z3,z4,z609,z6]),(0,[z0,z75,z1,z2,z3,z70,z6]),(0,[z610,z0,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z92,z6,z89]),(0,[z0,z1,z2,z3,z611,z4,z6]),(0,[z0,z1,z2,z169,z3,z4,z13]),(0,[z0,z1,z2,z3,z34,z612,z4])],[(0,[z0,z613,z1,z2,z3,z4,z6]),(0,[z0,z1,z614,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z615,z6])],[(0,[z616,z0,z1,z2,z3,z4,z6]),(0,[z109,z1,z2,z3,z4,z36,z6]),(0,[z0,z1,z2,z617,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z92,z90])],[(0,[z0,z1,z2,z3,z4,z6,z618]),(0,[z0,z1,z2,z3,z619,z4,z6])],[(0,[z16,z0,z1,z2,z3,z4,z482]),(1,[z66,z1,z2,z3,z134,z6]),(0,[z0,z1,z2,z3,z4,z498,z6]),(0,[z0,z620,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z621,z3,z4,z6])],[],[(0,[z66,z1,z2,z3,z134,z4,z6]),(0,[z0,z105,z1,z11,z3,z4,z6]),(0,[z0,z1,z369,z2,z3,z34,z4])]],
   [[(1,[z0,z353,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z622]),(0,[z0,z1,z2,z3,z4,z6,z623]),(0,[z91,z0,z1,z2,z3,z498,z6])],[(0,[z0,z624,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z34,z36]),(0,[z0,z38,z1,z2,z3,z34,z6]),(0,[z0,z12,z1,z2,z3,z34,z6])],[(0,[z0,z33,z1,z2,z3,z4,z6]),(0,[z16,z0,z1,z202,z3,z4,z6]),(0,[z0,z1,z2,z3,z625,z4,z6]),(0,[z0,z12,z1,z2,z3,z4,z87]),(0,[z0,z1,z3,z4,z317,z70,z6]),(0,[z0,z1,z2,z3,z626,z4,z6])],[(0,[z45,z0,z1,z2,z3,z4,z6]),(0,[z627,z0,z1,z2,z3,z4,z6]),(1,[z109,z1,z2,z3,z36,z6]),(0,[z0,z1,z628,z2,z3,z4,z6])],[(0,[z629,z0,z1,z2,z3,z4,z6]),(0,[z0,z630,z1,z2,z3,z4,z6]),(0,[z0,z631,z1,z2,z3,z4,z6])],[(1,[z0,z1,z3,z405,z4,z6]),(0,[z0,z190,z64,z2,z3,z4,z6]),(0,[z0,z1,z2,z632,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z143,z4]),(0,[z0,z12,z1,z2,z77,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z633]),(0,[z0,z119,z1,z3,z148,z4,z6]),(0,[z0,z31,z1,z2,z3,z4,z6])],[(0,[z0,z44,z1,z128,z3,z4,z6]),(0,[z0,z634,z1,z2,z3,z4,z6]),(0,[z0,z1,z115,z2,z3,z4,z164]),(0,[z0,z318,z1,z2,z3,z4,z70])]],
   [[(0,[z0,z635,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z636,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z637,z6])],[(0,[z0,z44,z1,z2,z3,z4,z6]),(0,[z0,z638,z1,z2,z3,z4,z6]),(0,[z0,z639,z1,z2,z3,z4,z6]),(0,[z0,z38,z1,z3,z4,z96,z6]),(0,[z0,z1,z2,z76,z3,z70,z6]),(0,[z0,z640,z1,z2,z3,z4,z6])],[(0,[z0,z1,z46,z132,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z89]),(0,[z0,z641,z1,z2,z3,z4,z6])],[(0,[z642,z0,z1,z2,z3,z4,z6]),(0,[z0,z75,z1,z2,z22,z4,z6]),(0,[z643,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z644,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z89]),(1,[z0,z1,z2,z3,z106,z6]),(0,[z0,z1,z2,z3,z645,z4,z6]),(0,[z0,z112,z1,z2,z3,z4,z6]),(0,[z0,z119,z1,z2,z60,z4,z6]),(0,[z0,z1,z385,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z612,z4,z6])],[(0,[z0,z1,z2,z3,z646,z4,z6]),(0,[z0,z1,z2,z3,z143,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z14])],[(0,[z91,z0,z112,z1,z2,z3,z4]),(0,[z91,z0,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z4,z647,z6]),(0,[z0,z1,z2,z648,z3,z4,z6]),(0,[z0,z1,z2,z3,z124,z6,z87])],[(0,[z0,z1,z2,z649,z3,z4,z6]),(0,[z102,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z115,z2,z3,z4,z525])]],
   [[(0,[z0,z1,z650,z2,z3,z4,z6]),(0,[z0,z38,z1,z128,z3,z4,z6]),(0,[z0,z1,z369,z2,z148,z4,z6]),(0,[z0,z108,z1,z2,z3,z4,z6])],[(1,[z0,z451,z1,z2,z3,z6]),(0,[z109,z0,z1,z2,z3,z4,z6]),(0,[z0,z259,z1,z2,z3,z4,z6]),(0,[z651,z0,z1,z2,z3,z4,z6]),(0,[z652,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z164]),(0,[z0,z1,z3,z4,z32,z6,z87]),(0,[z0,z12,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z653,z4,z6])],[(0,[z0,z1,z654,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z655,z6]),(0,[z0,z1,z2,z3,z4,z656,z6]),(0,[z0,z1,z2,z657,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z658,z6])],[(0,[z66,z0,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z659,z3,z4,z6])],[(0,[z0,z467,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z660,z6]),(1,[z0,z119,z1,z148,z4,z6])],[(0,[z0,z451,z1,z2,z3,z4,z6]),(0,[z557,z0,z1,z2,z3,z34,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z661]),(0,[z0,z1,z2,z3,z4,z6,z662]),(0,[z0,z524,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z130,z32]),(0,[z0,z1,z2,z3,z88,z34,z4])],[(0,[z0,z1,z2,z3,z4,z6,z663]),(0,[z0,z1,z2,z3,z4,z6,z664]),(0,[z0,z1,z2,z665,z3,z4,z6]),(0,[z666,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z503]),(0,[z0,z667,z1,z2,z3,z4,z6])],[(0,[z0,z668,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z669,z6]),(1,[z0,z1,z2,z3,z490,z6]),(0,[z0,z670,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z76,z3,z4,z656]),(0,[z671,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z672,z6]),(0,[z1,z2,z57,z3,z213,z4,z6]),(0,[z66,z0,z1,z2,z3,z134,z6]),(0,[z673,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z674,z6]),(0,[z0,z1,z2,z3,z490,z4,z6]),(0,[z0,z1,z2,z3,z675,z4,z6]),(0,[z0,z676,z1,z2,z3,z4,z6])],[(0,[z0,z330,z1,z41,z2,z4,z6]),(0,[z42,z0,z121,z2,z3,z4,z6]),(1,[z43,z1,z132,z3,z4,z6]),(0,[z0,z1,z677,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z678,z4,z6]),(0,[z0,z1,z2,z3,z262,z4,z6]),(1,[z0,z38,z1,z3,z96,z6]),(1,[z0,z524,z1,z2,z4,z6]),(0,[z0,z1,z2,z76,z3,z4,z264])],[(0,[z0,z1,z679,z2,z3,z4,z6]),(0,[z0,z1,z680,z2,z3,z4,z6]),(0,[z0,z121,z1,z2,z3,z9,z6])],[(0,[z0,z1,z2,z3,z4,z6,z681]),(0,[z0,z1,z2,z3,z88,z134,z6]),(0,[z0,z1,z2,z3,z4,z682,z6]),(0,[z0,z38,z1,z2,z3,z88,z6]),(0,[z0,z1,z2,z3,z683,z4,z6]),(1,[z0,z1,z2,z3,z4,z656]),(0,[z0,z1,z2,z169,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z88,z6])],[(0,[z16,z0,z1,z386,z3,z4,z6]),(0,[z0,z1,z2,z29,z3,z4,z6]),(0,[z0,z27,z1,z2,z3,z4,z6]),(0,[z0,z684,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z685]),(1,[z0,z1,z2,z3,z34,z349]),(0,[z0,z12,z1,z2,z595,z3,z4])]],
   [[(0,[z0,z686,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z264])],[(0,[z0,z274,z1,z2,z3,z4,z6])],[(0,[z43,z0,z38,z1,z3,z4,z6]),(0,[z0,z1,z2,z76,z60,z4,z6])],[(0,[z0,z1,z2,z81,z3,z34,z4]),(0,[z0,z1,z115,z2,z3,z143,z6]),(0,[z0,z12,z1,z2,z3,z143,z4])],[(0,[z16,z42,z1,z2,z3,z4,z6]),(0,[z687,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z56,z3,z34,z4]),(0,[z688,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z689,z2,z3,z4,z6]),(0,[z0,z119,z1,z2,z169,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z525])],[(1,[z0,z1,z386,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z278]),(0,[z0,z690,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z691,z6]),(0,[z0,z388,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z32,z6])],[(0,[z1,z2,z3,z134,z4,z36,z6]),(0,[z0,z119,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z34,z34,z4])]],
   [[(0,[z0,z483,z1,z41,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z92,z6]),(0,[z0,z692,z1,z2,z3,z4,z6]),(0,[z693,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z128,z3,z34,z4]),(0,[z0,z38,z1,z2,z3,z96,z6]),(1,[z0,z1,z2,z4,z341,z6])],[(0,[z0,z12,z1,z2,z3,z4,z89]),(0,[z0,z1,z2,z3,z694,z4,z6]),(0,[z0,z1,z2,z3,z4,z695,z6]),(0,[z0,z1,z2,z3,z34,z4,z450]),(0,[z0,z1,z2,z3,z4,z575,z6])],[(0,[z0,z696,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z697]),(0,[z0,z1,z698,z2,z3,z4,z6]),(0,[z699,z0,z1,z2,z3,z4,z6])],[(0,[z0,z75,z12,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z700,z4,z6]),(0,[z62,z0,z44,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z213,z4,z6]),(0,[z0,z1,z2,z3,z34,z134,z6]),(0,[z0,z12,z27,z1,z2,z3,z4]),(0,[z0,z701,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z702,z4,z6]),(0,[z0,z31,z1,z2,z169,z3,z4]),(0,[z0,z151,z12,z1,z2,z3,z4])],[(0,[z0,z1,z46,z81,z3,z4,z6]),(0,[z0,z121,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z4,z703,z6])],[(0,[z0,z1,z2,z3,z4,z704,z6]),(0,[z0,z705,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z706,z4,z6]),(0,[z0,z1,z125,z2,z3,z4,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z451,z353,z1,z3,z6]),(0,[z0,z1,z3,z4,z6,z707]),(0,[z0,z1,z2,z3,z4,z708]),(0,[z0,z253,z46,z3,z4,z6]),(0,[z0,z1,z2,z169,z140,z13])],[(0,[z0,z121,z105,z2,z3,z34]),(0,[z0,z105,z1,z374,z3,z34]),(0,[z0,z1,z2,z152,z4,z122]),(0,[z0,z1,z2,z3,z709,z4]),(0,[z0,z1,z2,z152,z4,z6]),(0,[z0,z1,z2,z3,z4,z710])],[(0,[z1,z2,z711,z213,z4,z6]),(0,[z0,z1,z2,z712,z4,z6]),(0,[z0,z274,z75,z1,z2,z6])],[(0,[z0,z1,z2,z713,z4,z6]),(0,[z43,z1,z132,z3,z34,z4]),(0,[z0,z1,z2,z3,z106,z6]),(0,[z0,z1,z2,z3,z4,z714]),(0,[z0,z388,z1,z2,z3,z34]),(0,[z0,z715,z1,z2,z4,z6])],[(0,[z0,z1,z2,z3,z716,z4]),(0,[z0,z1,z2,z3,z717,z4]),(0,[z0,z1,z2,z3,z140,z6])],[(0,[z0,z1,z2,z3,z718,z6])],[(0,[z0,z12,z330,z1,z2,z4]),(0,[z0,z435,z128,z3,z4,z6]),(0,[z0,z719,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z720,z6]),(0,[z16,z451,z41,z2,z3,z6]),(0,[z0,z1,z2,z3,z34,z555]),(0,[z0,z12,z63,z128,z3,z4]),(0,[z0,z721,z1,z2,z4,z6]),(1,[z0,z38,z524,z1,z6])]],
   [[(0,[z0,z1,z2,z3,z722,z4]),(0,[z0,z1,z2,z3,z723,z6]),(0,[z62,z1,z724,z3,z4,z6]),(0,[z0,z1,z2,z3,z725,z4]),(0,[z0,z1,z2,z3,z726,z6]),(0,[z0,z1,z2,z3,z727,z4]),(0,[z0,z1,z2,z3,z4,z728]),(0,[z0,z1,z2,z152,z4,z130])],[(0,[z16,z0,z451,z2,z3,z6]),(0,[z0,z2,z3,z4,z729,z90]),(0,[z0,z1,z730,z148,z4,z6]),(0,[z0,z1,z2,z76,z170,z6])],[(0,[z0,z731,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z732]),(0,[z45,z246,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z733]),(0,[z0,z1,z2,z3,z734,z6]),(0,[z0,z735,z1,z3,z4,z6])],[(0,[z0,z1,z2,z736,z4,z6]),(0,[z352,z1,z2,z3,z4,z92]),(0,[z0,z12,z1,z374,z3,z4]),(0,[z0,z38,z1,z385,z3,z34]),(0,[z0,z38,z1,z3,z575,z6]),(1,[z0,z274,z75,z1,z6]),(0,[z0,z12,z1,z2,z3,z140])],[(0,[z0,z1,z2,z3,z737,z6]),(0,[z0,z738,z1,z3,z4,z6]),(0,[z0,z739,z2,z3,z4,z6]),(0,[z0,z38,z524,z1,z4,z6]),(0,[z0,z1,z2,z3,z124,z525])],[(0,[z0,z740,z1,z2,z3,z4]),(0,[z62,z12,z1,z81,z3,z4]),(0,[z0,z597,z2,z3,z8,z6]),(0,[z0,z121,z2,z3,z477,z9]),(0,[z0,z1,z741,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z742]),(0,[z210,z0,z1,z2,z3,z30])],[(0,[z0,z1,z3,z743,z4,z6]),(0,[z0,z1,z2,z3,z744,z6]),(0,[z0,z1,z3,z34,z405,z4]),(0,[z0,z149,z1,z2,z34,z36]),(0,[z0,z1,z745,z3,z4,z6]),(0,[z0,z1,z3,z143,z746,z6]),(0,[z0,z1,z2,z60,z747,z6])],[(0,[z16,z41,z2,z3,z4,z17]),(0,[z0,z2,z302,z145,z4,z6]),(0,[z0,z335,z1,z3,z4,z32])]],
   [[(0,[z0,z1,z386,z287,z4,z6]),(0,[z0,z1,z2,z3,z748,z6]),(0,[z0,z1,z2,z749,z4,z6]),(0,[z109,z149,z1,z2,z36,z6]),(0,[z0,z489,z1,z2,z3,z34]),(0,[z0,z1,z2,z750,z4,z6])],[(0,[z0,z105,z1,z2,z3,z67]),(0,[z0,z1,z2,z751,z4,z6]),(0,[z0,z1,z2,z3,z490,z6]),(0,[z0,z38,z524,z1,z3,z6]),(0,[z0,z1,z2,z3,z34,z280])],[(0,[z0,z752,z1,z3,z4,z6]),(0,[z0,z1,z3,z4,z229,z317]),(0,[z0,z12,z1,z753,z3,z4])],[(0,[z0,z451,z186,z1,z3,z6]),(0,[z0,z98,z483,z1,z2,z4]),(0,[z109,z1,z2,z302,z36,z6]),(0,[z0,z313,z1,z2,z3,z34]),(0,[z0,z524,z1,z2,z4,z6]),(0,[z0,z754,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z34,z755]),(0,[z0,z1,z756,z2,z3,z4]),(0,[z0,z12,z1,z2,z4,z341]),(0,[z0,z1,z2,z169,z550,z4]),(0,[z0,z1,z757,z3,z4,z6]),(0,[z0,z1,z3,z4,z758,z6])],[(0,[z0,z1,z2,z3,z4,z759]),(0,[z1,z2,z3,z744,z36,z6]),(0,[z0,z121,z1,z2,z3,z67]),(0,[z66,z12,z1,z2,z3,z134]),(0,[z0,z1,z2,z380,z4,z130])],[(0,[z0,z1,z2,z760,z4,z6]),(0,[z0,z1,z3,z143,z325,z6]),(0,[z0,z592,z1,z2,z3,z34]),(0,[z0,z1,z2,z3,z34,z110]),(0,[z0,z2,z3,z761,z9,z6]),(0,[z0,z1,z3,z730,z4,z6]),(0,[z0,z1,z2,z3,z34,z349])],[(0,[z0,z277,z2,z3,z34,z6]),(0,[z0,z1,z2,z34,z302,z4]),(0,[z0,z1,z762,z2,z3,z4]),(0,[z0,z1,z11,z3,z34,z4]),(0,[z0,z1,z385,z3,z249,z4])]],
   [[(0,[z0,z1,z2,z3,z499,z34]),(0,[z0,z75,z1,z2,z3,z164]),(1,[z0,z1,z2,z4,z763]),(0,[z0,z1,z2,z169,z4,z763])],[(0,[z0,z1,z2,z3,z477,z36])],[(0,[z0,z1,z2,z764,z4,z6]),(0,[z0,z1,z2,z765,z4,z6]),(0,[z0,z1,z374,z29,z4,z6]),(0,[z0,z1,z115,z2,z3,z34]),(0,[z0,z524,z1,z2,z4,z248]),(0,[z0,z1,z125,z3,z140,z6]),(0,[z0,z215,z1,z2,z4,z14])],[(0,[z0,z1,z2,z3,z4,z766]),(0,[z0,z1,z2,z3,z106,z89]),(0,[z0,z1,z115,z3,z297,z6]),(0,[z0,z1,z125,z3,z4,z87])],[(0,[z0,z1,z2,z3,z767,z6]),(0,[z768,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z659,z3,z34]),(0,[z0,z105,z1,z2,z3,z477]),(1,[z0,z1,z2,z3,z709]),(0,[z0,z1,z3,z4,z746,z6]),(0,[z0,z38,z1,z474,z3,z6]),(0,[z0,z1,z2,z769,z4,z6])],[(0,[z0,z1,z202,z3,z4,z482]),(0,[z0,z1,z3,z4,z770,z6]),(0,[z0,z64,z2,z771,z4,z6]),(0,[z0,z1,z11,z247,z4,z6]),(0,[z0,z1,z2,z3,z4,z772]),(0,[z0,z1,z2,z3,z773,z6]),(0,[z0,z1,z2,z774,z3,z4]),(0,[z0,z1,z2,z3,z34,z304])],[(0,[z0,z1,z3,z775,z4,z6]),(0,[z0,z701,z1,z2,z3,z34]),(0,[z0,z12,z1,z3,z4,z317])],[(0,[z0,z186,z330,z1,z4,z6]),(0,[z0,z1,z2,z3,z34,z325]),(0,[z0,z259,z1,z3,z35,z4]),(0,[z0,z1,z115,z2,z3,z656]),(0,[z0,z1,z2,z152,z4,z13]),(0,[z0,z75,z1,z2,z3,z34])]],
   [[(0,[z0,z38,z1,z128,z3,z34]),(0,[z0,z121,z1,z2,z3,z477]),(0,[z0,z1,z2,z4,z341,z6]),(0,[z0,z1,z369,z4,z577,z6])],[],[(0,[z0,z1,z2,z287,z4,z17]),(0,[z0,z1,z2,z3,z4,z776]),(0,[z0,z1,z2,z3,z777,z6]),(0,[z0,z778,z1,z2,z3,z4]),(0,[z0,z1,z115,z2,z3,z779]),(0,[z0,z274,z1,z3,z4,z229]),(0,[z0,z1,z2,z34,z4,z780]),(0,[z0,z1,z781,z3,z34,z4])],[(0,[z0,z1,z2,z3,z34,z384]),(0,[z0,z105,z2,z29,z8,z6]),(0,[z0,z782,z1,z2,z3,z4]),(0,[z0,z38,z524,z1,z96,z6]),(0,[z0,z1,z52,z152,z4,z87])],[(0,[z0,z1,z724,z3,z4,z6])],[(0,[z0,z277,z467,z2,z3,z4]),(0,[z1,z2,z3,z4,z783,z6]),(0,[z0,z1,z784,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z490]),(0,[z0,z1,z2,z3,z4,z755]),(0,[z0,z112,z1,z2,z3,z490])],[(0,[z0,z2,z3,z8,z290,z6]),(0,[z0,z1,z2,z3,z4,z785]),(0,[z0,z786,z1,z2,z4,z6]),(0,[z309,z1,z2,z3,z4,z89])],[(0,[z0,z12,z1,z2,z3,z116]),(0,[z0,z1,z2,z3,z4,z787]),(0,[z0,z606,z46,z3,z4,z6]),(0,[z0,z274,z1,z3,z4,z6]),(0,[z0,z253,z1,z2,z3,z34]),(0,[z0,z1,z125,z169,z4,z13])]],
   [[(0,[z0,z1,z2,z788,z4,z6]),(0,[z0,z1,z2,z3,z4,z789]),(0,[z0,z1,z2,z3,z34,z363]),(0,[z0,z12,z1,z2,z152,z4])],[(0,[z0,z1,z2,z3,z790,z6]),(0,[z0,z1,z386,z319,z4,z6]),(0,[z0,z467,z1,z2,z3,z88]),(0,[z0,z1,z2,z3,z490,z89]),(0,[z0,z1,z2,z3,z4,z729])],[(0,[z0,z353,z1,z3,z34,z4]),(0,[z0,z1,z2,z791,z4,z6]),(0,[z0,z1,z2,z3,z792,z6]),(0,[z0,z1,z793,z3,z4,z6]),(0,[z0,z388,z1,z53,z3,z6])],[(0,[z0,z1,z2,z3,z794,z4]),(0,[z0,z149,z1,z2,z3,z34]),(0,[z1,z2,z3,z134,z744,z6]),(0,[z0,z1,z2,z29,z4,z6]),(0,[z666,z0,z121,z2,z3,z6]),(0,[z0,z1,z125,z3,z4,z122]),(0,[z0,z1,z125,z3,z4,z6]),(0,[z0,z38,z1,z93,z3,z96]),(0,[z0,z1,z2,z76,z3,z164])],[(0,[z0,z795,z2,z3,z4,z6])],[(0,[z0,z1,z2,z4,z796,z6]),(0,[z0,z1,z2,z3,z36,z67]),(0,[z0,z12,z1,z2,z302,z4]),(0,[z26,z1,z2,z3,z4,z766]),(0,[z0,z1,z2,z169,z231,z13])],[(0,[z0,z1,z2,z3,z4,z797]),(0,[z0,z259,z1,z2,z3,z34]),(0,[z0,z1,z302,z405,z4,z6]),(0,[z0,z178,z1,z2,z3,z34]),(0,[z0,z105,z1,z2,z3,z34]),(0,[z0,z119,z1,z675,z4,z6])],[(0,[z0,z1,z2,z798,z4,z6])]],
   [[(0,[z0,z98,z353,z1,z4,z6]),(0,[z0,z1,z2,z3,z799,z4]),(0,[z0,z1,z800,z3,z4,z6])],[(0,[z0,z1,z801,z2,z3,z4]),(0,[z0,z1,z802,z3,z4,z6]),(0,[z0,z1,z2,z3,z231,z6]),(0,[z0,z1,z2,z3,z88,z803])],[(0,[z0,z804,z1,z2,z4,z6]),(0,[z109,z1,z2,z3,z35,z36]),(0,[z0,z121,z1,z2,z3,z34]),(0,[z0,z1,z3,z4,z317,z6]),(0,[z0,z1,z53,z4,z491,z6]),(0,[z0,z670,z1,z2,z3,z34]),(0,[z0,z1,z2,z76,z3,z34])],[(0,[z0,z1,z2,z3,z290,z6]),(0,[z0,z1,z2,z3,z4,z805]),(0,[z109,z1,z2,z3,z744,z6]),(0,[z0,z1,z2,z3,z34,z5]),(0,[z0,z1,z448,z2,z3,z34]),(0,[z0,z1,z53,z3,z270,z4])],[(0,[z0,z806,z1,z2,z3,z4]),(0,[z0,z277,z2,z3,z88,z6]),(0,[z0,z259,z1,z3,z34,z36]),(0,[z0,z467,z1,z2,z3,z498]),(0,[z0,z190,z2,z771,z4,z6]),(0,[z0,z1,z115,z3,z653,z6]),(0,[z0,z1,z2,z152,z34,z4]),(0,[z0,z1,z2,z76,z3,z807])],[(0,[z0,z1,z3,z4,z808,z6]),(0,[z0,z1,z2,z3,z147,z34]),(0,[z480,z0,z2,z3,z4,z450])],[(0,[z0,z1,z3,z809,z4,z6]),(0,[z109,z259,z1,z3,z36,z6]),(0,[z0,z1,z810,z3,z4,z6]),(0,[z0,z1,z2,z499,z60,z6]),(0,[z0,z1,z374,z3,z34,z6]),(0,[z0,z1,z2,z169,z4,z122]),(0,[z0,z1,z2,z3,z34,z30]),(0,[z0,z1,z3,z4,z32,z728]),(0,[z0,z75,z318,z1,z2,z70]),(0,[z0,z715,z1,z2,z34,z4])],[(0,[z0,z1,z811,z3,z4,z6]),(0,[z16,z98,z41,z2,z4,z6]),(0,[z0,z353,z40,z1,z3,z6]),(0,[z0,z812,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z813]),(1,[z0,z2,z3,z761,z6]),(0,[z0,z38,z524,z1,z2,z6]),(0,[z0,z1,z3,z4,z728,z87])]],
   [[(0,[z0,z12,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z814]),(0,[z0,z98,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z815,z6]),(0,[z0,z816,z1,z2,z4,z6]),(0,[z240,z308,z1,z2,z4,z6]),(0,[z0,z1,z3,z817,z4,z6]),(0,[z0,z1,z3,z34,z405,z36]),(0,[z0,z112,z1,z2,z3,z106]),(0,[z0,z38,z1,z3,z658,z6])],[(0,[z0,z1,z2,z818,z3,z4]),(0,[z26,z441,z1,z2,z3,z4]),(0,[z0,z2,z56,z771,z4,z6])],[(0,[z0,z1,z386,z3,z4,z482]),(0,[z0,z353,z433,z1,z3,z4]),(0,[z0,z1,z2,z3,z819,z6]),(0,[z0,z1,z52,z3,z4,z728]),(0,[z0,z1,z2,z3,z820,z4]),(0,[z0,z1,z2,z3,z4,z763]),(0,[z0,z39,z1,z2,z3,z140])],[(0,[z0,z1,z2,z319,z4,z17]),(0,[z0,z1,z821,z2,z3,z4]),(0,[z0,z822,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z823]),(0,[z0,z824,z1,z2,z3,z6])],[(0,[z0,z825,z1,z2,z3,z6]),(0,[z109,z2,z3,z145,z36,z6]),(0,[z0,z1,z2,z826,z4,z6]),(0,[z1,z2,z3,z4,z827,z6]),(0,[z0,z1,z2,z3,z828,z6]),(0,[z0,z119,z1,z408,z148,z4]),(0,[z0,z1,z2,z3,z829,z4]),(0,[z0,z1,z2,z152,z30,z6])],[(0,[z0,z1,z2,z3,z116,z6]),(0,[z0,z1,z2,z3,z830,z6]),(0,[z0,z1,z2,z4,z831,z6]),(0,[z0,z119,z1,z52,z169,z4]),(0,[z0,z1,z2,z3,z832,z4]),(0,[z0,z1,z2,z833,z4,z6])],[(0,[z0,z1,z2,z3,z834,z6]),(0,[z0,z835,z1,z2,z3,z4]),(0,[z0,z1,z836,z3,z4,z6])],[(0,[z0,z149,z467,z1,z2,z4]),(0,[z1,z2,z3,z837,z4,z6]),(0,[z0,z105,z374,z3,z8,z6]),(0,[z0,z1,z838,z3,z4,z6]),(0,[z0,z1,z2,z3,z839,z6]),(0,[z0,z676,z1,z2,z3,z34])]],
   [[(0,[z0,z119,z1,z148,z34,z4]),(0,[z0,z1,z2,z3,z4,z840]),(0,[z0,z841,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z842])],[(0,[z0,z2,z3,z843,z4,z6]),(0,[z0,z46,z739,z3,z4,z6]),(0,[z0,z388,z12,z1,z2,z3]),(0,[z0,z1,z2,z34,z4,z341])],[(0,[z0,z1,z2,z3,z4,z844]),(0,[z0,z1,z2,z3,z4,z845]),(0,[z0,z1,z2,z846,z4,z6]),(0,[z0,z524,z12,z1,z2,z4])],[(0,[z0,z98,z186,z1,z4,z6]),(0,[z0,z1,z2,z3,z847,z4]),(0,[z0,z1,z2,z3,z848,z6]),(0,[z0,z121,z2,z3,z34,z450]),(0,[z0,z1,z2,z750,z34,z4])],[(0,[z0,z433,z330,z1,z2,z4]),(0,[z0,z75,z1,z369,z2,z34]),(0,[z0,z849,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z803,z349])],[(0,[z0,z1,z2,z3,z4,z850]),(0,[z0,z1,z2,z3,z4,z851]),(0,[z0,z12,z40,z1,z2,z3]),(0,[z0,z190,z2,z22,z4,z6]),(0,[z0,z323,z1,z2,z3,z34]),(0,[z0,z112,z2,z3,z262,z90]),(0,[z0,z12,z1,z115,z3,z143])],[(0,[z0,z277,z2,z3,z290,z6]),(0,[z0,z1,z2,z3,z852,z6]),(0,[z0,z1,z2,z853,z4,z6]),(0,[z0,z112,z398,z2,z3,z4]),(0,[z0,z524,z1,z2,z34,z4])],[(0,[z0,z1,z374,z3,z4,z6]),(0,[z0,z1,z2,z3,z854,z6]),(0,[z0,z1,z3,z4,z728,z6]),(0,[z0,z1,z125,z3,z231,z6])]],
   [[(0,[z0,z40,z1,z2,z3,z34]),(0,[z0,z1,z2,z3,z34,z134]),(0,[z0,z1,z2,z855,z4,z6]),(0,[z0,z119,z12,z1,z148,z4])],[(0,[z0,z1,z856,z3,z4,z6]),(0,[z0,z857,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z858,z6]),(0,[z0,z859,z2,z3,z4,z6]),(0,[z0,z1,z3,z860,z4,z6]),(0,[z0,z1,z10,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z861]),(0,[z0,z1,z2,z657,z3,z34])],[(0,[z0,z251,z2,z22,z4,z6]),(0,[z0,z1,z2,z862,z4,z6]),(1,[z0,z2,z771,z4,z6])],[(0,[z0,z98,z451,z1,z2,z6]),(0,[z0,z1,z2,z4,z863,z6]),(0,[z0,z388,z1,z2,z3,z6]),(0,[z0,z1,z3,z140,z298,z6]),(1,[z0,z1,z2,z3,z803])],[(0,[z0,z864,z1,z3,z4,z6]),(0,[z0,z865,z1,z3,z4,z6]),(1,[z0,z149,z1,z2,z34]),(0,[z66,z1,z2,z3,z134,z67]),(0,[z0,z639,z1,z2,z3,z34]),(1,[z0,z1,z2,z29,z34]),(0,[z0,z1,z125,z169,z4,z6])],[(0,[z0,z866,z1,z2,z3,z6]),(0,[z42,z0,z121,z2,z3,z34]),(0,[z0,z1,z2,z3,z4,z867]),(0,[z868,z0,z1,z3,z4,z6]),(0,[z0,z1,z115,z3,z143,z6]),(0,[z0,z1,z2,z4,z763,z6])],[(0,[z0,z1,z869,z3,z4,z6]),(0,[z1,z724,z81,z3,z4,z6]),(0,[z0,z2,z3,z4,z870,z6]),(0,[z91,z1,z2,z3,z4,z766]),(0,[z0,z1,z11,z3,z4,z503]),(0,[z0,z1,z2,z3,z124,z34]),(0,[z0,z1,z2,z747,z70,z6])],[(0,[z0,z1,z2,z3,z4,z871]),(0,[z0,z1,z2,z3,z872,z6]),(0,[z0,z1,z2,z3,z873,z6]),(0,[z0,z1,z2,z3,z4,z874]),(0,[z0,z75,z1,z2,z56,z34]),(0,[z0,z1,z344,z2,z3,z34]),(0,[z0,z1,z2,z169,z4,z14])]],
   [[(0,[z0,z1,z386,z3,z34,z4]),(0,[z0,z1,z3,z4,z875,z6]),(0,[z0,z1,z2,z3,z34,z498]),(0,[z0,z38,z1,z46,z3,z34]),(0,[z0,z105,z2,z3,z8,z6]),(0,[z0,z2,z3,z4,z761,z6]),(0,[z0,z48,z1,z2,z3,z34]),(0,[z210,z0,z1,z2,z3,z34]),(0,[z0,z274,z12,z1,z3,z4]),(0,[z0,z427,z1,z2,z3,z34])],[(0,[z0,z1,z202,z3,z4,z17]),(0,[z0,z1,z2,z4,z6,z876]),(0,[z373,z1,z2,z213,z4,z6]),(0,[z0,z1,z2,z3,z877,z6]),(0,[z0,z181,z1,z2,z3,z34]),(0,[z109,z593,z1,z2,z3,z6]),(0,[z0,z2,z3,z4,z6,z878]),(0,[z0,z75,z1,z2,z70,z6])],[(0,[z557,z1,z2,z3,z34,z134]),(0,[z0,z1,z2,z29,z4,z503]),(0,[z0,z31,z1,z3,z4,z728]),(0,[z0,z197,z1,z2,z4,z130]),(0,[z0,z1,z2,z169,z3,z140])],[(0,[z879,z41,z2,z3,z4,z6]),(0,[z0,z1,z689,z2,z3,z34]),(0,[z0,z1,z374,z3,z88,z6]),(0,[z0,z38,z1,z2,z3,z34]),(0,[z0,z1,z2,z3,z4,z229]),(0,[z0,z1,z125,z4,z130,z6])],[(0,[z0,z1,z2,z880,z4,z6]),(0,[z0,z218,z2,z3,z4,z90]),(0,[z0,z422,z1,z2,z3,z34]),(0,[z0,z1,z2,z169,z4,z13])],[(0,[z0,z881,z1,z2,z4,z6]),(0,[z0,z1,z2,z76,z371,z6])],[(0,[z16,z41,z2,z3,z290,z6]),(0,[z0,z1,z882,z3,z4,z6]),(0,[z0,z330,z1,z2,z4,z6]),(0,[z1,z2,z3,z4,z6,z883]),(0,[z0,z105,z2,z3,z34,z8])],[(0,[z0,z1,z2,z3,z30,z130]),(0,[z481,z0,z1,z2,z3,z34])]],
   [[(0,[z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z884,z6]),(0,[z0,z885,z451,z1,z2,z3]),(0,[z886,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z4,z887,z6]),(0,[z0,z1,z2,z3,z4,z122]),(0,[z0,z1,z2,z888,z4,z6]),(0,[z0,z38,z1,z2,z3,z656])],[(0,[z0,z1,z2,z3,z34,z504]),(0,[z43,z0,z38,z1,z3,z34]),(0,[z0,z1,z2,z711,z4,z6]),(0,[z0,z1,z2,z3,z4,z889]),(0,[z0,z1,z374,z3,z4,z272]),(0,[z0,z1,z408,z2,z3,z147])],[(0,[z0,z1,z2,z3,z4,z890]),(0,[z43,z12,z1,z132,z3,z4]),(0,[z0,z2,z3,z34,z145,z36]),(0,[z0,z274,z1,z3,z34,z4])],[(0,[z0,z12,z1,z2,z3,z290]),(0,[z0,z1,z2,z891,z4,z6]),(0,[z109,z1,z3,z405,z36,z6]),(0,[z0,z892,z1,z2,z3,z6]),(0,[z91,z1,z2,z3,z498,z92]),(0,[z0,z1,z2,z3,z4,z893]),(0,[z0,z1,z2,z3,z4,z894]),(0,[z0,z119,z388,z1,z148,z6]),(0,[z0,z1,z2,z3,z4,z895])],[(0,[z0,z1,z2,z896,z4,z6]),(0,[z0,z12,z1,z2,z3,z262]),(0,[z0,z1,z52,z3,z214,z4])],[(0,[z0,z1,z2,z3,z897,z6]),(0,[z0,z149,z1,z2,z34,z6]),(0,[z0,z331,z128,z3,z4,z6]),(0,[z0,z1,z3,z4,z898,z6]),(0,[z0,z12,z1,z899,z3,z4])],[(0,[z0,z1,z900,z3,z4,z6]),(0,[z0,z1,z901,z3,z4,z6]),(0,[z0,z1,z2,z3,z902,z6]),(0,[z0,z903,z2,z3,z4,z6]),(0,[z0,z64,z2,z56,z4,z6]),(0,[z0,z1,z2,z29,z34,z4]),(0,[z0,z1,z2,z3,z34,z140])],[(0,[z0,z904,z1,z2,z3,z4]),(0,[z0,z259,z467,z1,z3,z4]),(0,[z905,z0,z1,z2,z4,z6]),(0,[z0,z119,z1,z147,z148,z6]),(0,[z0,z1,z2,z3,z906,z6]),(0,[z0,z1,z2,z3,z4,z248]),(0,[z0,z1,z169,z4,z298,z13])]],
   [[(0,[z16,z41,z2,z3,z116,z6]),(0,[z0,z1,z2,z247,z4,z272])],[(0,[z1,z2,z3,z711,z4,z6]),(0,[z240,z1,z2,z711,z4,z6]),(0,[z285,z1,z2,z57,z4,z6]),(0,[z0,z149,z2,z145,z4,z6]),(0,[z0,z1,z907,z3,z4,z6]),(0,[z0,z27,z2,z3,z4,z729]),(0,[z0,z12,z1,z125,z3,z4])],[(0,[z0,z1,z2,z3,z908,z6]),(0,[z0,z1,z2,z3,z909,z6]),(0,[z0,z105,z2,z3,z8,z272]),(0,[z0,z478,z1,z2,z3,z34]),(0,[z0,z910,z1,z2,z3,z4]),(0,[z0,z31,z1,z3,z4,z32]),(0,[z0,z31,z1,z436,z3,z4]),(0,[z0,z1,z2,z4,z130,z763])],[(0,[z0,z311,z2,z56,z4,z6]),(0,[z0,z1,z2,z463,z3,z34])],[(0,[z0,z1,z2,z3,z34,z434]),(0,[z0,z467,z1,z2,z302,z4]),(0,[z0,z1,z2,z3,z911,z4]),(0,[z0,z1,z115,z3,z746,z6])],[(0,[z0,z1,z2,z3,z912,z6]),(0,[z0,z913,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z262,z6]),(0,[z0,z1,z53,z730,z4,z6])],[(0,[z0,z75,z1,z698,z2,z6]),(0,[z0,z1,z2,z3,z34,z445]),(0,[z557,z1,z2,z3,z395,z4])],[(0,[z0,z98,z12,z1,z2,z4]),(0,[z62,z1,z81,z3,z34,z4]),(0,[z0,z105,z1,z11,z3,z34]),(0,[z0,z1,z2,z3,z4,z914]),(0,[z0,z197,z1,z2,z3,z140])]],
   [[(0,[z0,z1,z2,z3,z915,z116]),(0,[z62,z701,z1,z3,z4,z6]),(0,[z0,z1,z916,z2,z3,z4]),(0,[z0,z75,z1,z2,z396,z6]),(0,[z0,z12,z1,z2,z3,z124]),(0,[z0,z1,z917,z2,z3,z4]),(0,[z0,z12,z1,z2,z76,z60])],[(0,[z0,z1,z2,z287,z290,z6]),(0,[z0,z2,z918,z3,z4,z6]),(0,[z0,z1,z2,z3,z477,z134]),(0,[z919,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z270,z4]),(0,[z0,z12,z1,z2,z3,z34])],[(0,[z0,z1,z2,z3,z920,z4]),(0,[z0,z921,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z272]),(1,[z0,z1,z2,z747,z6])],[(0,[z0,z277,z2,z3,z4,z6]),(0,[z0,z98,z1,z2,z34,z4]),(0,[z0,z1,z2,z3,z4,z922]),(0,[z0,z923,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z106,z92]),(0,[z0,z1,z2,z4,z763,z13])],[(0,[z0,z924,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z925])],[(0,[z0,z2,z3,z4,z926,z6]),(0,[z0,z1,z2,z927,z4,z6]),(0,[z0,z1,z2,z3,z4,z928]),(0,[z0,z1,z2,z3,z4,z929]),(0,[z0,z1,z2,z3,z34,z662]),(0,[z0,z1,z2,z3,z930,z4])],[(0,[z0,z149,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z34,z663]),(0,[z0,z635,z1,z2,z3,z34]),(0,[z0,z1,z2,z3,z4,z931]),(0,[z0,z1,z2,z3,z34,z503]),(0,[z0,z119,z1,z4,z130,z32]),(0,[z0,z12,z1,z2,z3,z231])],[(0,[z0,z1,z2,z3,z932,z6]),(0,[z0,z933,z1,z3,z4,z6]),(0,[z0,z467,z1,z2,z3,z4]),(0,[z0,z258,z2,z3,z4,z90]),(0,[z0,z1,z3,z231,z298,z6]),(0,[z0,z1,z588,z2,z3,z34])]],
   [[(0,[z0,z879,z2,z3,z4,z6]),(0,[z934,z1,z2,z3,z4,z6]),(0,[z0,z388,z1,z369,z2,z6]),(0,[z0,z1,z2,z4,z130,z412]),(0,[z0,z1,z2,z237,z3,z34]),(0,[z0,z197,z1,z2,z4,z763])],[(0,[z16,z879,z2,z3,z4,z6]),(0,[z0,z1,z2,z302,z4,z6]),(0,[z0,z2,z3,z935,z4,z6]),(0,[z0,z12,z2,z3,z145,z4]),(0,[z66,z1,z2,z3,z744,z6]),(0,[z0,z12,z1,z11,z3,z4])],[(0,[z0,z1,z2,z3,z4,z936]),(0,[z0,z937,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z938]),(0,[z939,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z287,z116,z6]),(0,[z0,z12,z353,z1,z3,z4]),(0,[z0,z1,z2,z3,z940,z6]),(0,[z0,z1,z3,z4,z941,z6]),(0,[z0,z581,z1,z52,z3,z4]),(0,[z0,z524,z1,z115,z2,z6]),(0,[z0,z12,z1,z2,z942,z4])],[(0,[z0,z1,z2,z3,z4,z943]),(0,[z0,z12,z1,z2,z3,z292])],[(0,[z0,z301,z1,z2,z3,z34]),(0,[z0,z1,z2,z3,z4,z944]),(0,[z0,z1,z2,z945,z4,z6]),(0,[z1,z132,z724,z3,z4,z6]),(0,[z586,z1,z2,z3,z134,z6]),(0,[z0,z1,z946,z2,z3,z4]),(0,[z0,z38,z1,z53,z3,z34]),(0,[z0,z1,z2,z3,z803,z6]),(0,[z0,z141,z1,z15,z3,z4])],[(0,[z0,z433,z1,z2,z3,z4]),(0,[z0,z40,z1,z2,z3,z947]),(0,[z66,z1,z2,z3,z134,z278]),(0,[z0,z1,z2,z3,z948,z4]),(0,[z0,z1,z2,z514,z3,z34]),(0,[z0,z1,z52,z152,z4,z6]),(0,[z0,z75,z1,z2,z229,z70])],[(0,[z0,z1,z2,z3,z4,z949]),(0,[z0,z1,z2,z76,z60,z656])]],
   [[(0,[z0,z483,z330,z1,z2,z4]),(0,[z0,z451,z12,z1,z2,z3]),(0,[z0,z190,z2,z22,z34,z4]),(0,[z0,z950,z1,z2,z4,z6])],[(0,[z535,z0,z121,z2,z3,z6]),(0,[z0,z1,z2,z3,z490,z92]),(0,[z0,z1,z951,z2,z3,z4]),(0,[z0,z952,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z34,z79]),(0,[z0,z1,z2,z3,z34,z400]),(0,[z0,z1,z2,z76,z60,z264])],[(0,[z0,z1,z2,z3,z34,z116]),(0,[z16,z12,z41,z2,z3,z4]),(0,[z43,z68,z1,z3,z4,z6]),(0,[z0,z953,z2,z3,z4,z6]),(0,[z0,z149,z1,z2,z88,z6]),(0,[z0,z1,z374,z3,z34,z4]),(0,[z0,z1,z2,z3,z709,z122]),(0,[z0,z1,z2,z3,z709,z6]),(0,[z0,z954,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z34,z525]),(0,[z0,z1,z52,z3,z4,z87])],[(0,[z16,z41,z2,z3,z4,z6]),(0,[z136,z1,z81,z3,z4,z6]),(0,[z1,z2,z3,z4,z744,z6]),(0,[z0,z112,z2,z3,z4,z90])],[(0,[z0,z353,z330,z1,z4,z6]),(0,[z0,z1,z2,z3,z34,z133]),(0,[z0,z1,z955,z3,z4,z6]),(0,[z0,z1,z2,z77,z3,z34])],[(0,[z0,z451,z1,z2,z3,z34]),(0,[z0,z956,z1,z2,z4,z6]),(0,[z0,z2,z3,z35,z145,z4]),(0,[z0,z1,z2,z3,z498,z6]),(0,[z1,z2,z3,z4,z6,z957]),(0,[z608,z0,z1,z2,z3,z34]),(0,[z0,z1,z2,z3,z147,z6]),(0,[z0,z1,z2,z942,z4,z6]),(0,[z0,z509,z1,z2,z3,z34]),(0,[z0,z1,z899,z3,z4,z6])],[(0,[z0,z12,z1,z2,z319,z4]),(0,[z0,z98,z40,z1,z2,z6]),(0,[z0,z958,z1,z2,z3,z6]),(0,[z0,z1,z2,z959,z4,z6]),(0,[z0,z1,z2,z3,z4,z960]),(0,[z0,z75,z1,z2,z22,z34]),(0,[z0,z1,z2,z3,z4,z961])],[(0,[z0,z1,z2,z3,z962,z4]),(0,[z0,z1,z963,z2,z3,z4]),(0,[z0,z277,z1,z2,z3,z34]),(0,[z0,z259,z277,z3,z4,z6]),(0,[z0,z1,z3,z4,z964,z6]),(0,[z0,z2,z3,z4,z37,z729]),(0,[z0,z38,z1,z621,z3,z6])]],
   [[(0,[z1,z879,z2,z3,z4,z6]),(0,[z0,z1,z2,z965,z4,z6]),(0,[z0,z1,z2,z3,z966,z6]),(0,[z0,z1,z2,z3,z34,z697]),(0,[z0,z1,z2,z3,z4,z967]),(0,[z0,z1,z374,z247,z4,z6]),(0,[z0,z1,z2,z3,z968,z4]),(0,[z0,z1,z2,z4,z130,z122]),(0,[z0,z1,z115,z3,z143,z525])],[(0,[z0,z98,z433,z1,z2,z4])],[(0,[z0,z1,z2,z319,z290,z6]),(0,[z0,z1,z969,z2,z3,z4]),(0,[z0,z1,z3,z4,z970,z6]),(0,[z0,z522,z1,z2,z3,z34]),(0,[z0,z971,z1,z2,z3,z4]),(0,[z0,z1,z2,z152,z124,z6])],[(0,[z0,z1,z2,z3,z4,z972]),(0,[z0,z1,z2,z973,z4,z6]),(0,[z45,z509,z1,z2,z4,z6]),(0,[z0,z277,z12,z2,z3,z4]),(0,[z0,z259,z1,z3,z34,z6]),(0,[z0,z1,z2,z3,z974,z6]),(0,[z0,z121,z2,z3,z9,z6]),(1,[z0,z1,z374,z3,z34]),(0,[z0,z524,z1,z93,z2,z4]),(0,[z0,z274,z75,z1,z70,z6])],[(0,[z16,z0,z121,z2,z3,z34]),(0,[z0,z483,z451,z1,z2,z3]),(0,[z0,z1,z2,z4,z975,z6]),(0,[z0,z2,z3,z4,z976,z6]),(0,[z0,z1,z475,z2,z3,z34]),(0,[z0,z1,z2,z3,z977,z6]),(0,[z0,z277,z2,z302,z4,z6]),(0,[z0,z1,z2,z34,z302,z36]),(0,[z0,z1,z2,z4,z334,z6]),(0,[z0,z1,z369,z4,z166,z6]),(0,[z0,z1,z2,z3,z34,z217]),(0,[z0,z1,z3,z34,z4,z978])],[(0,[z0,z1,z979,z3,z4,z6])],[(0,[z0,z1,z2,z3,z980,z4]),(0,[z0,z1,z2,z3,z981,z6]),(0,[z0,z1,z2,z340,z3,z34]),(0,[z0,z1,z739,z3,z4,z6]),(0,[z0,z105,z1,z2,z3,z755]),(0,[z0,z1,z2,z3,z4,z282]),(0,[z0,z1,z3,z4,z32,z122]),(0,[z0,z1,z2,z3,z982,z6]),(0,[z0,z12,z1,z369,z53,z4])],[(0,[z16,z41,z2,z319,z4,z6]),(0,[z0,z1,z2,z3,z983,z6]),(0,[z109,z12,z1,z2,z3,z36]),(0,[z0,z1,z984,z3,z4,z6]),(0,[z0,z105,z1,z2,z29,z34])]],
   [[(0,[z0,z1,z2,z3,z4,z985]),(0,[z0,z12,z1,z2,z287,z4]),(0,[z62,z584,z1,z3,z4,z6]),(0,[z0,z1,z2,z986,z4,z6]),(0,[z1,z2,z3,z34,z134,z36]),(0,[z0,z987,z1,z2,z3,z4]),(0,[z0,z151,z1,z2,z3,z34]),(0,[z0,z38,z1,z115,z3,z34])],[(0,[z0,z330,z1,z2,z34,z4]),(0,[z0,z12,z1,z3,z405,z4]),(0,[z0,z105,z2,z247,z8,z6])],[(0,[z0,z1,z2,z4,z988,z6]),(0,[z0,z1,z52,z3,z4,z122]),(0,[z0,z1,z989,z3,z4,z6])],[(0,[z0,z1,z2,z3,z34,z4]),(0,[z0,z1,z2,z3,z88,z503]),(0,[z0,z971,z388,z1,z2,z3]),(0,[z0,z1,z115,z3,z34,z143]),(0,[z0,z1,z990,z2,z3,z4]),(0,[z0,z1,z385,z3,z4,z32])],[(0,[z0,z1,z2,z319,z116,z6]),(0,[z0,z1,z2,z3,z991,z6]),(0,[z0,z1,z2,z3,z992,z4]),(0,[z0,z119,z1,z2,z3,z709]),(0,[z0,z1,z2,z3,z747,z6]),(0,[z0,z274,z1,z76,z3,z6])],[(0,[z0,z1,z993,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z994]),(0,[z0,z995,z1,z3,z4,z6]),(0,[z0,z38,z1,z3,z434,z6]),(0,[z0,z277,z2,z3,z9,z6]),(0,[z0,z1,z2,z4,z996,z6]),(0,[z0,z997,z1,z3,z4,z6]),(0,[z0,z1,z2,z34,z4,z334])],[(0,[z0,z1,z2,z287,z4,z6]),(0,[z0,z12,z1,z386,z3,z4]),(0,[z0,z1,z2,z3,z998,z6]),(0,[z16,z593,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z999,z4]),(0,[z0,z121,z12,z2,z3,z9]),(0,[z0,z318,z1,z3,z4,z317]),(0,[z250,z144,z1,z2,z3,z4])],[(0,[z0,z1,z1000,z2,z3,z4]),(0,[z0,z1,z2,z60,z133,z6]),(0,[z0,z12,z1,z2,z3,z490])]],
   [[(0,[z0,z1,z2,z3,z1001,z6]),(0,[z0,z1,z2,z3,z34,z244])],[(0,[z0,z1,z2,z1002,z4,z6]),(0,[z0,z1,z2,z247,z4,z6]),(0,[z0,z64,z2,z56,z34,z4]),(0,[z0,z12,z1,z2,z29,z4])],[(0,[z0,z1,z2,z3,z4,z1003]),(0,[z0,z1,z2,z3,z34,z300]),(0,[z45,z1,z2,z213,z4,z6]),(0,[z0,z1,z1004,z2,z3,z4]),(0,[z0,z1,z2,z3,z1005,z6])],[(0,[z0,z1,z2,z3,z290,z482]),(0,[z0,z1,z1006,z3,z4,z6]),(0,[z0,z451,z330,z1,z2,z6]),(0,[z0,z1,z2,z3,z30,z6]),(0,[z0,z1,z2,z76,z34,z60])],[(0,[z0,z259,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1007]),(0,[z0,z1,z2,z1008,z4,z6]),(0,[z0,z1,z2,z3,z1009,z6]),(0,[z0,z365,z1,z2,z77,z4])],[(0,[z0,z1,z2,z1010,z4,z6]),(0,[z0,z1,z2,z3,z1011,z4]),(0,[z0,z1,z125,z169,z3,z4])],[(0,[z0,z1012,z1,z2,z4,z6]),(0,[z0,z38,z1,z3,z248,z96]),(0,[z0,z1,z2,z3,z124,z6]),(0,[z0,z12,z1,z2,z3,z94])],[(0,[z0,z1,z1013,z3,z4,z6]),(0,[z0,z119,z1,z3,z270,z4]),(0,[z0,z1,z2,z3,z88,z525])]],
   [[(0,[z0,z1,z202,z3,z290,z6]),(0,[z16,z330,z41,z2,z4,z6]),(0,[z0,z1,z1014,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z104]),(0,[z0,z39,z1,z2,z3,z34])],[(0,[z16,z186,z41,z3,z4,z6]),(0,[z1,z724,z2,z3,z4,z6]),(0,[z62,z0,z38,z1,z3,z34]),(0,[z45,z0,z75,z1,z2,z34])],[(0,[z0,z186,z1,z3,z4,z6]),(0,[z0,z1015,z1,z2,z3,z4]),(0,[z0,z1,z2,z1016,z4,z6])],[(0,[z557,z1,z2,z3,z134,z6]),(0,[z0,z1,z2,z730,z4,z6])],[(0,[z0,z1,z2,z3,z1017,z6]),(0,[z0,z1,z1018,z3,z4,z6]),(1,[z0,z1,z730,z4,z6]),(0,[z0,z151,z72,z2,z3,z4])],[(0,[z0,z1,z2,z3,z116,z482]),(0,[z0,z1,z3,z1019,z4,z6]),(0,[z0,z38,z1,z3,z746,z6])],[(0,[z0,z1020,z2,z3,z4,z6]),(1,[z1,z2,z3,z744,z6]),(0,[z0,z277,z2,z3,z34,z4]),(0,[z0,z1,z3,z35,z405,z4]),(0,[z91,z1,z2,z3,z106,z92])],[(0,[z0,z1021,z1,z2,z3,z4]),(0,[z0,z1022,z1,z2,z3,z4]),(0,[z0,z38,z1,z3,z34,z575])]],
   [[(0,[z0,z40,z433,z1,z2,z3]),(0,[z0,z259,z1,z3,z88,z6]),(0,[z0,z467,z1,z2,z3,z34]),(0,[z0,z63,z128,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z729]),(0,[z0,z1,z2,z3,z147,z930])],[(0,[z0,z1,z1023,z2,z3,z6]),(0,[z0,z40,z330,z1,z2,z6]),(0,[z0,z277,z2,z3,z8,z6]),(0,[z0,z593,z1,z2,z3,z34]),(0,[z0,z1,z125,z3,z34,z4])],[(0,[z0,z1,z2,z1024,z4,z6]),(0,[z0,z1,z202,z3,z116,z6]),(0,[z0,z1,z2,z3,z1025,z4]),(0,[z0,z12,z1,z2,z3,z106]),(0,[z0,z1,z2,z3,z34,z678]),(0,[z0,z12,z1,z2,z3,z532]),(0,[z0,z12,z1,z2,z3,z147])],[(0,[z0,z1,z2,z3,z4,z1026]),(0,[z0,z44,z485,z3,z4,z6]),(0,[z1,z2,z3,z34,z612,z134]),(0,[z0,z1,z1027,z3,z4,z6]),(0,[z0,z12,z1,z2,z4,z334]),(0,[z0,z1,z3,z34,z4,z317])],[(0,[z0,z1,z2,z3,z4,z1028]),(0,[z0,z1,z1029,z3,z4,z6]),(0,[z0,z51,z2,z3,z4,z37]),(0,[z0,z1030,z1,z2,z3,z4]),(0,[z0,z1,z3,z4,z32,z508])],[(0,[z0,z1,z1031,z3,z4,z6]),(0,[z0,z1,z2,z29,z3,z34]),(0,[z0,z75,z1,z2,z3,z229])],[(0,[z0,z1,z187,z2,z3,z34]),(0,[z0,z1,z2,z3,z4,z1032]),(0,[z0,z1,z369,z53,z4,z6]),(0,[z0,z1,z52,z4,z334,z87]),(0,[z0,z1,z2,z3,z34,z168])],[(0,[z0,z1,z2,z319,z4,z6]),(0,[z0,z12,z1,z202,z3,z4]),(0,[z240,z1,z2,z57,z4,z6]),(0,[z0,z2,z3,z4,z6,z1033]),(0,[z0,z1,z2,z35,z302,z4]),(0,[z0,z75,z1,z2,z76,z34]),(0,[z0,z75,z1,z2,z380,z34]),(0,[z0,z1,z15,z2,z3,z34])]],
   [[(0,[z0,z64,z494,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z1034]),(0,[z0,z1,z2,z3,z1035,z6]),(0,[z0,z1,z574,z2,z3,z34]),(0,[z0,z318,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1036,z4,z6]),(0,[z0,z144,z1,z2,z3,z34]),(0,[z0,z121,z2,z3,z34,z9]),(0,[z0,z1,z2,z76,z747,z6])],[(0,[z0,z483,z1,z2,z3,z4]),(0,[z0,z75,z1,z2,z542,z6]),(0,[z0,z121,z10,z2,z3,z9]),(1,[z0,z119,z388,z1,z6]),(0,[z0,z1,z2,z3,z4,z1037])],[(0,[z0,z1,z2,z1038,z4,z6]),(0,[z66,z1,z2,z3,z34,z134]),(1,[z1,z2,z3,z4,z766]),(0,[z0,z44,z12,z46,z3,z4]),(0,[z0,z1,z2,z3,z1039,z122]),(0,[z0,z1,z2,z3,z1039,z6]),(0,[z0,z388,z1,z2,z3,z270])],[(0,[z0,z1040,z1,z2,z3,z4]),(0,[z0,z119,z1,z396,z4,z6]),(0,[z0,z1,z115,z2,z3,z248]),(0,[z0,z1,z781,z3,z4,z6])],[(0,[z0,z1,z1041,z2,z3,z4]),(0,[z0,z277,z149,z2,z4,z6]),(0,[z0,z259,z1,z302,z4,z6]),(0,[z0,z75,z1,z2,z34,z14]),(0,[z0,z1,z2,z3,z231,z264]),(0,[z0,z12,z1,z3,z4,z298])],[(0,[z16,z41,z2,z3,z34,z4]),(0,[z1042,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z357]),(0,[z0,z151,z1,z2,z3,z490]),(0,[z0,z12,z1,z2,z3,z153]),(0,[z0,z12,z1,z2,z769,z4])],[(0,[z0,z1043,z1,z3,z4,z6]),(0,[z0,z3,z145,z405,z4,z6]),(0,[z0,z1,z2,z3,z1044,z6]),(0,[z0,z31,z1,z595,z3,z4])]],
   [[(0,[z0,z75,z1,z2,z555,z6]),(0,[z0,z1,z2,z3,z4,z67]),(0,[z0,z1,z614,z2,z3,z34]),(1,[z0,z2,z3,z4,z729]),(0,[z0,z274,z318,z1,z3,z4])],[(0,[z0,z1,z386,z3,z4,z17]),(0,[z16,z41,z2,z287,z4,z6]),(0,[z0,z1,z2,z3,z4,z1045]),(0,[z0,z1,z374,z3,z4,z503]),(0,[z0,z1,z2,z3,z30,z13])],[(0,[z0,z1,z2,z3,z1046,z4]),(0,[z26,z1,z2,z3,z612,z4]),(0,[z0,z306,z1,z2,z3,z34]),(0,[z0,z1,z753,z3,z4,z6])],[(0,[z768,z0,z451,z1,z2,z3]),(0,[z0,z38,z1,z3,z357,z6]),(0,[z0,z1047,z1,z2,z3,z6]),(0,[z0,z38,z1,z341,z96,z6]),(0,[z0,z254,z1,z3,z4,z575])],[(1,[z1,z724,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z566])],[(0,[z0,z1,z386,z3,z290,z6]),(0,[z0,z1,z2,z3,z1048,z6]),(0,[z0,z1,z1049,z3,z4,z6]),(0,[z0,z1,z2,z3,z1050,z6]),(0,[z0,z105,z2,z3,z761,z6]),(1,[z0,z119,z1,z270,z4]),(0,[z0,z119,z38,z1,z3,z34]),(0,[z0,z1,z2,z60,z449,z6]),(0,[z0,z1,z52,z3,z30,z87])],[(0,[z0,z119,z1,z214,z4,z6]),(0,[z0,z1,z2,z3,z4,z1051]),(0,[z0,z1,z2,z4,z248,z341]),(0,[z0,z31,z1,z2,z3,z30])],[(0,[z0,z1,z1052,z3,z4,z6]),(0,[z0,z483,z40,z1,z2,z3]),(0,[z0,z1,z2,z1053,z4,z6]),(0,[z0,z121,z328,z2,z3,z6]),(0,[z0,z1054,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1055]),(0,[z0,z1,z11,z29,z4,z6]),(0,[z0,z119,z1,z2,z270,z4])]],
   [[(0,[z0,z1,z2,z3,z4,z482]),(0,[z16,z433,z41,z2,z3,z4]),(0,[z0,z1,z2,z3,z1056,z6]),(0,[z0,z1,z2,z247,z4,z503]),(0,[z0,z27,z72,z2,z3,z4]),(0,[z0,z1,z2,z76,z3,z229])],[(0,[z0,z1,z2,z1057,z4,z6]),(0,[z0,z1,z2,z3,z1058,z6]),(0,[z321,z0,z1,z2,z3,z34]),(0,[z0,z121,z2,z3,z761,z6]),(0,[z0,z1,z2,z3,z803,z4])],[(0,[z0,z1,z2,z3,z4,z1059]),(0,[z0,z149,z1,z405,z4,z6]),(0,[z0,z12,z1,z2,z3,z498]),(0,[z0,z1,z2,z3,z1060,z6]),(0,[z0,z1,z2,z3,z1061,z6]),(0,[z0,z105,z2,z3,z8,z503]),(0,[z0,z1,z2,z3,z34,z526])],[(0,[z109,z0,z277,z2,z3,z6]),(0,[z0,z2,z3,z771,z4,z6]),(0,[z0,z1,z1062,z3,z4,z6]),(0,[z0,z1,z115,z3,z143,z164]),(0,[z0,z39,z1,z2,z442,z4])],[(0,[z0,z1,z2,z3,z915,z4]),(0,[z0,z1,z2,z3,z4,z1063]),(0,[z0,z112,z2,z3,z4,z729]),(0,[z0,z332,z1,z2,z4,z130])],[(0,[z0,z1,z202,z3,z4,z6]),(0,[z45,z12,z1,z2,z213,z4]),(0,[z0,z259,z12,z1,z3,z4]),(0,[z0,z105,z378,z2,z3,z6]),(0,[z0,z1064,z1,z2,z3,z6]),(0,[z0,z119,z388,z1,z4,z6]),(0,[z0,z197,z1,z125,z3,z4]),(0,[z0,z1,z989,z3,z34,z4])],[(0,[z0,z1,z2,z1065,z4,z6]),(0,[z240,z12,z1,z2,z57,z4]),(0,[z109,z467,z1,z2,z3,z36]),(0,[z0,z1066,z1,z2,z3,z4]),(0,[z0,z1067,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z129]),(0,[z0,z12,z1,z2,z3,z184]),(0,[z0,z1,z2,z3,z34,z807]),(0,[z0,z1068,z1,z3,z4,z6])],[(0,[z0,z1,z386,z3,z116,z6]),(0,[z476,z1,z132,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1069]),(0,[z0,z121,z108,z2,z3,z34]),(0,[z0,z23,z1,z2,z169,z4]),(0,[z0,z1,z2,z4,z1070,z6]),(0,[z0,z1,z52,z152,z3,z4])]],
   [[(0,[z0,z467,z1,z3,z405,z4]),(0,[z0,z1,z2,z3,z34,z172]),(0,[z0,z1,z1071,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1072]),(0,[z0,z1,z2,z287,z34,z4]),(0,[z0,z885,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1073]),(0,[z0,z1,z2,z3,z34,z257]),(0,[z0,z12,z1,z2,z3,z803])],[(0,[z0,z190,z161,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z503]),(0,[z0,z119,z388,z1,z3,z6]),(0,[z0,z1,z2,z1074,z3,z4])],[(0,[z0,z186,z12,z1,z3,z4]),(0,[z1,z2,z57,z711,z4,z6]),(0,[z0,z1,z1075,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1076]),(0,[z0,z1,z2,z771,z4,z6]),(0,[z0,z1,z2,z3,z4,z1077]),(0,[z0,z1,z2,z3,z34,z264]),(0,[z210,z0,z1,z595,z3,z4])],[(0,[z0,z1,z2,z319,z4,z482]),(0,[z0,z44,z739,z3,z4,z6]),(0,[z0,z1,z2,z3,z1078,z6]),(0,[z0,z1,z2,z247,z34,z4]),(0,[z0,z1,z2,z3,z4,z1079]),(0,[z0,z1,z2,z3,z34,z449]),(0,[z0,z1,z2,z3,z34,z779]),(0,[z0,z1,z52,z3,z4,z575]),(0,[z0,z1,z2,z3,z140,z32])],[(0,[z0,z1,z2,z3,z1025,z290]),(0,[z0,z451,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z1080,z6]),(0,[z45,z1,z2,z213,z34,z4]),(0,[z26,z1,z2,z3,z4,z89]),(0,[z0,z1081,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1082,z6])],[(0,[z0,z1,z2,z3,z1083,z6]),(0,[z0,z1,z2,z1084,z4,z6]),(0,[z0,z44,z46,z3,z4,z6]),(0,[z0,z1,z2,z3,z1085,z4]),(0,[z0,z1,z2,z3,z4,z164]),(1,[z0,z1,z3,z4,z728])],[(0,[z0,z1,z2,z3,z290,z17]),(0,[z0,z1,z1086,z3,z4,z6]),(0,[z0,z1,z2,z3,z1087,z6]),(0,[z0,z259,z1,z3,z34,z4]),(0,[z0,z1088,z1,z3,z4,z6]),(0,[z0,z739,z128,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1089]),(0,[z0,z1,z125,z2,z169,z4])]],
   [[(0,[z0,z1,z2,z4,z1090,z6]),(0,[z43,z1,z724,z3,z4,z6]),(0,[z0,z277,z2,z3,z34,z36]),(0,[z0,z1,z1091,z3,z4,z6])],[(0,[z0,z1,z202,z319,z4,z6]),(0,[z0,z1,z2,z4,z1092,z6]),(0,[z0,z1022,z1,z2,z3,z36]),(0,[z250,z1,z2,z3,z4,z89]),(0,[z0,z119,z1,z730,z4,z6]),(0,[z0,z1,z2,z1093,z4,z6]),(0,[z0,z1,z2,z380,z429,z4])],[(0,[z0,z1,z1094,z2,z3,z4]),(0,[z0,z63,z654,z3,z4,z6]),(0,[z0,z1095,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z1096,z6]),(0,[z109,z277,z2,z3,z36,z6]),(0,[z557,z1,z2,z3,z4,z92]),(1,[z0,z739,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1097]),(0,[z0,z27,z1,z2,z3,z490]),(0,[z0,z119,z1,z148,z4,z6]),(0,[z0,z119,z1,z148,z4,z122])],[(0,[z0,z1,z2,z1098,z4,z6]),(0,[z0,z342,z1,z2,z3,z34])],[(0,[z0,z1,z2,z3,z1099,z4]),(0,[z0,z1,z2,z3,z4,z1100]),(0,[z0,z277,z3,z405,z4,z6])],[(0,[z0,z186,z1,z3,z34,z4]),(0,[z0,z1,z2,z1101,z4,z6]),(0,[z0,z1,z2,z3,z1102,z6]),(0,[z0,z1,z2,z3,z34,z542]),(0,[z0,z12,z105,z2,z3,z8]),(1,[z0,z1,z52,z152,z4])],[(0,[z0,z1,z2,z3,z4,z1103]),(0,[z0,z1,z2,z3,z1104,z6]),(0,[z0,z1,z2,z3,z4,z525]),(0,[z0,z1,z1105,z2,z3,z4]),(0,[z0,z1,z2,z888,z34,z4])],[(0,[z0,z1,z2,z3,z262,z503]),(0,[z0,z12,z1,z2,z3,z263]),(0,[z0,z1,z93,z2,z4,z341]),(0,[z0,z1,z2,z3,z4,z807])]],
   [[(0,[z43,z1,z132,z3,z4,z6]),(0,[z0,z1022,z1,z2,z3,z34]),(0,[z0,z63,z739,z3,z4,z6]),(0,[z0,z1106,z1,z2,z3,z4]),(0,[z0,z38,z1,z3,z96,z6]),(0,[z0,z524,z1,z143,z4,z6]),(0,[z0,z1,z1107,z3,z4,z6])],[(0,[z0,z1108,z1,z2,z3,z116]),(0,[z0,z1,z2,z3,z116,z17]),(0,[z0,z1109,z1,z2,z3,z4]),(0,[z0,z1,z2,z1110,z4,z6]),(0,[z0,z1,z2,z3,z4,z1111]),(0,[z0,z1,z2,z3,z1112,z6]),(0,[z0,z27,z2,z3,z4,z37]),(0,[z0,z119,z1,z270,z4,z6])],[(0,[z16,z40,z41,z2,z3,z6]),(0,[z42,z0,z451,z2,z3,z6]),(0,[z0,z2,z3,z1113,z4,z6]),(0,[z0,z1,z2,z3,z1114,z4]),(0,[z1,z2,z3,z4,z766,z6]),(0,[z0,z1,z152,z4,z32,z6]),(0,[z0,z1,z2,z3,z4,z656])],[(0,[z0,z40,z1,z2,z3,z6]),(0,[z0,z63,z128,z3,z34,z4]),(0,[z0,z1,z2,z3,z270,z147]),(0,[z255,z209,z1,z2,z3,z4])],[(0,[z0,z1115,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1116,z6]),(0,[z0,z1,z2,z3,z4,z264])],[(0,[z0,z1,z2,z1117,z4,z6]),(0,[z0,z451,z433,z1,z2,z3]),(0,[z0,z40,z1,z2,z3,z890]),(0,[z0,z1,z2,z3,z1118,z6]),(0,[z0,z1,z2,z3,z1119,z6]),(0,[z0,z1,z2,z3,z4,z779]),(0,[z0,z1,z2,z3,z34,z356]),(0,[z0,z209,z1,z2,z3,z34])],[(0,[z0,z1120,z1,z2,z3,z4]),(0,[z0,z1,z3,z1121,z4,z6]),(0,[z0,z1,z2,z3,z4,z1122]),(0,[z0,z1,z2,z3,z1123,z4]),(0,[z0,z119,z75,z1,z2,z34]),(0,[z0,z75,z12,z1,z2,z70]),(0,[z0,z1,z2,z547,z3,z34])],[(0,[z0,z1,z2,z3,z1124,z4]),(0,[z91,z209,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1125]),(0,[z0,z1,z2,z29,z34,z6]),(0,[z0,z274,z75,z1,z4,z6])]],
   [[(0,[z0,z1126,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z1127,z4]),(0,[z0,z1,z2,z3,z4,z1128]),(0,[z1,z2,z3,z4,z92,z766]),(0,[z0,z119,z38,z75,z1,z6]),(0,[z0,z1,z369,z2,z270,z4]),(0,[z0,z218,z1,z2,z3,z34])],[(0,[z45,z1,z2,z711,z4,z6]),(0,[z0,z1,z187,z3,z143,z6]),(0,[z0,z2,z771,z22,z4,z6]),(0,[z0,z754,z388,z1,z2,z3]),(0,[z0,z1,z3,z4,z298,z6]),(0,[z0,z1,z369,z53,z34,z4]),(0,[z0,z1,z53,z4,z695,z6]),(0,[z0,z75,z1,z2,z747,z6])],[(0,[z0,z1,z386,z3,z4,z6]),(0,[z0,z1,z2,z319,z34,z4]),(0,[z0,z186,z40,z1,z3,z6]),(0,[z240,z1,z2,z57,z34,z4]),(0,[z0,z1,z2,z3,z4,z278]),(0,[z109,z1,z2,z3,z34,z36]),(0,[z0,z1129,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z262,z34]),(0,[z0,z1,z2,z3,z1130,z4]),(0,[z0,z75,z1,z2,z34,z70])],[(0,[z16,z41,z2,z3,z4,z482]),(0,[z0,z1,z2,z3,z1131,z6]),(1,[z0,z259,z1,z3,z34]),(0,[z0,z1,z2,z1132,z4,z6]),(0,[z0,z1,z2,z3,z147,z1051]),(0,[z0,z197,z1,z2,z139,z4]),(1,[z0,z1,z125,z169,z4]),(0,[z102,z1,z2,z3,z612,z4])],[(0,[z0,z1,z1133,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1134]),(0,[z0,z105,z11,z3,z8,z6]),(0,[z0,z274,z75,z1,z3,z6])],[(0,[z0,z186,z433,z1,z3,z4]),(0,[z0,z1,z2,z3,z1135,z6]),(0,[z0,z2,z3,z145,z4,z6]),(0,[z0,z1,z1136,z2,z3,z4]),(0,[z0,z1137,z1,z2,z3,z4]),(0,[z0,z27,z1,z2,z3,z106]),(0,[z0,z1,z3,z143,z129,z6]),(0,[z0,z1,z2,z3,z34,z364]),(0,[z0,z1,z2,z77,z4,z13])],[(0,[z0,z1,z1138,z3,z4,z6]),(0,[z240,z0,z75,z1,z2,z34]),(1,[z0,z277,z2,z3,z34]),(0,[z0,z1,z2,z3,z34,z312]),(0,[z91,z296,z1,z2,z3,z4]),(0,[z0,z112,z2,z3,z4,z450]),(0,[z0,z1,z2,z3,z1139,z6]),(0,[z0,z185,z1,z2,z3,z34])],[(0,[z43,z1,z3,z683,z4,z6]),(0,[z0,z259,z3,z145,z4,z6])]],
   [[(0,[z16,z41,z202,z3,z4,z6]),(0,[z0,z149,z12,z1,z2,z4]),(0,[z0,z1,z2,z4,z1140,z6]),(0,[z0,z1141,z1,z3,z4,z6]),(0,[z0,z1,z2,z30,z334,z6]),(0,[z0,z1,z2,z3,z88,z264])],[(0,[z0,z305,z1,z2,z3,z34]),(0,[z0,z1142,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1143]),(0,[z0,z1144,z1,z2,z3,z6]),(0,[z0,z1,z374,z2,z3,z34]),(0,[z0,z75,z1,z2,z658,z6]),(0,[z0,z1,z52,z2,z3,z30]),(0,[z0,z108,z2,z3,z443,z4])],[(0,[z0,z1108,z1,z2,z3,z4]),(0,[z0,z1,z1145,z3,z4,z6]),(0,[z0,z1146,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1147]),(0,[z0,z1148,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z583]),(0,[z0,z144,z1,z2,z3,z106]),(0,[z0,z119,z1,z512,z4,z6]),(0,[z0,z1149,z1,z2,z3,z6])],[(0,[z0,z1,z2,z3,z34,z284]),(0,[z0,z1,z2,z3,z35,z4]),(0,[z0,z1,z52,z2,z152,z4]),(0,[z0,z12,z1,z2,z3,z30])],[(0,[z0,z1,z2,z3,z6,z1150]),(0,[z0,z149,z1,z2,z34,z4]),(0,[z0,z1,z11,z3,z4,z6]),(0,[z0,z119,z1,z474,z4,z6]),(0,[z0,z1,z69,z2,z3,z34])],[(0,[z0,z483,z353,z1,z3,z4]),(0,[z0,z1,z2,z3,z34,z556]),(0,[z0,z38,z1,z2,z3,z248]),(0,[z0,z1,z2,z4,z780,z6])],[(0,[z0,z1,z2,z3,z1151,z6]),(0,[z0,z12,z64,z2,z56,z4]),(0,[z0,z2,z3,z8,z761,z6]),(0,[z0,z393,z218,z2,z3,z4])],[(0,[z0,z1,z2,z1152,z4,z6]),(0,[z0,z259,z149,z1,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z1153]),(0,[z0,z1,z2,z3,z4,z1154]),(0,[z0,z119,z388,z1,z2,z6]),(0,[z0,z197,z1,z2,z442,z4]),(0,[z0,z1,z2,z3,z34,z375])],[(0,[z0,z1,z2,z3,z4,z1155]),(1,[z1,z2,z711,z4,z6]),(0,[z0,z1156,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z134,z67]),(0,[z0,z1,z2,z3,z231,z34])],[(0,[z1,z2,z3,z4,z766,z89]),(0,[z0,z1,z369,z730,z4,z6]),(0,[z0,z38,z12,z1,z3,z96]),(0,[z0,z1,z2,z3,z803,z34])],[(0,[z0,z1,z2,z3,z4,z1157]),(0,[z0,z1,z1158,z3,z4,z6]),(0,[z0,z467,z2,z3,z145,z4]),(0,[z0,z1,z1159,z3,z4,z6]),(0,[z0,z597,z1,z2,z3,z34]),(0,[z0,z1,z125,z3,z4,z32])],[(0,[z0,z1,z2,z3,z4,z17]),(0,[z16,z483,z41,z2,z3,z4]),(0,[z0,z1160,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z1161,z4]),(0,[z0,z422,z2,z56,z4,z6]),(0,[z0,z105,z1,z2,z247,z34]),(0,[z0,z1,z2,z3,z4,z1162]),(0,[z0,z274,z1,z60,z4,z6]),(0,[z0,z1,z2,z3,z4,z1163])],[(0,[z0,z2,z3,z8,z300,z6]),(0,[z0,z1,z2,z1164,z4,z6]),(0,[z0,z2,z3,z34,z145,z4])],[(0,[z0,z1,z2,z287,z4,z482]),(0,[z0,z1,z2,z3,z4,z1165]),(0,[z0,z1,z2,z114,z3,z34])],[(0,[z240,z1,z2,z626,z4,z6]),(0,[z0,z1,z2,z3,z477,z4]),(0,[z0,z1,z2,z1166,z4,z6]),(0,[z0,z108,z2,z3,z4,z37]),(0,[z0,z1,z408,z2,z3,z4]),(0,[z0,z1,z3,z34,z4,z298])]],
   [[(0,[z0,z1,z202,z3,z34,z4]),(0,[z0,z1167,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z34,z700]),(0,[z0,z1,z2,z3,z4,z1168]),(0,[z0,z640,z1,z2,z3,z34])],[(0,[z0,z1,z2,z3,z4,z1169]),(0,[z0,z1,z2,z3,z34,z290]),(0,[z0,z1,z2,z1170,z4,z6]),(0,[z62,z1,z81,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z269]),(0,[z0,z1,z1171,z3,z4,z6]),(0,[z0,z131,z2,z22,z4,z6]),(0,[z0,z105,z2,z3,z500,z6]),(0,[z0,z112,z2,z3,z490,z90]),(0,[z0,z1,z2,z3,z1172,z6]),(0,[z0,z1,z2,z4,z747,z6]),(0,[z0,z1068,z1,z3,z34,z4])],[(0,[z0,z453,z1,z2,z3,z34]),(0,[z666,z1,z2,z3,z36,z6]),(0,[z0,z388,z1,z408,z2,z3]),(0,[z0,z12,z1,z2,z3,z88])],[(0,[z0,z1,z202,z287,z4,z6]),(0,[z91,z1,z2,z3,z4,z92]),(0,[z0,z1,z2,z3,z1173,z6]),(0,[z0,z1,z2,z3,z1174,z6]),(0,[z0,z1,z2,z3,z761,z6]),(0,[z0,z119,z1,z550,z4,z6]),(0,[z0,z1,z93,z2,z3,z4]),(0,[z0,z1,z2,z124,z334,z6])],[(0,[z66,z1,z2,z3,z134,z6]),(0,[z0,z1,z2,z29,z88,z6]),(0,[z0,z38,z1,z3,z34,z96]),(0,[z0,z1,z2,z3,z140,z87]),(0,[z0,z75,z1,z317,z70,z6])],[(0,[z0,z1,z2,z1175,z4,z6]),(0,[z0,z1,z2,z3,z34,z106]),(0,[z0,z1,z2,z3,z1176,z6])],[(0,[z16,z353,z41,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1177]),(0,[z0,z277,z2,z3,z35,z4]),(0,[z0,z1,z11,z3,z4,z272]),(0,[z0,z12,z1,z2,z247,z4]),(0,[z0,z119,z1,z270,z148,z4])],[(0,[z0,z353,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1178]),(0,[z0,z1179,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z1180,z6]),(0,[z0,z1,z1181,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1182]),(0,[z0,z1,z2,z3,z4,z1183]),(0,[z0,z1,z2,z3,z1184,z6]),(0,[z0,z1,z3,z4,z978,z6])]],
   [[(0,[z0,z1,z2,z1185,z4,z6]),(0,[z0,z483,z186,z1,z3,z4]),(0,[z0,z1,z2,z3,z34,z36]),(0,[z0,z1186,z1,z2,z3,z4]),(0,[z0,z119,z1,z148,z4,z282])],[(0,[z0,z1120,z1,z2,z3,z290]),(0,[z0,z121,z2,z3,z290,z6]),(0,[z0,z1,z2,z3,z4,z1187]),(0,[z66,z0,z277,z2,z3,z6]),(0,[z0,z149,z1,z2,z35,z4]),(0,[z0,z27,z315,z2,z3,z4]),(0,[z0,z44,z46,z3,z34,z4]),(0,[z0,z121,z2,z3,z450,z6]),(0,[z0,z1,z2,z3,z746,z6])],[(0,[z0,z171,z1,z2,z3,z34]),(0,[z109,z1,z2,z3,z36,z6]),(0,[z0,z1,z2,z29,z4,z272]),(1,[z0,z1,z3,z746,z6])],[(0,[z0,z1,z2,z3,z4,z947]),(0,[z66,z48,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1188]),(0,[z0,z1,z52,z3,z124,z87]),(0,[z0,z31,z1,z2,z152,z4])],[(0,[z0,z1,z2,z3,z4,z1189]),(0,[z0,z1,z3,z405,z4,z6])],[(0,[z16,z41,z386,z3,z4,z6]),(0,[z0,z1,z3,z1190,z4,z6]),(0,[z0,z190,z12,z2,z22,z4]),(0,[z0,z1,z15,z3,z4,z87]),(0,[z0,z1,z2,z76,z60,z6]),(0,[z0,z75,z1,z2,z14,z6])],[(0,[z0,z1,z1191,z3,z4,z6]),(0,[z221,z1,z2,z3,z36,z6]),(0,[z0,z1,z2,z3,z34,z541]),(0,[z0,z1,z3,z746,z96,z6])],[(0,[z0,z12,z1,z2,z3,z567]),(0,[z0,z1,z2,z3,z4,z1192])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 514) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 514).take 515) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1029).take 214) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1243)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [514, 515, 214] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 81).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 81).take 86).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 167).take 76).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 243).take 13).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [81, 86, 76, 13] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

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

end PEqualNP.Outside.L_meta_84853

theorem PEqualNP.Outside.L_meta_84853 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132424 * 2 ^ 32 + 3934816392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132424 * 2 ^ 32 + 3934816392) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84853.solve