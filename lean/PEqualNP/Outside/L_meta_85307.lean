import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85307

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
  Nat.testBit (4007716992 * 2 ^ 32 + 4007690368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x8870c1dd8e1c36d0#64 ++ 0x0621c307763870db#64 ++ 0xd8f1c3ff9e3c7ffd#64 ++ 0xbf63c70ffe78f1ff#64 : BitVec 256),
   (0x0b161c2ea6c58b48#64 ++ 0x402c5870ba9b162d#64 ++ 0xef1e3c3fe7c78fde#64 ++ 0xdfbc78f0ff9f1e3f#64 : BitVec 256),
   (0x700b6ec37802dd84#64 ++ 0x21c02dbb0de00b76#64 ++ 0xf01fffc3f807ffef#64 ++ 0xffc07fff0fe01fff#64 : BitVec 256),
   (0x75a037747b680e02#64 ++ 0x11d680ddd1eda038#64 ++ 0xffe03ffc7ff80e37#64 ++ 0x17ff80fff1ffe038#64 : BitVec 256),
   (0x3edd800055b76001#64 ++ 0x0cfb76000156dd80#64 ++ 0x7fffc0007ffff007#64 ++ 0xe5ffff0001ffffc0#64 : BitVec 256),
   (0xbffffbbb80000000#64 ++ 0xfaffffeeee000000#64 ++ 0xbfffffff80000038#64 ++ 0x06fffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [9, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x03061c2220c18908 0x400c187088830624 0x270e3c0061c38002 0x409c38f001870e00

def z1 : W := mkw 0x0810000c86040240 0x0020400032181009 0xc810003f86040fdc 0x9f204000fe18103f

def z2 : W := mkw 0x3edd800055b76001 0x0cfb76000156dd80 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z3 : W := mkw 0x700b6ec37802dd84 0x21c02dbb0de00b76 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z4 : W := mkw 0x75a037747b680e02 0x11d680ddd1eda038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z5 : W := mkw 0x8870c1dd8e1c36d0 0x0621c307763870db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z6 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0xbfffffff80000038 0x06fffffffe000000

def z7 : W := mkw 0x0b161c2ea6c58b48 0x402c5870ba9b162d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z8 : W := mkw 0x3480000051200000 0x00d2000001448000 0x7fe000007ff80007 0x05ff800001ffe000

def z9 : W := mkw 0x35a0333000000000 0x10d680ccc0000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z10 : W := mkw 0xb5a27bbb80000000 0xf2d689eeee000000 0xbfe03fff80000038 0x06ff80fffe000000

def z11 : W := mkw 0x8870c19984142000 0x0621c30666105080 0xd8f1c3ff9e3c703d 0xa763c70ffe78f1c0

def z12 : W := mkw 0xbffffbbbd5b76001 0xfeffffeeef56dd80 0xfffffffffffff03f 0xe7ffffffffffffc0

def z13 : W := mkw 0x81227bbb80000000 0xf20489eeee000000 0x80003fff80000038 0x020000fffe000000

def z14 : W := mkw 0xfdf0f7fdff7c3ed2 0x17f7c3dff7fdf0fb 0xfff1fffffffc7fff 0xbfffc7fffffff1ff

def z15 : W := mkw 0x05a011740b680602 0x10168045d02da018 0xdfe003fc1ff80e35 0x177f800ff07fe038

def z16 : W := mkw 0x0a16080a84858148 0x402858202a121605 0x001e0003800781c8 0xc80078000e001e07

def z17 : W := mkw 0x8060c1d50e1c36d0 0x06018307543870db 0x50e1c3c01e3c7fe5 0xb943870f0078f1ff

def z18 : W := mkw 0x0ed4800005b52001 0x0c3b52000016d480 0x0fe0000007f80000 0x003f8000001fe000

def z19 : W := mkw 0x300b6a8350024000 0x20c02daa0d400900 0xf01fffc3f807f02f 0xe7c07fff0fe01fc0

def z20 : W := mkw 0x01023a2200000000 0xf00408e888000000 0x00003c0000000000 0x000000f000000000

def z21 : W := mkw 0x300b6a8300000000 0x20c02daa0c000000 0xb01fffc380000028 0x06c07fff0e000000

def z22 : W := mkw 0x8ff4913880000000 0xda3fd244e2000000 0x0fe0003c00000010 0x003f8000f0000000

def z23 : W := mkw 0x0000040020c18908 0x0000001000830624 0x0000000061c38002 0x4000000001870e00

def z24 : W := mkw 0xf5e9f7f57b680e02 0xbbd7a7dfd5eda038 0xffe1fffc7ff80e37 0x17ff87fff1ffe038

def z25 : W := mkw 0x0850c0c10c143480 0x04214303043050d2 0xd8f1c3c39e3c7fed 0xbf63c70f0e78f1ff

def z26 : W := mkw 0x05a0113403680202 0x10168044d00da008 0x0fe0003c07f80010 0x003f8000f01fe000

def z27 : W := mkw 0x400004447b680e02 0x0100001111eda038 0x400000007ff80e07 0x1100000001ffe038

def z28 : W := mkw 0x400044c17802dd84 0x0100011305e00b76 0xd011c3c3f807ffef 0xff40470f0fe01fff

def z29 : W := mkw 0x8b76ddffaeddbfd8 0x462ddb77febb76ff 0xffffffffffffffff 0xffffffffffffffff

def z30 : W := mkw 0x34c9800051326001 0x0cd326000144c980 0x10e1c00018387001 0x204387000060e1c0

def z31 : W := mkw 0x3fdf9c2ef7f7eb49 0x4cff7e70bbdfdfad 0xfffffc3fffffffdf 0xfffffff0ffffffff

def z32 : W := mkw 0x7b1f7eeffec7dfcc 0x61ec7dfbbffb1f7f 0xff1fffffffc7ffff 0xfffc7fffffff1fff

def z33 : W := mkw 0xbffffbbb84858148 0xfaffffeeee121605 0xbfffffff800781f8 0xcefffffffe001e07

def z34 : W := mkw 0x74a963d1592a5486 0x31d2a58f4564a952 0x10e1c3c018387021 0x2043870f0060e1c0

def z35 : W := mkw 0x75ab7ff77b6adf86 0x31d6adffddedab7e 0xffffffffffffffff 0xffffffffffffffff

def z36 : W := mkw 0x0b161c6eaeddbfd8 0x442c5871babb76ff 0xef1e3c3fffffffdf 0xffbc78f0ffffffff

def z37 : W := mkw 0x00020c0220008900 0x0000083008800224 0xe01e3c03e0078fce 0xdf8078f00f801e3f

def z38 : W := mkw 0x3edd800051326001 0x0cfb76000144c980 0x3fffc00018387001 0x24ffff000060e1c0

def z39 : W := mkw 0xbfffffbff7f7eb49 0xfefffffeffdfdfad 0xffffffffffffffff 0xffffffffffffffff

def z40 : W := mkw 0x085080440e1c36d0 0x04214201103870db 0x58f1c0001e3c7fc5 0xbd63c7000078f1ff

def z41 : W := mkw 0x700904407802dd84 0x01c0241101e00b76 0x701fc0007807ffc7 0xfdc07f0001e01fff

def z42 : W := mkw 0xbffd9138d5b76001 0xdefff644e356dd80 0x7fffc03c7ffff017 0xe5ffff00f1ffffc0

def z43 : W := mkw 0x74e9a350593a6403 0x1dd3a68d4164e990 0x10e1c3c018387021 0x2043870f0060e1c0

def z44 : W := mkw 0x0a5d800004976001 0x0c29760000125d80 0x001fc0000007f000 0xe0007f0000001fc0

def z45 : W := mkw 0x7f963e2ef7e58b4a 0x51fe58f8bbdf962d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z46 : W := mkw 0x368d000051a34001 0x08da340001468d00 0x7fee00007ffb8007 0x45ffb80001ffee00

def z47 : W := mkw 0x3edd800004976001 0x0cfb760000125d80 0x3fffc0000007f000 0xe4ffff0000001fc0

def z48 : W := mkw 0x000000440e1c36d0 0x04000001103870db 0x400000001e3c7fc5 0xb90000000078f1ff

def z49 : W := mkw 0xbffffbbbd1326001 0xfeffffeeef44c980 0xbfffffff98387039 0x26fffffffe60e1c0

def z50 : W := mkw 0x3009000050024000 0x00c0240001400900 0x701fc0007807f007 0xe5c07f0001e01fc0

def z51 : W := mkw 0x8a5fc88b84976001 0xee297f222e125d80 0x001fc0038007f008 0xe0007f000e001fc0

def z52 : W := mkw 0x778f3e2271600802 0xf9de3cf889c58020 0x270e3c0061c00002 0x009c38f001870000

def z53 : W := mkw 0x4b161c6effed8f4a 0x412c5871bbffb63d 0xef1e3c3fffff8fdf 0xdfbc78f0fffffe3f

def z54 : W := mkw 0x000b48830002d184 0x20002d220c000b46 0x001fc0038007f1c8 0xe8007f000e001fc7

def z55 : W := mkw 0x0910142ca6440a40 0x00244050b2991029 0xef103c3fe7c40fde 0x9fbc40f0ff9f103f

def z56 : W := mkw 0x0b16182a84858148 0x402c5860aa121605 0xaf1e3c3f800781d8 0xcebc78f0fe001e07

def z57 : W := mkw 0x081040cd8e0416c0 0x002041033638105b 0xd811c3ff9e047ffd 0xbf60470ffe7811ff

def z58 : W := mkw 0x700962c158025484 0x21c0258b05600952 0x1001c3c018007021 0x2040070f006001c0

def z59 : W := mkw 0x0a54800004952000 0x0429520000125480 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z60 : W := mkw 0x01021c2ea2408b48 0x40040870ba89022d 0xe01e3c3fe0078fde 0xdf8078f0ff801e3f

def z61 : W := mkw 0xbffffbbb84142000 0xfeffffeeee105080 0xffffffff9e3c703d 0xa7fffffffe78f1c0

def z62 : W := mkw 0x7000260070000800 0x01c0009801c00020 0x20003c0060000002 0x008000f001800000

def z63 : W := mkw 0x01021c2622408b00 0x000408709889022c 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z64 : W := mkw 0x400004447f7c3ed2 0x0500001111fdf0fb 0x400000007ffc7fc7 0xb900000001fff1ff

def z65 : W := mkw 0x0a14000004850000 0x0028500000121400 0x001e000000078000 0xc000780000001e00

def z66 : W := mkw 0x002001540a080600 0x0000800550282018 0xd8e003fc1e380e35 0x1763800ff078e038

def z67 : W := mkw 0x0100142422400a00 0x0004005090890028 0xef003c3c67c00e16 0x17bc00f0f19f0038

def z68 : W := mkw 0xb4e9e39100000000 0xbad3a78e44000000 0x10e1c3c000000020 0x0043870f00000000

def z69 : W := mkw 0x0000000051200000 0x0000000001448000 0x400000007ff80007 0x0100000001ffe000

def z70 : W := mkw 0x412037742a480e02 0x110480ddd0a92038 0x80003ffc00000e30 0x120000fff0000038

def z71 : W := mkw 0xfdfbffffff7effd6 0x37f7effffffdfbff 0xffffffffffffffff 0xffffffffffffffff

def z72 : W := mkw 0x34a0231000000000 0x10d2808c40000000 0x10e003c000000020 0x0043800f00000000

def z73 : W := mkw 0x0810000004040000 0x0020400000101000 0x4810000006040004 0x8520400000181000

def z74 : W := mkw 0xfffffffffec7dfcc 0xfbfffffffffb1f7f 0xffffffffffc7ffff 0xffffffffffff1fff

def z75 : W := mkw 0x05a0153423680a02 0x10168054d08da028 0xefe03c3c67f80e16 0x17bf80f0f19fe038

def z76 : W := mkw 0x8870c1dd8e1c36d0 0x0621c307763870db 0x8011c3ff80047ff8 0xba00470ffe0011ff

def z77 : W := mkw 0x3fdf9c2ea6c58b48 0x48ff7e70ba9b162d 0xfffffc3fe7c78fde 0xdffffff0ff9f1e3f

def z78 : W := mkw 0x0000000055b76001 0x040000000156dd80 0x400000007ffff007 0xe100000001ffffc0

def z79 : W := mkw 0x000040c108001480 0x0000010304200052 0xd011c3c398047fed 0xbf40470f0e6011ff

def z80 : W := mkw 0xf87befdffe1effd4 0x27e1efbf7ff87bff 0xf8fffffffe3fffff 0xffe3fffffff8ffff

def z81 : W := mkw 0x702027547a080e00 0x01c0809d51e82038 0xf8e03ffc7e380e37 0x17e380fff1f8e038

def z82 : W := mkw 0x0b14102c86c50248 0x402c5040b21b1409 0xcf10003f87c40fdc 0x9f3c4000fe1f103f

def z83 : W := mkw 0x74a0235059280402 0x11d2808d4164a010 0x10e003c018380021 0x0043800f0060e000

def z84 : W := mkw 0x3edd800cd7b76241 0x0cfb7600335edd89 0xffffc03fffffffdf 0xffffff00ffffffff

def z85 : W := mkw 0xbffffbbbd1a34001 0xfaffffeeef468d00 0xbfffffffe1c3803a 0x46ffffffff870e00

def z86 : W := mkw 0x7edfeec37802dd84 0x29fb7fbb0de00b76 0xffffffc3f807ffef 0xffffffff0fe01fff

def z87 : W := mkw 0x700b6ec37db7fd85 0x25c02dbb0df6dff6 0xf01fffc3ffffffef 0xffc07fff0fffffff

def z88 : W := mkw 0x7000264078000c00 0x01c0009901e00030 0xf0003fc078000e27 0x17c000ff01e00038

def z89 : W := mkw 0x710b7eeffa42dfcc 0x61c42dfbbfe90b7f 0xf01ffffff807ffff 0xffc07fffffe01fff

def z90 : W := mkw 0x7efda3505dbf6403 0x1dfbf68d4176fd90 0x7fffc3c07ffff027 0xe5ffff0f01ffffc0

def z91 : W := mkw 0x0b161c2ea6c58b48 0x402c5870ba9b162d 0x8f003c3f87c00fd8 0x1a3c00f0fe1f003f

def z92 : W := mkw 0x0000040422408b48 0x000000101089022d 0x0000000000000fc0 0x180000000000003f

def z93 : W := mkw 0xbffffbbb84850000 0xfaffffeeee121400 0xffffffffe7c7803e 0xc7ffffffff9f1e00

def z94 : W := mkw 0xbffffbbbd0024000 0xfaffffeeef400900 0xfffffffff807f03f 0xe7ffffffffe01fc0

def z95 : W := mkw 0x8ef4811c87bd2251 0x0e3bd204721ef489 0x0fe0003c07f80010 0x003f8000f01fe000

def z96 : W := mkw 0x700b6ec328009d84 0x21c02dbb0ca00276 0xb01fffc380000fe8 0x1ec07fff0e00003f

def z97 : W := mkw 0x700b2e027002c904 0x21c02cb809c00b24 0x200e3c0060038002 0x408038f001800e00

def z98 : W := mkw 0x7fb4377cffed0e4a 0x51fed0ddf3ffb439 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z99 : W := mkw 0x74a027547b680e02 0x11d2809d51eda038 0x50e003c07ff80e27 0x1143800f01ffe038

def z100 : W := mkw 0x75a0373473680a02 0x11d680dcd1cda028 0x2fe03c3c67f80012 0x00bf80f0f19fe000

def z101 : W := mkw 0x7edfae0275b7e905 0x2dfb7eb809d6dfa4 0x7ffffc007ffff007 0xe5fffff001ffffc0

def z102 : W := mkw 0x35a033740a080600 0x10d680cdd0282018 0xffe03ffc1e380e35 0x17ff80fff078e038

def z103 : W := mkw 0x0b16182e86c58348 0x402c5860ba1b160d 0x0f1e003f87c781d8 0xc83c7800fe1f1e07

def z104 : W := mkw 0x0b16182a80000000 0x402c5860aa000000 0xaf1e3c3f80000018 0x06bc78f0fe000000

def z105 : W := mkw 0x8870c19980000000 0x0221c30666000000 0x98f1c3ff80000038 0x0663c70ffe000000

def z106 : W := mkw 0x8850800884142050 0x0621420022105081 0x0000000000000000 0x0000000000000000

def z107 : W := mkw 0xbffffbbb8002d184 0xfaffffeeee000b46 0xbfffffff8007f1f8 0xeefffffffe001fc7

def z108 : W := mkw 0x0000408100000000 0x0000010204000000 0x9011c3c380000028 0x0640470f0e000000

def z109 : W := mkw 0x702b6fd77a0adf84 0x21c0adbf5de82b7e 0xf8fffffffe3fffff 0xffe3fffffff8ffff

def z110 : W := mkw 0x012015742a480e00 0x00048055d0a92038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z111 : W := mkw 0x3009000050024000 0x00c0240001400900 0x1001c00018007001 0x20400700006001c0

def z112 : W := mkw 0x8060c1d108183490 0x06018307442060d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z113 : W := mkw 0x4100362020400802 0x110400d880810020 0x00003c0000000000 0x000000f000000000

def z114 : W := mkw 0xfffffffbf802dd84 0xfbffffffefe00b76 0xfffffffff807ffff 0xffffffffffe01fff

def z115 : W := mkw 0xfffffffffb680e02 0xfbffffffffeda038 0xfffffffffff80e3f 0x17ffffffffffe038

def z116 : W := mkw 0xbffffbff8e1c36d0 0xfeffffeffe3870db 0xffffffff9e3c7ffd 0xbffffffffe78f1ff

def z117 : W := mkw 0x0000040020008900 0x0000001000800224 0x4000000060078fc6 0xd900000001801e3f

def z118 : W := mkw 0x3009628100000000 0x20c0258a04000000 0x1001c3c000000020 0x0040070f00000000

def z119 : W := mkw 0x300b6a830002d184 0x20c02daa0c000b46 0xb01fffc38007f1e8 0xeec07fff0e001fc7

def z120 : W := mkw 0xb5e9f3b100000000 0xbad7a7cec4000000 0xbfe1fffc00000030 0x06ff87fff0000000

def z121 : W := mkw 0x75a037747b680e02 0x11d680ddd1eda038 0xa7003ffc61c00e32 0x129c00fff1870038

def z122 : W := mkw 0x0a160c0aa4858948 0x402858302a921625 0xe01e3c03e0078fce 0xdf8078f00f801e3f

def z123 : W := mkw 0x400004407802dd84 0x0100001101e00b76 0x400000007807ffc7 0xf900000001e01fff

def z124 : W := mkw 0x8850c08980000000 0x0221430226000000 0x0011c00380000008 0x000047000e000000

def z125 : W := mkw 0xfa5feecbf802dd84 0xebe97fbb2fe00b76 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z126 : W := mkw 0x400004447fed8f4a 0x0100001111ffb63d 0x400000007fff8fc7 0xd900000001fffe3f

def z127 : W := mkw 0x7fb63f7effed8f4a 0x51fed8fdfbffb63d 0xfffe3fffffff8fff 0xdffff8fffffffe3f

def z128 : W := mkw 0x802041dd8a0816d0 0x020081077628205b 0x800003ff80000ff8 0x1a00000ffe00003f

def z129 : W := mkw 0x0020011402080200 0x0000800450082008 0x08e0003c06380010 0x00238000f018e000

def z130 : W := mkw 0x8870c1d10c1c3490 0x0621c307443070d2 0x58f1c3c01e3c7025 0xa563c70f0078f1c0

def z131 : W := mkw 0x3edd800000000000 0x08fb760000000000 0x3fffc00000000000 0x04ffff0000000000

def z132 : W := mkw 0x7580362071600802 0x11d600d881c58020 0x27003c0061c00002 0x009c00f001870000

def z133 : W := mkw 0x0000000406c50248 0x00000000101b1409 0x0000000007c00000 0x00000000001f0000

def z134 : W := mkw 0x0a16080a80000000 0x402858202a000000 0x001e000380000008 0x000078000e000000

def z135 : W := mkw 0x3e9d000055a74001 0x08fa740001569d00 0x6f1e000067c78006 0xc5bc7800019f1e00

def z136 : W := mkw 0x8870c19d861c32d0 0x0621c306761870cb 0x08f1c03f863c71d8 0xa823c700fe18f1c7

def z137 : W := mkw 0x3e94000055a50000 0x00fa500001569400 0x7ffe00007fff8007 0xc5fff80001fffe00

def z138 : W := mkw 0x40020c427802dd84 0x0100083109e00b76 0xe01e3c03f807ffcf 0xff8078f00fe01fff

def z139 : W := mkw 0x70026ec378009d84 0x21c009bb0de00276 0xf0003fc3f8000fef 0x1fc000ff0fe0003f

def z140 : W := mkw 0x4000044078000c00 0x0100001101e00030 0x4000000078000e07 0x1100000001e00038

def z141 : W := mkw 0x84e0811000000000 0x9a13820440000000 0x00e0000000000000 0x0003800000000000

def z142 : W := mkw 0x70022e4278008d00 0x01c008b909e00234 0xf01e3fc3f8078fef 0xdfc078ff0fe01e3f

def z143 : W := mkw 0x400004442a480e02 0x0100001110a92038 0x0000000000000e00 0x1000000000000038

def z144 : W := mkw 0x0b161c2224c58908 0x402c587088931624 0x6f1e3c0067c78006 0xc5bc78f0019f1e00

def z145 : W := mkw 0xbefdc1dd8e1c36d0 0x0efbf707763870db 0xffffc3ff9e3c7ffd 0xbfffff0ffe78f1ff

def z146 : W := mkw 0x758b3e227162c906 0x31d62cf889c58b24 0x270e3c0061c38002 0x409c38f001870e00

def z147 : W := mkw 0x0100102000000000 0x0004004080000000 0xaf003c3c00000010 0x06bc00f0f0000000

def z148 : W := mkw 0x8a76c9df8e9db7d8 0x4629db277e3a76df 0xd8ffc3ff9e3ffffd 0xff63ff0ffe78ffff

def z149 : W := mkw 0x0000040426c58b48 0x00000010109b162d 0x4000000067c78fc6 0xd9000000019f1e3f

def z150 : W := mkw 0x45a037742b680e02 0x111680ddd0ada038 0x8fe03ffc07f80e30 0x123f80fff01fe038

def z151 : W := mkw 0x0a14000004850000 0x0028500000121400 0x6f1e000067c78006 0xc5bc7800019f1e00

def z152 : W := mkw 0x000004442eddbfd8 0x0400001110bb76ff 0x400000007fffffc7 0xf900000001ffffff

def z153 : W := mkw 0x7ffdb7747fff6e03 0x1dfff6ddd1fffdb8 0xfffffffc7ffffe37 0xf7fffffff1fffff8

def z154 : W := mkw 0xbefdc1dddfbf76d1 0x0efbf707777efddb 0xffffc3ffffffffff 0xffffff0fffffffff

def z155 : W := mkw 0x3489000051224000 0x00d2240001448900 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z156 : W := mkw 0x700b6e837002d984 0x21c02dba0dc00b66 0x201ffc03e007f1ca 0xe8807ff00f801fc7

def z157 : W := mkw 0x7edde2c15db77485 0x2dfb778b0576ddd2 0x7fffc3c07ffff027 0xe5ffff0f01ffffc0

def z158 : W := mkw 0x748004447b680e02 0x01d2001111eda038 0x7fe000007ff80e07 0x15ff800001ffe038

def z159 : W := mkw 0xbdf0f3fd8e1c36d0 0x16f7c3cff63870db 0xfff1ffff9e3c7ffd 0xbfffc7fffe78f1ff

def z160 : W := mkw 0x75ab3f767b6acf06 0x31d6acfdd9edab3c 0xffee3ffc7ffb8e37 0x57ffb8fff1ffee38

def z161 : W := mkw 0x8a5fc88b841430d0 0xee297f222e1050c3 0x001fc003800471c8 0xa8007f000e0011c7

def z162 : W := mkw 0x3580142473600a00 0x00d6005091cd8028 0xffe03c3c7ff80e17 0x17ff80f0f1ffe038

def z163 : W := mkw 0x8b74d1fd8edd36d8 0x462dd347f63b74db 0xdff1c3ff9ffc7ffd 0xbf7fc70ffe7ff1ff

def z164 : W := mkw 0x0ed4800005b52001 0x0c3b52000016d480 0x6ffe000067ff8006 0xc5bff800019ffe00

def z165 : W := mkw 0xc872efdfae1cbfd4 0x2721cbbf7eb872ff 0xd8f1ffff9e3c7ffd 0xbf63c7fffe78f1ff

def z166 : W := mkw 0x400b6ec32802dd84 0x21002dbb0ca00b76 0x801fffc38007ffe8 0xfa007fff0e001fff

def z167 : W := mkw 0xbffffbfb88001480 0xfaffffefee200052 0xffffffff98047ffd 0xbffffffffe6011ff

def z168 : W := mkw 0xbffffbff8a0816d0 0xfaffffeffe28205b 0xbfffffff80000ff8 0x1efffffffe00003f

def z169 : W := mkw 0xbffffbbf861c2250 0xfeffffeefe187089 0xbfffffff86380038 0x06fffffffe18e000

def z170 : W := mkw 0x378f3a2200000000 0xf8de3ce888000000 0x270e3c0000000000 0x009c38f000000000

def z171 : W := mkw 0x0020011000000000 0x0000800440000000 0x98e003fc00000030 0x0663800ff0000000

def z172 : W := mkw 0x0000000000000000 0x0000000000000000 0xc010000380040fcc 0x9f0040000e00103f

def z173 : W := mkw 0x710036647a400e00 0x01c400d991e90038 0xff003ffc7fc00e37 0x17fc00fff1ff0038

def z174 : W := mkw 0x000000445fbf76d1 0x04000001117efddb 0x400000007fffffc7 0xf900000001ffffff

def z175 : W := mkw 0x8a5fc88b80000000 0xea297f222e000000 0x001fc00380000008 0x00007f000e000000

def z176 : W := mkw 0x74a0275079280c02 0x11d2809d41e4a030 0xf0e03fc078380e27 0x17c380ff01e0e038

def z177 : W := mkw 0x0a14000055b76001 0x042850000156dd80 0x6f1e00007ffff007 0xe5bc780001ffffc0

def z178 : W := mkw 0x3ffdb33000000000 0x18fff6ccc0000000 0xbffffffc00000030 0x06fffffff0000000

def z179 : W := mkw 0xbedfc88b80000000 0xeafb7f222e000000 0x3fffc00380000008 0x04ffff000e000000

def z180 : W := mkw 0x00020c0220008900 0x0000083008800224 0x80003c0380000fc8 0x1a0000f00e00003f

def z181 : W := mkw 0x7edfeec37db7fd85 0x2dfb7fbb0df6dff6 0xffffffc3ffffffef 0xffffffff0fffffff

def z182 : W := mkw 0xbffffbffdfbf76d1 0xfeffffefff7efddb 0xffffffffffffffff 0xffffffffffffffff

def z183 : W := mkw 0x700b2e027002c904 0x21c02cb809c00b24 0x701ffc007807f007 0xe5c07ff001e01fc0

def z184 : W := mkw 0x8a5fc88b8002d184 0xea297f222e000b46 0x001fc0038007f1c8 0xe8007f000e001fc7

def z185 : W := mkw 0x8850c089841430d0 0x06214302261050c3 0x0011c003800471c8 0xa80047000e0011c7

def z186 : W := mkw 0x7a1f6ec37c87dd84 0x21e87dbb0df21f76 0xff1fffc3ffc7ffef 0xfffc7fff0fff1fff

def z187 : W := mkw 0x3b1f7aab80000000 0x60ec7deaae000000 0xbf1fffff80000038 0x06fc7ffffe000000

def z188 : W := mkw 0x81227fbfa2408b48 0xf20489fefe89022d 0x80003fff80000ff8 0x1a0000fffe00003f

def z189 : W := mkw 0x0120333000000000 0x100480ccc0000000 0x80003ffc00000030 0x020000fff0000000

def z190 : W := mkw 0x3000220000000000 0x00c0008800000000 0xb0003fc000000020 0x06c000ff00000000

def z191 : W := mkw 0x700026447b680e02 0x01c0009911eda038 0xf0003fc07ff80e27 0x17c000ff01ffe038

def z192 : W := mkw 0x0810000884040040 0x0020400022101001 0x00100003800401c8 0x880040000e001007

def z193 : W := mkw 0x8020011c82080250 0x0200800472082009 0x0000003c00000010 0x00000000f0000000

def z194 : W := mkw 0x0a160c0ea6c58b48 0x402858303a9b162d 0x401e0003e7c78fce 0xd90078000f9f1e3f

def z195 : W := mkw 0x74cbeec37932fd85 0x2dd32fbb0de4cbf6 0xf0ffffc3f83fffef 0xffc3ffff0fe0ffff

def z196 : W := mkw 0x412037742a480e02 0x110480ddd0a92038 0xef003ffc67c00e36 0x17bc00fff19f0038

def z197 : W := mkw 0x0306182200000000 0x400c186088000000 0x270e3c0000000000 0x009c38f000000000

def z198 : W := mkw 0x3480000000000000 0x00d2000000000000 0x3fe0000000000000 0x04ff800000000000

def z199 : W := mkw 0x3a5d800054976001 0x0ce9760001525d80 0x701fc0007807f007 0xe5c07f0001e01fc0

def z200 : W := mkw 0x710b7ee77a42df84 0x21c42dfb9de90b7e 0xff1fffffffc7ffff 0xfffc7fffffff1fff

def z201 : W := mkw 0x7a1f6ecbfc87ddcc 0x61e87dbb2ff21f77 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z202 : W := mkw 0x0000000406040240 0x0000000010181009 0x4000000006040fc4 0x990000000018103f

def z203 : W := mkw 0x74a023545b280602 0x11d2808d516ca018 0xd8e003fc1e380e35 0x1763800ff078e038

def z204 : W := mkw 0xbffffbbb85b52001 0xfeffffeeee16d480 0xbfffffff87f80038 0x06fffffffe1fe000

def z205 : W := mkw 0xc970f7fdae5c3ed2 0x1725c3dff6b970fb 0xd8f1ffff9e3c7ffd 0xbf63c7fffe78f1ff

def z206 : W := mkw 0x7edda6407db76c01 0x0dfb769901f6ddb0 0xffffffc07ffffe27 0xf7ffffff01fffff8

def z207 : W := mkw 0x8870811c861c2250 0x0621c20472187089 0x08e0003c06380010 0x00238000f018e000

def z208 : W := mkw 0x7edd84447fff6e03 0x0dfb761111fffdb8 0x7fffc0007ffffe07 0xf5ffff0001fffff8

def z209 : W := mkw 0x8a74c1dd8e9d36d0 0x0629d307763a74db 0xffffc3ffffffffff 0xffffff0fffffffff

def z210 : W := mkw 0x04a0011001280002 0x101280044004a000 0x00e0000000380000 0x000380000000e000

def z211 : W := mkw 0x74ab6fd3792add86 0x31d2adbf4de4ab76 0xf0ffffc3f83fffef 0xffc3ffff0fe0ffff

def z212 : W := mkw 0xbcf9e3dd8e1c36d0 0xbef3e78f763870db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z213 : W := mkw 0x0850800004142000 0x0421420000105080 0x58f1c0001e3c7005 0xa563c7000078f1c0

def z214 : W := mkw 0x887bc9df8e1ef7d4 0x2621ef277e387bdf 0xd8ffc3ff9e3ffffd 0xff63ff0ffe78ffff

def z215 : W := mkw 0x4b161c6efec7dfcc 0x412c5871bbfb1f7f 0xef1e3c3fffc7ffdf 0xffbc78f0ffff1fff

def z216 : W := mkw 0x8850c08d861432d0 0x06214302361850cb 0xc811c03f86047fdc 0xbf204700fe1811ff

def z217 : W := mkw 0xbfffffbfa6c58b48 0xfafffffefe9b162d 0xffffffffe7c78ffe 0xdfffffffff9f1e3f

def z218 : W := mkw 0xf4ebefd37802dd84 0xbbd3afbf4de00b76 0xf0ffffc3f807ffef 0xffc3ffff0fe01fff

def z219 : W := mkw 0xfdf0b77cff7c2e52 0x17f7c2ddf3fdf0b9 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z220 : W := mkw 0xb87beb9b80000000 0x22e1efae6e000000 0xb8ffffff80000038 0x06e3fffffe000000

def z221 : W := mkw 0x75a23f767b688f02 0x11d688fdd9eda23c 0xfffe3fffffff8fff 0xdffff8fffffffe3f

def z222 : W := mkw 0xbeffeb9b80000000 0xfafbffae6e000000 0x10ffc3c380000028 0x0043ff0f0e000000

def z223 : W := mkw 0x8b5fd8ab80000000 0xea2d7f62ae000000 0xaf1ffc3f80000018 0x06bc7ff0fe000000

def z224 : W := mkw 0x35ab7bb300000000 0x30d6adeecc000000 0xbfffffff80000038 0x06fffffffe000000

def z225 : W := mkw 0x0b361d7eaecd8f48 0x402cd875fabb363d 0xfffe3fffffff8fff 0xdffff8fffffffe3f

def z226 : W := mkw 0x40026ec328009d84 0x210009bb0ca00276 0x80003fc380000fe8 0x1a0000ff0e00003f

def z227 : W := mkw 0x8870c19d861c2250 0x0621c30676187089 0x98f1c3ff86380038 0x0663c70ffe18e000

def z228 : W := mkw 0x0040800000102000 0x0401020000004080 0x10e1c00018387001 0x204387000060e1c0

def z229 : W := mkw 0x0fb4113c87ed024a 0x503ed044f21fb409 0x0fe0003c07f80010 0x003f8000f01fe000

def z230 : W := mkw 0x00024cc328009d80 0x000009330ca00276 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z231 : W := mkw 0x3edd800004850000 0x08fb760000121400 0x7fffc00067c78006 0xc5ffff00019f1e00

def z232 : W := mkw 0x3edd800004142000 0x0cfb760000105080 0x7fffc0001e3c7005 0xa5ffff000078f1c0

def z233 : W := mkw 0x0020015008080400 0x0000800540202010 0x10e003c018380021 0x0043800f0060e000

def z234 : W := mkw 0xf5e0f7f57b783e92 0x17d783dfd5ede0fa 0xffe1fffc7ff87e37 0x37ff87fff1ffe1f8

def z235 : W := mkw 0xfffffbfbd8025484 0xfbffffefef600952 0xbfffffff98007039 0x26fffffffe6001c0

def z236 : W := mkw 0x7df0b7747f7c2e02 0x15f7c2ddd1fdf0b8 0xfff1fffc7ffc7e37 0xb7ffc7fff1fff1f8

def z237 : W := mkw 0x03061c2220c18908 0x400c187088830624 0xe71e3c03e1c78fce 0xdf9c78f00f871e3f

def z238 : W := mkw 0x7fddb62075f76803 0x1dff76d881d7dda0 0x7ffffc007ffff007 0xe5fffff001ffffc0

def z239 : W := mkw 0xbedfc88bd5b76001 0xeefb7f222f56dd80 0x7fffc003fffff00f 0xe5ffff000fffffc0

def z240 : W := mkw 0x36cd800051b36001 0x0cdb36000146cd80 0x37efc00079fbf003 0x60dfbf0001e7efc0

def z241 : W := mkw 0x7edd84407db7fd85 0x0dfb761101f6dff6 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z242 : W := mkw 0x0850800004142000 0x0421420000105080 0x08e0000006380000 0x002380000018e000

def z243 : W := mkw 0x75a037747b6adf86 0x11d680ddd1edab7e 0xffe03ffc7ffffff7 0xffff80fff1ffffff

def z244 : W := mkw 0x400004447ec7dfcc 0x0100001111fb1f7f 0x400000007fc7ffc7 0xf900000001ff1fff

def z245 : W := mkw 0x0810000880000000 0x0020400022000000 0x8810003f80000018 0x06204000fe000000

def z246 : W := mkw 0xbffffbbbd1200000 0xfaffffeeef448000 0xfffffffffff8003f 0x07ffffffffffe000

def z247 : W := mkw 0x368d000051a34001 0x08da340001468d00 0x270e000061c38002 0x409c380001870e00

def z248 : W := mkw 0x8060c19100000000 0x0201830644000000 0x10e1c3c000000020 0x0043870f00000000

def z249 : W := mkw 0x0000000050024000 0x0000000001400900 0x400000007807f007 0xe100000001e01fc0

def z250 : W := mkw 0xb87bebdf8e1c36d0 0x26e1efaf7e3870db 0xf8ffffff9e3c7ffd 0xbfe3fffffe78f1ff

def z251 : W := mkw 0x0b161c2aa4c58948 0x402c5870aa931625 0x271e3c03e1c781ca 0xc89c78f00f871e07

def z252 : W := mkw 0x700b6e837002c904 0x21c02dba0dc00b24 0xb01fffc3e003802a 0x46c07fff0f800e00

def z253 : W := mkw 0x0000000402000200 0x0000000010080008 0xc800003c06000e14 0x17200000f0180038

def z254 : W := mkw 0x8b7ffbbb80000000 0xfa2dffeeee000000 0x801fffff80000038 0x02007ffffe000000

def z255 : W := mkw 0x8b367fbfa6c58b48 0xf22cd9fefe9b162d 0xef1e3fffe7c78ffe 0xdfbc78ffff9f1e3f

def z256 : W := mkw 0x03061c2626c58b48 0x400c1870989b162d 0x670e3c0067c78fc6 0xd99c38f0019f1e3f

def z257 : W := mkw 0x700b6ec378000c00 0x21c02dbb0de00030 0xf01fffc3f8000e2f 0x17c07fff0fe00038

def z258 : W := mkw 0x3cd9800055366001 0x0cf366000154d980 0x58f1c0001e3c7005 0xa563c7000078f1c0

def z259 : W := mkw 0x768f6ec379a3dd85 0x29da3dbb0de68f76 0xf71fffc3f9c7ffef 0xffdc7fff0fe71fff

def z260 : W := mkw 0xffffffbbf1600802 0xfbfffffeefc58020 0xbfffffffe1c0003a 0x06ffffffff870000

def z261 : W := mkw 0x0b1f5cafa6c7dbcc 0x602c7d72be9b1f6f 0xef1ffc3fe7c7ffde 0xffbc7ff0ff9f1fff

def z262 : W := mkw 0x81225dffaa489fd8 0x42048977fea9227f 0x80003fff80000ff8 0x1a0000fffe00003f

def z263 : W := mkw 0xbffffbbb84976001 0xfeffffeeee125d80 0xbfffffff8007f038 0xe6fffffffe001fc0

def z264 : W := mkw 0x40026ec328009d84 0x210009bb0ca00276 0xd011ffc398047fed 0xbf4047ff0e6011ff

def z265 : W := mkw 0xffffffffff7c3ed2 0xfffffffffffdf0fb 0xfffffffffffc7fff 0xbffffffffffff1ff

def z266 : W := mkw 0xf5a27ffffb680e02 0xf3d689ffffeda038 0xffe03ffffff80e3f 0x17ff80ffffffe038

def z267 : W := mkw 0x7580366079600c02 0x11d600d981e58030 0xf7003fc079c00e27 0x17dc00ff01e70038

def z268 : W := mkw 0x0b14142ca6c58b48 0x402c5050b29b162d 0x4f00003c67c78fd6 0xd93c0000f19f1e3f

def z269 : W := mkw 0x378f1c2271e3c909 0x48de3c7089c78f24 0x270e3c0061c38002 0x409c38f001870e00

def z270 : W := mkw 0xb7af7bbb80000000 0xfadebdeeee000000 0xa70e3fff80000038 0x029c38fffe000000

def z271 : W := mkw 0x8ff4d1fd8e1c36d0 0xde3fd347f63870db 0xdff1c3ff9e3c7ffd 0xbf7fc70ffe78f1ff

def z272 : W := mkw 0x8ff6993a80000000 0xda3fda64ea000000 0xaffe3c3f80000018 0x06bff8f0fe000000

def z273 : W := mkw 0x400b4cc37802dd84 0x21002d330de00b76 0x401fc003f807ffcf 0xf9007f000fe01fff

def z274 : W := mkw 0x0a5f880a8497e149 0x4c297e202a125f85 0x001fc0038007f1c8 0xe8007f000e001fc7

def z275 : W := mkw 0xb12b7bbb80000000 0xf2c4adeeee000000 0xb01fffff80000038 0x06c07ffffe000000

def z276 : W := mkw 0x0002488300009184 0x200009220c000246 0x00000003800001c8 0x080000000e000007

def z277 : W := mkw 0x0204000000810000 0x0008100000020400 0x270e000061c38002 0x409c380001870e00

def z278 : W := mkw 0x400004447b6adf86 0x0100001111edab7e 0x400000007fffffc7 0xf900000001ffffff

def z279 : W := mkw 0xbffffbbf83680202 0xfaffffeefe0da008 0xbfffffff87f80038 0x06fffffffe1fe000

def z280 : W := mkw 0x0000000000000000 0x0000000000000000 0x6f00000067c00006 0x05bc0000019f0000

def z281 : W := mkw 0x300b48835002d184 0x20c02d220d400b46 0x701fc003f807f1cf 0xedc07f000fe01fc7

def z282 : W := mkw 0xffffffffaa480e02 0xfbfffffffea92038 0xbfffffff80000e38 0x16fffffffe000038

def z283 : W := mkw 0x802041dd8e1c36d0 0x06008107763870db 0xc00003ff9e3c7ffd 0xbb00000ffe78f1ff

def z284 : W := mkw 0x0a5d800004976001 0x0c29760000125d80 0x58ffc0001e3ff005 0xe563ff000078ffc0

def z285 : W := mkw 0xfdf0f7fdfb680e02 0x13f7c3dff7eda038 0xfff1fffffff80e3f 0x17ffc7ffffffe038

def z286 : W := mkw 0x700b6ec77b6adf86 0x21c02dbb1dedab7e 0xf01fffc3ffffffef 0xffc07fff0fffffff

def z287 : W := mkw 0x0000040477f7eb49 0x0400001011dfdfad 0x400000007fffffc7 0xf900000001ffffff

def z288 : W := mkw 0x0b14102c86c50248 0x402c5040b21b1409 0x0f00003c07c00010 0x003c0000f01f0000

def z289 : W := mkw 0x3fdf9c2275f7e909 0x4cff7e7089d7dfa4 0x7ffffc007ffff007 0xe5fffff001ffffc0

def z290 : W := mkw 0x700b2e027002c904 0x21c02cb809c00b24 0xe01e3c03e0078fce 0xdf8078f00f801e3f

def z291 : W := mkw 0x087081540e1c2600 0x0421c20550387098 0xd8f1c3fc1e3c7e35 0xb763c70ff078f1f8

def z292 : W := mkw 0x3edd800055b76001 0x0cfb76000156dd80 0x271fc00061c7f002 0xe09c7f0001871fc0

def z293 : W := mkw 0x0a5d800000000000 0x0829760000000000 0x001fc00000000000 0x00007f0000000000

def z294 : W := mkw 0xffffffffffff6e03 0xfffffffffffffdb8 0xfffffffffffffe3f 0xf7fffffffffffff8

def z295 : W := mkw 0x41223f7eaa488f4a 0x510488fdfaa9223d 0x80003fff80000ff8 0x1a0000fffe00003f

def z296 : W := mkw 0xfffffffba8009d84 0xfbffffffeea00276 0xbfffffff80000ff8 0x1efffffffe00003f

def z297 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z298 : W := mkw 0x8870c199841430d0 0x0621c306661050c3 0x98f1c3ff800471f8 0xae63c70ffe0011c7

def z299 : W := mkw 0x8060c1d50a183690 0x06018307542860da 0xd8e1c3fc1e387e35 0x3763870ff078e1f8

def z300 : W := mkw 0x80004089800010d0 0x0200010226000043 0x00000003800001c8 0x080000000e000007

def z301 : W := mkw 0x7ffdb7747b680e02 0x19fff6ddd1eda038 0xfffffffc7ff80e37 0x17fffffff1ffe038

def z302 : W := mkw 0x700b6ec77e1effd4 0x25c02dbb1df87bff 0xf01fffc3fe3fffef 0xffc07fff0ff8ffff

def z303 : W := mkw 0x8b76d9ff8e1c36d0 0x462ddb67fe3870db 0xffffffff9e3c7ffd 0xbffffffffe78f1ff

def z304 : W := mkw 0x0b161c2ea2408b48 0x402c5870ba89022d 0xaf1e3c3f80000fd8 0x1ebc78f0fe00003f

def z305 : W := mkw 0x402005547b680e02 0x0100801551eda038 0xd8e003fc7ff80e37 0x1763800ff1ffe038

def z306 : W := mkw 0xfffffffbfdb7fd85 0xffffffffeff6dff6 0xffffffffffffffff 0xffffffffffffffff

def z307 : W := mkw 0x8a5dc089849770d1 0x0e29770226125dc3 0x001fc0038007f1c8 0xe8007f000e001fc7

def z308 : W := mkw 0x75a0377078000c00 0x11d680ddc1e00030 0xffe03ffc78000e37 0x17ff80fff1e00038

def z309 : W := mkw 0x0000000004976001 0x0400000000125d80 0x000000000007f000 0xe000000000001fc0

def z310 : W := mkw 0x8ff4913885b52001 0xde3fd244e216d480 0x0fe0003c07f80010 0x003f8000f01fe000

def z311 : W := mkw 0xbfffbb3a80000000 0xfafffeecea000000 0x2fee3c3c00000010 0x00bfb8f0f0000000

def z312 : W := mkw 0x778f3e227002c904 0xf9de3cf889c00b24 0x270e3c0060038002 0x409c38f001800e00

def z313 : W := mkw 0x8b74913c86dd2258 0x462dd244f21b7489 0x0fe0003c07f80010 0x003f8000f01fe000

def z314 : W := mkw 0x40022e0220008904 0x210008b808800224 0x00003c0000000000 0x000000f000000000

def z315 : W := mkw 0x0000408100001080 0x0000010204000042 0x0011c003800471c8 0xa80047000e0011c7

def z316 : W := mkw 0x400004447e1effd4 0x0500001111f87bff 0x400000007e3fffc7 0xf900000001f8ffff

def z317 : W := mkw 0x8ff4913c861c2250 0xde3fd244f2187089 0x0fe0003c06380010 0x003f8000f018e000

def z318 : W := mkw 0xffffffffffed8f4a 0xfbffffffffffb63d 0xffffffffffff8fff 0xdffffffffffffe3f

def z319 : W := mkw 0x77ad37747beb4e03 0x19deb4ddd1efad38 0xffee3ffc7ffb8e37 0x57ffb8fff1ffee38

def z320 : W := mkw 0x3fdf982a80000000 0x48ff7e60aa000000 0xbffffc3f80000018 0x06fffff0fe000000

def z321 : W := mkw 0x748b6ec37922dd84 0x21d22dbb0de48b76 0xffffffc3ffffffef 0xffffffff0fffffff

def z322 : W := mkw 0x000b48c30802d584 0x20002d230c200b56 0xd01fc3c39807ffed 0xff407f0f0e601fff

def z323 : W := mkw 0x3000000050000000 0x00c0000001400000 0x7000000078000007 0x05c0000001e00000

def z324 : W := mkw 0xbfffffbfa2400a00 0xfafffffefe890028 0xffffffffe7c00e3e 0x17ffffffff9f0038

def z325 : W := mkw 0x0a160c0224858900 0x0028583008921624 0xef1e3c03e7c78fce 0xdfbc78f00f9f1e3f

def z326 : W := mkw 0x412037747b680e02 0x110480ddd1eda038 0xc0003ffc7ff80e37 0x130000fff1ffe038

def z327 : W := mkw 0x0a5d800055b76001 0x0c2976000156dd80 0x401fc0007ffff007 0xe1007f0001ffffc0

def z328 : W := mkw 0x8a7fc9df8e1c36d0 0xee29ff277e3870db 0xd8ffc3ff9e3c7ffd 0xbf63ff0ffe78f1ff

def z329 : W := mkw 0x41227ff72a489f86 0x310489ffdca9227e 0x80003fff80000ff8 0x1a0000fffe00003f

def z330 : W := mkw 0x3edfea8355b76001 0x2cfb7faa0d56dd80 0xffffffc3fffff02f 0xe7ffffff0fffffc0

def z331 : W := mkw 0x8ff4913c83680202 0xda3fd244f20da008 0x0fe0003c07f80010 0x003f8000f01fe000

def z332 : W := mkw 0x0100102c82400248 0x40040040b2090009 0x0000003c00000010 0x00000000f0000000

def z333 : W := mkw 0x0100102402400200 0x0004004090090008 0x0f00003c07c00010 0x003c0000f01f0000

def z334 : W := mkw 0x8049c08100000000 0xaa01270204000000 0x0001c00000000000 0x0000070000000000

def z335 : W := mkw 0x3f9f1c2ef7e7cb49 0x48fe7c70bbdf9f2d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z336 : W := mkw 0x8b365dffaecd9fd8 0x422cd977febb367f 0xef1e3fffe7c78ffe 0xdfbc78ffff9f1e3f

def z337 : W := mkw 0x0b16182e86c50248 0x402c5860ba1b1409 0xaf1e3c3f87c00018 0x06bc78f0fe1f0000

def z338 : W := mkw 0xc870c5ddfe1effd4 0x0721c31777f87bff 0xd8f1c3fffe3fffff 0xff63c70ffff8ffff

def z339 : W := mkw 0x3ffdb33055b76001 0x1cfff6ccc156dd80 0xfffffffc7ffff037 0xe7fffffff1ffffc0

def z340 : W := mkw 0x75e9b7747b7a6e03 0x1dd7a6ddd1ede9b8 0xffe1fffc7ff87e37 0x37ff87fff1ffe1f8

def z341 : W := mkw 0x8972fbff8e1c36d0 0xf625cbeffe3870db 0xd8f1ffff9e3c7ffd 0xbf63c7fffe78f1ff

def z342 : W := mkw 0x3fb63f3ea6c58b48 0x50fed8fcfa9b162d 0xfffe3fffe7c78ffe 0xdffff8ffff9f1e3f

def z343 : W := mkw 0x04c0800001302001 0x0c1302000004c080 0x00e0000000380000 0x000380000000e000

def z344 : W := mkw 0x883041dd8e0c16d0 0x0220c1077638305b 0xc81003ff86040ffc 0x9f20400ffe18103f

def z345 : W := mkw 0x378f3e2220c18908 0xf8de3cf888830624 0x270e3c0061c38002 0x409c38f001870e00

def z346 : W := mkw 0x75a937747b6a4e02 0x11d6a4ddd1eda938 0xfffffffc7ffffe37 0xf7fffffff1fffff8

def z347 : W := mkw 0x01021c2ea2408b48 0x40040870ba89022d 0x80003c3f80000fd8 0x1a0000f0fe00003f

def z348 : W := mkw 0x0000004008183490 0x04000001002060d2 0x0000000018387001 0x200000000060e1c0

def z349 : W := mkw 0x400004407db7fd85 0x0500001101f6dff6 0x400000007fffffc7 0xf900000001ffffff

def z350 : W := mkw 0x8870c1dd8e1c36d0 0x0621c307763870db 0x18e1c3fc1e387031 0x2063870ff078e1c0

def z351 : W := mkw 0x7ffffff77fffff87 0x3dffffffddfffffe 0xffffffffffffffff 0xffffffffffffffff

def z352 : W := mkw 0x000b4c832002d984 0x20002d320c800b66 0xe01ffc03e007ffce 0xff807ff00f801fff

def z353 : W := mkw 0x0000000000000000 0x0000000000000000 0x601e000060078006 0xc580780001801e00

def z354 : W := mkw 0x700962c158025484 0x21c0258b05600952 0x701fc3c07807f027 0xe5c07f0f01e01fc0

def z355 : W := mkw 0x700b6ec37802dd84 0x21c02dbb0de00b76 0x300fffc07803f023 0x60c03fff01e00fc0

def z356 : W := mkw 0x8b76d9bb80000000 0x422ddb66ee000000 0xbfffffff80000038 0x06fffffffe000000

def z357 : W := mkw 0x75a037747b680e02 0x11d680ddd1eda038 0x90e03ffc18380e31 0x124380fff060e038

def z358 : W := mkw 0x0b569c2ea6d5ab48 0x442d5a70ba9b56ad 0xfffffc3fffffffdf 0xfffffff0ffffffff

def z359 : W := mkw 0xf4e0e3d159383492 0x17d3838f4564e0d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z360 : W := mkw 0x8060c1dd8a1836d0 0x06018307762860db 0x90e1c3ff98387ff9 0x3a43870ffe60e1ff

def z361 : W := mkw 0xbcf9c1dddf3e76d1 0x0ef3e707777cf9db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z362 : W := mkw 0x00020c0220008900 0x0000083008800224 0x200e3c0060038002 0x408038f001800e00

def z363 : W := mkw 0x3859800054166000 0x04e1660001505980 0x78ffc0007e3ff007 0xe5e3ff0001f8ffc0

def z364 : W := mkw 0x3fb63b3a80000000 0x50fed8ecea000000 0xbffe3fff80000038 0x06fff8fffe000000

def z365 : W := mkw 0x000000000002d184 0x0000000000000b46 0x000000000007f1c0 0xe800000000001fc7

def z366 : W := mkw 0x0000000004850000 0x0000000000121400 0x4000000067c78006 0xc1000000019f1e00

def z367 : W := mkw 0x7fb63f7efb680e02 0x51fed8fdfbeda038 0xfffe3ffffff80e3f 0x17fff8ffffffe038

def z368 : W := mkw 0x8870c1dd8e1c36d0 0x0621c307763870db 0x88e003ff86380ff8 0x1a23800ffe18e03f

def z369 : W := mkw 0x05a0113000000000 0x10168044c0000000 0x0fe0003c00000010 0x003f8000f0000000

def z370 : W := mkw 0x0206080200818108 0x4008182008020604 0x000e000000038000 0x4000380000000e00

def z371 : W := mkw 0x77a63f767be98f0a 0x51de98fdd9efa63c 0xffee3ffc7ffb8e37 0x57ffb8fff1ffee38

def z372 : W := mkw 0x3fdfba2255b76001 0xfcff7ee88956dd80 0x7ffffc007ffff007 0xe5fffff001ffffc0

def z373 : W := mkw 0x0a1f488b8487d1cc 0x60287d222e121f47 0x001fc0038007f1c8 0xe8007f000e001fc7

def z374 : W := mkw 0x8870c5ddaeddbfd8 0x0621c31776bb76ff 0xd8f1c3ffffffffff 0xff63c70fffffffff

def z375 : W := mkw 0x4000004059280402 0x010000010164a010 0x0000000018380001 0x000000000060e000

def z376 : W := mkw 0x75a037747f7c3ed2 0x15d680ddd1fdf0fb 0xffe03ffc7ffc7ff7 0xbfff80fff1fff1ff

def z377 : W := mkw 0x3edd800055b76001 0x0cfb76000156dd80 0x2fee000067fb8002 0x40bfb800019fee00

def z378 : W := mkw 0x0ed4800005b52001 0x0c3b52000016d480 0x5ff1c0001ffc7005 0xa57fc700007ff1c0

def z379 : W := mkw 0x34c9800055b76001 0x0cd326000156dd80 0x50e1c0007ffff007 0xe143870001ffffc0

def z380 : W := mkw 0xb5ebfbbb80000000 0xfad7afeeee000000 0x90e1ffff80000038 0x024387fffe000000

def z381 : W := mkw 0x0fd69c2ea7f5ab49 0x4c3f5a70ba9fd6ad 0xeffe3c3fe7ff8fde 0xdfbff8f0ff9ffe3f

def z382 : W := mkw 0x75a077f57b681e82 0x11d681dfd5eda07a 0xfff1fffffffc7fff 0xbfffc7fffffff1ff

def z383 : W := mkw 0xf87befdbf802dd84 0x23e1efbf6fe00b76 0xf8fffffff807ffff 0xffe3ffffffe01fff

def z384 : W := mkw 0x8870811c861c2250 0x0621c20472187089 0xc8f0003f863c0fdc 0x9f23c000fe18f03f

def z385 : W := mkw 0x7fb437747fed0e02 0x11fed0ddd1ffb438 0xfffe3ffc7fff8e37 0xd7fff8fff1fffe38

def z386 : W := mkw 0x0b161c2ea6c58b48 0x402c5870ba9b162d 0x801e3c3f80078fd8 0xda0078f0fe001e3f

def z387 : W := mkw 0x09121c2ea6448b48 0x40244870ba99122d 0xc8103c3f86040fdc 0x9f2040f0fe18103f

def z388 : W := mkw 0x0580102001600002 0x1016004080058000 0x0700000001c00000 0x001c000000070000

def z389 : W := mkw 0x3edf880ad5b7e149 0x4cfb7e202b56df85 0x7fffc003fffff1cf 0xedffff000fffffc7

def z390 : W := mkw 0xc1227fffaa480e02 0xf30489fffea92038 0x80003fff80000e38 0x120000fffe000038

def z391 : W := mkw 0xbffdf3b980000000 0xfafff7cee6000000 0x1fe1c3fc00000030 0x007f870ff0000000

def z392 : W := mkw 0x0000040422400a00 0x0000001010890028 0x4000000067c00e06 0x11000000019f0038

def z393 : W := mkw 0x8002488b80000000 0xe20009222e000000 0x0000000380000008 0x000000000e000000

def z394 : W := mkw 0xf870e7ddfe1c3ed0 0x07e1c39f77f870fb 0xf8f1fffffe3c7fff 0xbfe3c7fffff8f1ff

def z395 : W := mkw 0x8b367bbb80000000 0xf22cd9eeee000000 0xaf1e3fff80000038 0x06bc78fffe000000

def z396 : W := mkw 0x0002080200000000 0x0000082008000000 0xa01e3c0380000008 0x068078f00e000000

def z397 : W := mkw 0x3480000051200000 0x00d2000001448000 0x2700000061c00002 0x009c000001870000

def z398 : W := mkw 0x3edd800055b76001 0x0cfb76000156dd80 0x10ffc000183ff001 0xe043ff000060ffc0

def z399 : W := mkw 0x730f7ee378c3dd8c 0x61cc3dfb8de30f76 0xf71fffc3f9c7ffef 0xffdc7fff0fe71fff

def z400 : W := mkw 0x0102182a80000000 0x40040860aa000000 0x80003c3f80000018 0x020000f0fe000000

def z401 : W := mkw 0x002041d50a081680 0x000081075428205a 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z402 : W := mkw 0xbdf0f3b980000000 0x12f7c3cee6000000 0xbff1ffff80000038 0x06ffc7fffe000000

def z403 : W := mkw 0x000b488300000000 0x20002d220c000000 0x001fc00380000008 0x00007f000e000000

def z404 : W := mkw 0xc1227ffba8009d84 0xf30489ffeea00276 0x80003fff80000ff8 0x1a0000fffe00003f

def z405 : W := mkw 0xf4e9e3d159280402 0xbbd3a78f4564a010 0x10e1c3c018380021 0x0043870f0060e000

def z406 : W := mkw 0x0000000004858148 0x0000000000121605 0x00000000000781c0 0xc800000000001e07

def z407 : W := mkw 0x412037742a480e02 0x110480ddd0a92038 0xd8e03ffc1e380e35 0x176380fff078e038

def z408 : W := mkw 0xf069e3d1581a7494 0x27c1a78f456069d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z409 : W := mkw 0x8020419980000000 0x0200810666000000 0x800003ff80000038 0x0200000ffe000000

def z410 : W := mkw 0xbeddc089d5b770d1 0x0efb77022756ddc3 0x7fffc003fffff1cf 0xedffff000fffffc7

def z411 : W := mkw 0x8b76ddbfa6c58b48 0x422ddb76fe9b162d 0xffffffffe7c78ffe 0xdfffffffff9f1e3f

def z412 : W := mkw 0xf85beecbfc16fdd4 0x27e16fbb2ff05bf7 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z413 : W := mkw 0x0120113402480202 0x10048044d0092008 0x0000003c00000010 0x00000000f0000000

def z414 : W := mkw 0x7580362071600802 0x11d600d881c58020 0x7fe03c007ff80007 0x05ff80f001ffe000

def z415 : W := mkw 0x74c9e2c159327485 0x2dd3278b0564c9d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z416 : W := mkw 0x8850c0c98c1434d0 0x06214303263050d3 0xd011c3c398047fed 0xbf40470f0e6011ff

def z417 : W := mkw 0xfffffbfbd9280402 0xfbffffefef64a010 0xbfffffff98380039 0x06fffffffe60e000

def z418 : W := mkw 0x3580322000000000 0x10d600c880000000 0x27003c0000000000 0x009c00f000000000

def z419 : W := mkw 0xfeffefdfffbfffd5 0x2ffbffbf7ffeffff 0xffffffffffffffff 0xffffffffffffffff

def z420 : W := mkw 0x758036647b680e02 0x11d600d991eda038 0x67003c007ff80e07 0x119c00f001ffe038

def z421 : W := mkw 0x0810000c86040240 0x0020400032181009 0x0800003c06000010 0x00200000f0180000

def z422 : W := mkw 0x03061c2ea2c18b48 0x400c1870ba8b062d 0xa70e3c3fe1c38fda 0x5a9c38f0ff870e3f

def z423 : W := mkw 0x35a0333051200000 0x10d680ccc1448000 0xffe03ffc7ff80037 0x07ff80fff1ffe000

def z424 : W := mkw 0x8120113880000000 0xd2048044e2000000 0x0000003c00000010 0x00000000f0000000

def z425 : W := mkw 0x8972fbbb80000000 0xf225cbeeee000000 0x98f1ffff80000038 0x0663c7fffe000000

def z426 : W := mkw 0x75a037747fff6e03 0x15d680ddd1fffdb8 0xffe03ffc7ffffe37 0xf7ff80fff1fffff8

def z427 : W := mkw 0x4000004058025484 0x0100000101600952 0x0000000018007001 0x20000000006001c0

def z428 : W := mkw 0x0100142020400800 0x0004005080810020 0x27003c0061c00002 0x009c00f001870000

def z429 : W := mkw 0xbefdc19980000000 0x0afbf70666000000 0xbfffc3ff80000038 0x06ffff0ffe000000

def z430 : W := mkw 0x0b165cefaec59fc8 0x402c5973bebb167f 0xff1fffffffc7ffff 0xfffc7fffffff1fff

def z431 : W := mkw 0x8870c1d988001480 0x0221c30766200052 0xd8f1c3ff98047ffd 0xbf63c70ffe6011ff

def z432 : W := mkw 0x3edd800005b52001 0x0cfb76000016d480 0x3fffc00007f80000 0x04ffff00001fe000

def z433 : W := mkw 0x7000224058000400 0x01c0008901600010 0x100003c018000021 0x0040000f00600000

def z434 : W := mkw 0x000040c108001480 0x0000010304200052 0x1001c3c018007021 0x2040070f006001c0

def z435 : W := mkw 0x700b6ec37802dd84 0x21c02dbb0de00b76 0xa00e3fc3e0038fea 0x5a8038ff0f800e3f

def z436 : W := mkw 0xffffffbbf002c904 0xfbfffffeefc00b24 0xbfffffffe003803a 0x46ffffffff800e00

def z437 : W := mkw 0x0304102000c10008 0x400c104080030400 0x0700000001c00000 0x001c000000070000

def z438 : W := mkw 0x00020c0626c58b48 0x00000830189b162d 0xe01e3c03e7c78fce 0xdf8078f00f9f1e3f

def z439 : W := mkw 0xfff4b77cfb680e02 0xdbffd2ddf3eda038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z440 : W := mkw 0x0002080a80008148 0x400008202a000205 0x00000003800001c8 0x080000000e000007

def z441 : W := mkw 0xfff6fffffffdbfda 0x57ffdbfffffff6ff 0xffffffffffffffff 0xffffffffffffffff

def z442 : W := mkw 0x700b6ec77ec7dfcc 0x21c02dbb1dfb1f7f 0xf01fffc3ffc7ffef 0xffc07fff0fff1fff

def z443 : W := mkw 0x8ff6fbbb80000000 0xfa3fdbeeee000000 0x8fe03fff80000038 0x023f80fffe000000

def z444 : W := mkw 0x8a7dc1dd8e9f76d1 0x0e29f707763a7ddb 0xd8ffc3ff9e3ffffd 0xff63ff0ffe78ffff

def z445 : W := mkw 0x4b363f7eaecd8f4a 0x512cd8fdfabb363d 0xef1e3fffe7c78ffe 0xdfbc78ffff9f1e3f

def z446 : W := mkw 0x0000000000000000 0x0000000000000000 0x58e000001e380005 0x056380000078e000

def z447 : W := mkw 0xfffdf7fdffff7ed3 0x1ffff7dff7fffdfb 0xffffffffffffffff 0xffffffffffffffff

def z448 : W := mkw 0x35a0333403680202 0x10d680ccd00da008 0xbfe03ffc07f80030 0x06ff80fff01fe000

def z449 : W := mkw 0x758b7ee37962dd86 0x31d62dfb8de58b76 0xf71fffc3f9c7ffef 0xffdc7fff0fe71fff

def z450 : W := mkw 0x8ff4913c86c50248 0xda3fd244f21b1409 0x0fe0003c07c00010 0x003f8000f01f0000

def z451 : W := mkw 0x700026407802dd84 0x01c0009901e00b76 0xf0003fc07807ffe7 0xffc000ff01e01fff

def z452 : W := mkw 0x0b161c2aa0c18908 0x402c5870aa830624 0xaf1e3c3fe1c3801a 0x46bc78f0ff870e00

def z453 : W := mkw 0x3a1d000054874000 0x00e8740001521d00 0x7f1fc0007fc7f007 0xe5fc7f0001ff1fc0

def z454 : W := mkw 0x8a56c88b8495b1d8 0x46295b222e1256c7 0x001fc0038007f1c8 0xe8007f000e001fc7

def z455 : W := mkw 0x8850c089841430d0 0x06214302261050c3 0x58f1c0039e3c71cd 0xad63c7000e78f1c7

def z456 : W := mkw 0x0b14142ca6c50a48 0x402c5050b29b1429 0xef003c3c67c00e16 0x17bc00f0f19f0038

def z457 : W := mkw 0x000b08020002c104 0x20002c2008000b04 0x000e000000038000 0x4000380000000e00

def z458 : W := mkw 0x0810040ca6c58b48 0x00204010329b162d 0xc810003fe7c78fde 0xdf204000ff9f1e3f

def z459 : W := mkw 0x3edd840477f7eb49 0x0cfb761011dfdfad 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z460 : W := mkw 0x75a037742a480e02 0x11d680ddd0a92038 0xbfe03ffc00000e30 0x16ff80fff0000038

def z461 : W := mkw 0x000000440a080600 0x0000000110282018 0x400000001e380e05 0x110000000078e038

def z462 : W := mkw 0x03061c2622c18b08 0x400c1870988b062c 0xef0e3c3c67c38e16 0x57bc38f0f19f0e38

def z463 : W := mkw 0x368d000055b76001 0x0cda34000156dd80 0x670e00007ffff007 0xe19c380001ffffc0

def z464 : W := mkw 0x0049800000126001 0x0c01260000004980 0x0001c00000007000 0x20000700000001c0

def z465 : W := mkw 0xb879c1ddde1e76d0 0x06e1e707777879db 0xf8ffc3fffe3fffff 0xffe3ff0ffff8ffff

def z466 : W := mkw 0x0b14102c86c50248 0x402c5040b21b1409 0x6f1e003c67c78016 0xc5bc7800f19f1e00

def z467 : W := mkw 0x400062c108001484 0x2100018b04200052 0x000003c000000020 0x0000000f00000000

def z468 : W := mkw 0x0b161c2ea6c58b48 0x402c5870ba9b162d 0x2f0e3c3c67c38012 0x40bc38f0f19f0e00

def z469 : W := mkw 0x0684000001a10001 0x081a100000068400 0x0700000001c00000 0x001c000000070000

def z470 : W := mkw 0xbefdc199d5b76001 0x0efbf7066756dd80 0xffffc3fffffff03f 0xe7ffff0fffffffc0

def z471 : W := mkw 0x002001540e1c36d0 0x04008005503870db 0xd8e003fc1e3c7ff5 0xbf63800ff078f1ff

def z472 : W := mkw 0x7fffbf7effffef4b 0x5dfffefdfbffffbd 0xffffffffffffffff 0xffffffffffffffff

def z473 : W := mkw 0x4000264028000c00 0x0100009900a00030 0x80003fc000000e20 0x120000ff00000038

def z474 : W := mkw 0xf12b7ffbf802dd84 0xf3c4adffefe00b76 0xf01ffffff807ffff 0xffc07fffffe01fff

def z475 : W := mkw 0xbffffbbb841430d0 0xfeffffeeee1050c3 0xbfffffff800471f8 0xaefffffffe0011c7

def z476 : W := mkw 0x37af3b3200000000 0xf8debcecc8000000 0xbfee3ffc00000030 0x06ffb8fff0000000

def z477 : W := mkw 0xbcf9e39980000000 0xbaf3e78e66000000 0x98f1c3ff80000038 0x0663c70ffe000000

def z478 : W := mkw 0xfffffffbf8000c00 0xfbffffffefe00030 0xfffffffff8000e3f 0x17ffffffffe00038

def z479 : W := mkw 0x3009000055b76001 0x04c024000156dd80 0x701fc0007ffff007 0xe5c07f0001ffffc0

def z480 : W := mkw 0x885bc88b8416f1d4 0x26216f222e105bc7 0x001fc0038007f1c8 0xe8007f000e001fc7

def z481 : W := mkw 0x378f3a2251a34001 0xf8de3ce889468d00 0x270e3c0061c38002 0x409c38f001870e00

def z482 : W := mkw 0x0ed4800055b76001 0x0c3b52000156dd80 0x4fe000007ffff007 0xe13f800001ffffc0

def z483 : W := mkw 0x8060c1d108183490 0x06018307442060d2 0xd0f1c3c3983c7fed 0xbf43c70f0e60f1ff

def z484 : W := mkw 0x0000004008001480 0x0000000100200052 0x4000000018047fc5 0xb9000000006011ff

def z485 : W := mkw 0x700b6ac35802d584 0x21c02dab0d600b56 0x101fc3c39807f1e9 0xe8407f0f0e601fc7

def z486 : W := mkw 0x0000004008000400 0x0000000100200010 0xd00003c018000e25 0x1740000f00600038

def z487 : W := mkw 0x0000000c82000240 0x0000000032080009 0x8000003f80000fd8 0x1a000000fe00003f

def z488 : W := mkw 0x8970d5fdae5c3ed0 0x0625c357f6b970fb 0xfff1fffffffc7fff 0xbfffc7fffffff1ff

def z489 : W := mkw 0xfb7ffffffedfffdc 0x67edfffffffb7fff 0xffffffffffffffff 0xffffffffffffffff

def z490 : W := mkw 0x3fdd902cd7f76249 0x4cff7640b35fdd89 0x7fffc03c7ffff017 0xe5ffff00f1ffffc0

def z491 : W := mkw 0x0009000000024000 0x0000240000000900 0x001fc0000007f000 0xe0007f0000001fc0

def z492 : W := mkw 0x300b0c027002c900 0x00c02c3009c00b24 0xf01ffc03f807ffcf 0xffc07ff00fe01fff

def z493 : W := mkw 0xbfffffbba0c18908 0xfafffffeee830624 0xbfffffffe1c3803a 0x46ffffffff870e00

def z494 : W := mkw 0x0850800000000000 0x0021420000000000 0x18f1c00000000000 0x0463c70000000000

def z495 : W := mkw 0x7b1f3e2ef6c7cb4c 0x61ec7cf8bbdb1f2d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z496 : W := mkw 0x0b161c2aa0008900 0x402c5870aa800224 0xef1e3c3fe0078fde 0xdfbc78f0ff801e3f

def z497 : W := mkw 0xbffffbff8a080600 0xfaffffeffe282018 0xffffffff9e380e3d 0x17fffffffe78e038

def z498 : W := mkw 0x0100142426c58b48 0x00040050909b162d 0xef003c3c67c78fd6 0xdfbc00f0f19f1e3f

def z499 : W := mkw 0x300b6e8320008900 0x20c02dba0c800224 0xf01fffc3e0078fee 0xdfc07fff0f801e3f

def z500 : W := mkw 0x7480264079200c00 0x01d2009901e48030 0xffe03fc07ff80e27 0x17ff80ff01ffe038

def z501 : W := mkw 0x7ff4b7747ffd2e03 0x1dffd2ddd1fff4b8 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z502 : W := mkw 0x3edd80445fbf76d1 0x0cfb7601117efddb 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z503 : W := mkw 0xbfffffffaeddbfd8 0xfefffffffebb76ff 0xffffffffffffffff 0xffffffffffffffff

def z504 : W := mkw 0xbfffddffffffffd9 0x4effff77ffffffff 0xffffffffffffffff 0xffffffffffffffff

def z505 : W := mkw 0x700966c17802dd84 0x21c0259b05e00b76 0x5001c3c07807ffe7 0xf940070f01e01fff

def z506 : W := mkw 0x378f7aa300000000 0xf8de3dea8c000000 0xb71fffc380000028 0x06dc7fff0e000000

def z507 : W := mkw 0x8870815c8e1c36d0 0x0621c205723870db 0x48e0003c1e3c7fd5 0xb9238000f078f1ff

def z508 : W := mkw 0x8850c0cd8e1c36d0 0x06214303363870db 0x4011c0039e3c7fcd 0xb90047000e78f1ff

def z509 : W := mkw 0x75a27ff77b689f86 0x31d689ffddeda27e 0xffe03ffffff80fff 0x1fff80ffffffe03f

def z510 : W := mkw 0xbfdffaab80000000 0xfaff7feaae000000 0x271ffc0380000008 0x009c7ff00e000000

def z511 : W := mkw 0x75a977f57b6a5e86 0x31d6a5dfd5eda97a 0xffe1fffc7ff87e37 0x37ff87fff1ffe1f8

def z512 : W := mkw 0xbefdc1d15dbf7491 0x0efbf7074576fdd2 0x7fffc3c07ffff027 0xe5ffff0f01ffffc0

def z513 : W := mkw 0x8020639100000000 0xb200818e44000000 0x000003c000000020 0x0000000f00000000

def z514 : W := mkw 0x3489000051224001 0x08d2240001448900 0x0000000000000000 0x0000000000000000

def z515 : W := mkw 0x0000040020000800 0x0000001000800020 0xe0003c0060000e06 0x178000f001800038

def z516 : W := mkw 0x700b6ac358025484 0x21c02dab0d600952 0xb01fffc398007029 0x26c07fff0e6001c0

def z517 : W := mkw 0x0ed4800000000000 0x083b520000000000 0x0fe0000000000000 0x003f800000000000

def z518 : W := mkw 0x0000000004142000 0x0400000000105080 0x400000001e3c7005 0xa10000000078f1c0

def z519 : W := mkw 0xba5fea8b80000000 0xeae97faa2e000000 0xb01fffc380000028 0x06c07fff0e000000

def z520 : W := mkw 0x3480000051200000 0x00d2000001448000 0x10e0000018380001 0x004380000060e000

def z521 : W := mkw 0x45a015747b680e02 0x11168055d1eda038 0x4fe0003c7ff80e17 0x113f8000f1ffe038

def z522 : W := mkw 0xbefde39155b76001 0xbefbf78e4556dd80 0x7fffc3c07ffff027 0xe5ffff0f01ffffc0

def z523 : W := mkw 0x75a033745b680602 0x11d680cdd16da018 0x1fe003fc1ff80031 0x007f800ff07fe000

def z524 : W := mkw 0xfffffffffb6adf86 0xfbffffffffedab7e 0xffffffffffffffff 0xffffffffffffffff

def z525 : W := mkw 0x8040c08100103090 0x06010302040040c2 0x0001c00000007000 0x20000700000001c0

def z526 : W := mkw 0xc0226fdfaa089fd4 0x230089bf7ea8227f 0x80003fff80000ff8 0x1a0000fffe00003f

def z527 : W := mkw 0x8ff4d1b980000000 0xda3fd346e6000000 0x9ff1c3ff80000038 0x067fc70ffe000000

def z528 : W := mkw 0x01021c2ea2408b48 0x40040870ba89022d 0xef003c3fe7c00fde 0x1fbc00f0ff9f003f

def z529 : W := mkw 0xf5a077fdfb681ed2 0x13d681dff7eda07b 0xffe03ffffff80fff 0x1fff80ffffffe03f

def z530 : W := mkw 0x0a14000004850000 0x0028500000121400 0x0f00000007c00000 0x003c0000001f0000

def z531 : W := mkw 0x0a14000884850048 0x4028500022121401 0x0000000000000000 0x0000000000000000

def z532 : W := mkw 0xbffffbbf86c50248 0xfaffffeefe1b1409 0xbfffffff87c00038 0x06fffffffe1f0000

def z533 : W := mkw 0x7009264078024c00 0x01c0249901e00930 0xf01fffc07807fe27 0xf7c07fff01e01ff8

def z534 : W := mkw 0x785beec37c16fd84 0x25e16fbb0df05bf6 0xf8ffffc3fe3fffef 0xffe3ffff0ff8ffff

def z535 : W := mkw 0x0b16182a84850000 0x402c5860aa121400 0xef1e3c3fe7c7801e 0xc7bc78f0ff9f1e00

def z536 : W := mkw 0x00026a8300000000 0x200009aa0c000000 0x80003fc380000028 0x020000ff0e000000

def z537 : W := mkw 0x74a0235059280402 0x11d2808d4164a010 0x7fe003c07ff80027 0x05ff800f01ffe000

def z538 : W := mkw 0x410014647b680e02 0x0104005191eda038 0xef003c3c7ff80e17 0x17bc00f0f1ffe038

def z539 : W := mkw 0x8870811c861c2250 0x0621c20472187089 0x58f1c03c1e3c7015 0xa563c700f078f1c0

def z540 : W := mkw 0x020f080200000000 0xe8083c2008000000 0x000e000000000000 0x0000380000000000

def z541 : W := mkw 0x8870c1d98c1c34d0 0x0621c307663070d3 0x10f1c3c3983c71e9 0xa843c70f0e60f1c7

def z542 : W := mkw 0x3efd81545fbf6601 0x0cfbf605517efd98 0xffffc3fc7ffffe37 0xf7ffff0ff1fffff8

def z543 : W := mkw 0x7580362473600a02 0x11d600d891cd8028 0xef003c3c67c00e16 0x17bc00f0f19f0038

def z544 : W := mkw 0x7009220050024004 0x21c0248801400900 0x0000000000000000 0x0000000000000000

def z545 : W := mkw 0x712037747a480e02 0x11c480ddd1e92038 0xf0003ffc78000e37 0x17c000fff1e00038

def z546 : W := mkw 0x7b163e6efec58f48 0x41ec58f9bbfb163d 0xff1e3fffffc78fff 0xdffc78ffffff1e3f

def z547 : W := mkw 0xfcf0e3dddf3c36d2 0x17f3c38f777cf0db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z548 : W := mkw 0x7480220051200002 0x11d2008801448000 0x0000000000000000 0x0000000000000000

def z549 : W := mkw 0xc12077fdaa481ed2 0x130481dff6a9207b 0x80003fff80000ff8 0x1a0000fffe00003f

def z550 : W := mkw 0x0b16182e86040240 0x402c5860ba181009 0xef1e3c3f86040fdc 0x9fbc78f0fe18103f

def z551 : W := mkw 0x778d362071e34803 0x19de34d881c78d20 0x270e3c0061c38002 0x409c38f001870e00

def z552 : W := mkw 0x40026ec37802dd84 0x210009bb0de00b76 0xc0003fc3f807ffef 0xfb0000ff0fe01fff

def z553 : W := mkw 0x0009408100025084 0x2000250204000942 0x0001c00000007000 0x20000700000001c0

def z554 : W := mkw 0xb7effbb300000000 0xfadfbfeecc000000 0x37efffc000000020 0x00dfbfff00000000

def z555 : W := mkw 0x3fdfba2200000000 0xf8ff7ee888000000 0x3ffffc0000000000 0x04fffff000000000

def z556 : W := mkw 0x8b5fdcafa6c58b48 0xea2d7f72be9b162d 0xef1ffc3fe7c78fde 0xdfbc7ff0ff9f1e3f

def z557 : W := mkw 0xbfffffbba0008900 0xfafffffeee800224 0xffffffffe0078ffe 0xdfffffffff801e3f

def z558 : W := mkw 0x8b769d3ea6ddab58 0x462dda74fa9b76ad 0xeffe3c3fe7ff8fde 0xdfbff8f0ff9ffe3f

def z559 : W := mkw 0x712b7ff77a4adf86 0x31c4adffdde92b7e 0xf01ffffff807ffff 0xffc07fffffe01fff

def z560 : W := mkw 0x700b2e427802dd84 0x21c02cb909e00b76 0x600e3c007807ffc7 0xf98038f001e01fff

def z561 : W := mkw 0x0850800004142000 0x0421420000105080 0x0011c00000047000 0xa0004700000011c0

def z562 : W := mkw 0x8870c1dd8a0816d0 0x0221c3077628205b 0x98f1c3ff80000ff8 0x1e63c70ffe00003f

def z563 : W := mkw 0x3edfc88355b7f185 0x2cfb7f220d56dfc6 0x7fffc003fffff1cf 0xedffff000fffffc7

def z564 : W := mkw 0x8870815c8e1c2650 0x0621c20572387099 0xd8e003fc1e380e35 0x1763800ff078e038

def z565 : W := mkw 0x3edd800050024000 0x08fb760001400900 0x7fffc0007807f007 0xe5ffff0001e01fc0

def z566 : W := mkw 0x7b1f7eebf802dd84 0x61ec7dfbafe00b76 0xff1ffffff807ffff 0xfffc7fffffe01fff

def z567 : W := mkw 0x7a5feec37c97fd85 0x2de97fbb0df25ff6 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z568 : W := mkw 0x35a0113453680202 0x10d68044d14da008 0x7fe0003c7ff80017 0x05ff8000f1ffe000

def z569 : W := mkw 0x0a16080a84858148 0x402858202a121605 0x6f1e0003e7c781ce 0xcdbc78000f9f1e07

def z570 : W := mkw 0x0000000051a34001 0x0000000001468d00 0x0000000061c38002 0x4000000001870e00

def z571 : W := mkw 0x81227bff8a0816d0 0xf20489effe28205b 0x80003fff80000ff8 0x1a0000fffe00003f

def z572 : W := mkw 0x0850800c86142240 0x0421420032185089 0xd8f1c03f9e3c7fdd 0xbf63c700fe78f1ff

def z573 : W := mkw 0x0100142422400a00 0x0004005090890028 0x80003c3c00000e10 0x120000f0f0000038

def z574 : W := mkw 0x8ef4c1dd8fbd36d1 0x0e3bd307763ef4db 0xdff1c3ff9ffc7ffd 0xbf7fc70ffe7ff1ff

def z575 : W := mkw 0x0fb61d3ea7ed8b4a 0x503ed874fa9fb62d 0xeffe3c3fe7ff8fde 0xdfbff8f0ff9ffe3f

def z576 : W := mkw 0x0830015c8e0c0640 0x0020c00572383019 0xd8f003ff9e3c0ffd 0x9f63c00ffe78f03f

def z577 : W := mkw 0x0ff4913407fd2203 0x1c3fd244d01ff488 0x0fe0003c07f80010 0x003f8000f01fe000

def z578 : W := mkw 0x400004447fff6e03 0x0500001111fffdb8 0x400000007ffffe07 0xf100000001fffff8

def z579 : W := mkw 0x8870c1dd8a080600 0x0221c30776282018 0xd8f1c3ff9e380e3d 0x1763c70ffe78e038

def z580 : W := mkw 0xf06befd3781afd94 0x27c1afbf4de06bf6 0xf0ffffc3f83fffef 0xffc3ffff0fe0ffff

def z581 : W := mkw 0x778f7ee37802dd84 0xf9de3dfb8de00b76 0xf71fffc3f807ffef 0xffdc7fff0fe01fff

def z582 : W := mkw 0x34c9800000000000 0x08d3260000000000 0x10e1c00000000000 0x0043870000000000

def z583 : W := mkw 0x8fffd9bb80000000 0xfa3fff66ee000000 0x0fffc03f80000018 0x003fff00fe000000

def z584 : W := mkw 0x8870c19d86040240 0x0221c30676181009 0xd8f1c3ff86040ffc 0x9f63c70ffe18103f

def z585 : W := mkw 0x34c9800051326001 0x0cd326000144c980 0x70ffc000783ff007 0xe5c3ff0001e0ffc0

def z586 : W := mkw 0x0a5d800004976001 0x0c29760000125d80 0x6f1fc00067c7f006 0xe5bc7f00019f1fc0

def z587 : W := mkw 0xbff4b33880000000 0xdaffd2cce2000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z588 : W := mkw 0xbcf0c1dddf3c36d0 0x06f3c307777cf0db 0xfff1c3fffffc7fff 0xbfffc70ffffff1ff

def z589 : W := mkw 0x8a7fc99b80000000 0xea29ff266e000000 0x98ffc3ff80000038 0x0663ff0ffe000000

def z590 : W := mkw 0x3489220000000000 0xb8d2248800000000 0x0000000000000000 0x0000000000000000

def z591 : W := mkw 0x000040c50e1c36d0 0x04000103143870db 0xd011c3c39e3c7fed 0xbf40470f0e78f1ff

def z592 : W := mkw 0xbffffbbf86040240 0xfaffffeefe181009 0xffffffff86040ffc 0x9ffffffffe18103f

def z593 : W := mkw 0x3edd800051a34001 0x08fb760001468d00 0x3fffc00061c38002 0x44ffff0001870e00

def z594 : W := mkw 0xf879e3ddde1e76d4 0x27e1e78f777879db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z595 : W := mkw 0x77863e2271e1890a 0x51de18f889c78624 0x270e3c0061c38002 0x409c38f001870e00

def z596 : W := mkw 0xbffffbfb88183490 0xfeffffefee2060d2 0xbfffffff98387039 0x26fffffffe60e1c0

def z597 : W := mkw 0x0000000000000000 0x0000000000000000 0x5011c00018047005 0xa5404700006011c0

def z598 : W := mkw 0x0b161c2ef7f7eb49 0x442c5870bbdfdfad 0xef1e3c3fffffffdf 0xffbc78f0ffffffff

def z599 : W := mkw 0xbefd811cd7bf6251 0x0efbf604735efd89 0x7fffc03c7ffff017 0xe5ffff00f1ffffc0

def z600 : W := mkw 0x8ff69d3ea6c58b48 0xda3fda74fa9b162d 0xeffe3c3fe7c78fde 0xdfbff8f0ff9f1e3f

def z601 : W := mkw 0x300b2a0200000000 0x20c02ca808000000 0x200e3c0000000000 0x008038f000000000

def z602 : W := mkw 0x0480000001200000 0x0012000000048000 0x0fe0000007f80000 0x003f8000001fe000

def z603 : W := mkw 0xfffffffffe1effd4 0xfffffffffff87bff 0xfffffffffe3fffff 0xfffffffffff8ffff

def z604 : W := mkw 0x3fdf982ad5b76001 0x4cff7e60ab56dd80 0xfffffc3ffffff01f 0xe7fffff0ffffffc0

def z605 : W := mkw 0x75ab7ff37802dd84 0x31d6adffcde00b76 0xfffffffff807ffff 0xffffffffffe01fff

def z606 : W := mkw 0x0a14000c86850240 0x00285000321a1409 0xef1e003fe7c78fde 0xdfbc7800ff9f1e3f

def z607 : W := mkw 0x01021c2ea6c58b48 0x40040870ba9b162d 0xc0003c3fe7c78fde 0xdb0000f0ff9f1e3f

def z608 : W := mkw 0x3cd0800055342000 0x04f342000154d080 0x7ff1c0007ffc7007 0xa5ffc70001fff1c0

def z609 : W := mkw 0x3009000050024000 0x00c0240001400900 0x200e000060038002 0x4080380001800e00

def z610 : W := mkw 0x300b6ac308001480 0x20c02dab0c200052 0xf01fffc398047fed 0xbfc07fff0e6011ff

def z611 : W := mkw 0x700b2e427802cd04 0x21c02cb909e00b34 0xf00e3fc078038e27 0x57c038ff01e00e38

def z612 : W := mkw 0x75a0373071600802 0x11d680dcc1c58020 0xbfe03ffc61c00032 0x06ff80fff1870000

def z613 : W := mkw 0x3f9f3e2ea6c58b48 0xf8fe7cf8ba9b162d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z614 : W := mkw 0x75a23f7efb688f4a 0x51d688fdfbeda23d 0xffe03ffffff80fff 0x1fff80ffffffe03f

def z615 : W := mkw 0x768f2e0271a3c905 0x29da3cb809c68f24 0x270e3c0061c38002 0x409c38f001870e00

def z616 : W := mkw 0x8df0d1fd8f7c36d2 0x1637c347f63df0db 0xdff1c3ff9ffc7ffd 0xbf7fc70ffe7ff1ff

def z617 : W := mkw 0x8a54800880000000 0xca29520022000000 0x0000000000000000 0x0000000000000000

def z618 : W := mkw 0xc870c5ddff7c3ed2 0x0721c31777fdf0fb 0xd8f1c3fffffc7fff 0xbf63c70ffffff1ff

def z619 : W := mkw 0xb4ebeb9300000000 0xbad3afae4c000000 0xb0ffffc380000028 0x06c3ffff0e000000

def z620 : W := mkw 0x300940c158025480 0x00c0250305600952 0xf01fc3c3f807ffef 0xffc07f0f0fe01fff

def z621 : W := mkw 0x400004007002c904 0x0100001001c00b24 0x0000000060038002 0x4000000001800e00

def z622 : W := mkw 0x8870811880000000 0x0221c20462000000 0x08e0003c00000010 0x00238000f0000000

def z623 : W := mkw 0x8972ddffae5cbfd8 0x4625cb77feb972ff 0xd8f1ffff9e3c7ffd 0xbf63c7fffe78f1ff

def z624 : W := mkw 0x7fbf7fffffefdfce 0x71fefdffffffbf7f 0xffffffffffffffff 0xffffffffffffffff

def z625 : W := mkw 0x3b1f1c2ef6c7cb48 0x40ec7c70bbdb1f2d 0xff1ffc3fffc7ffdf 0xfffc7ff0ffff1fff

def z626 : W := mkw 0x3b1f7eafa6c58b48 0x60ec7dfabe9b162d 0xff1fffffe7c78ffe 0xdffc7fffff9f1e3f

def z627 : W := mkw 0x8872cddfae1cbfd0 0x0621cb377eb872ff 0xf8fffffffe3fffff 0xffe3fffffff8ffff

def z628 : W := mkw 0x802041dd8a0816d0 0x020081077628205b 0xd011c3ff98047ffd 0xbf40470ffe6011ff

def z629 : W := mkw 0x7db0377cff6c0e42 0x11f6c0ddf3fdb039 0xfff03ffffffc0fff 0x9fffc0fffffff03f

def z630 : W := mkw 0x3f9f3a2a80000000 0xf8fe7ce8aa000000 0xaf1e3c3f80000018 0x06bc78f0fe000000

def z631 : W := mkw 0x0850800055b76001 0x042142000156dd80 0x58f1c0007ffff007 0xe563c70001ffffc0

def z632 : W := mkw 0x802041d108081490 0x0200810744202052 0x000003c000000020 0x0000000f00000000

def z633 : W := mkw 0x75a037747fed8f4a 0x11d680ddd1ffb63d 0xffe03ffc7fff8ff7 0xdfff80fff1fffe3f

def z634 : W := mkw 0x3480000055b76001 0x04d200000156dd80 0x7fe000007ffff007 0xe5ff800001ffffc0

def z635 : W := mkw 0xbefde39100000000 0xbafbf78e44000000 0x3fffc3c000000020 0x04ffff0f00000000

def z636 : W := mkw 0xb4e9c1d1593a7491 0x0ed3a7074564e9d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z637 : W := mkw 0x34a001545b280600 0x00d28005516ca018 0xffe003fc7ff80e37 0x17ff800ff1ffe038

def z638 : W := mkw 0x368d000000000000 0x08da340000000000 0x270e000000000000 0x009c380000000000

def z639 : W := mkw 0x4020235008080402 0x1100808d40202010 0x000003c000000020 0x0000000f00000000

def z640 : W := mkw 0x0b5f9c2ea6d7eb49 0x4c2d7e70ba9b5fad 0xef1ffc3fe7c7ffde 0xffbc7ff0ff9f1fff

def z641 : W := mkw 0x700b6ec37802dd84 0x21c02dbb0de00b76 0x9001ffc398007fe9 0x3a4007ff0e6001ff

def z642 : W := mkw 0x700962c158025484 0x21c0258b05600952 0xd011c3c398047fed 0xbf40470f0e6011ff

def z643 : W := mkw 0x8a5fc88b84858148 0xea297f222e121605 0x001fc003800781c8 0xc8007f000e001e07

def z644 : W := mkw 0xb4e9e39151326001 0xbed3a78e4544c980 0x10e1c3c018387021 0x2043870f0060e1c0

def z645 : W := mkw 0x0edd800005b76001 0x0c3b76000016dd80 0x0fffc00007fff000 0xe03fff00001fffc0

def z646 : W := mkw 0x3f961c2ef7e58b48 0x40fe5870bbdf962d 0xfffe3c3fffff8fdf 0xdffff8f0fffffe3f

def z647 : W := mkw 0x0000000005b52001 0x040000000016d480 0x0000000007f80000 0x00000000001fe000

def z648 : W := mkw 0x020d000000834001 0x0808340000020d00 0x000e000000038000 0x4000380000000e00

def z649 : W := mkw 0x40026ec328009d84 0x210009bb0ca00276 0xe01e3fc3e0078fee 0xdf8078ff0f801e3f

def z650 : W := mkw 0x730f3e2270c3c90c 0x61cc3cf889c30f24 0x270e3c0061c38002 0x409c38f001870e00

def z651 : W := mkw 0x3fdd942477f76a01 0x0cff765091dfdda8 0xfffffc3c7ffffe17 0xf7fffff0f1fffff8

def z652 : W := mkw 0x000040c108001480 0x0000010304200052 0x800003c380000fe8 0x1a00000f0e00003f

def z653 : W := mkw 0x75a0377079680c02 0x11d680ddc1e5a030 0x37e03fc079f80023 0x00df80ff01e7e000

def z654 : W := mkw 0x3009000000000000 0x00c0240000000000 0x301fc00000000000 0x04c07f0000000000

def z655 : W := mkw 0x002001540a080600 0x0000800550282018 0x800003fc00000e30 0x1200000ff0000038

def z656 : W := mkw 0x368d000051a34001 0x08da340001468d00 0x771fc00079c7f007 0xe5dc7f0001e71fc0

def z657 : W := mkw 0x8df0913c877c2252 0x1637c244f21df089 0x0fe0003c07f80010 0x003f8000f01fe000

def z658 : W := mkw 0xb4e9e3d108183490 0xbed3a78f442060d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z659 : W := mkw 0x0fd4902c87f52249 0x4c3f5240b21fd489 0x0fe0003c07f80010 0x003f8000f01fe000

def z660 : W := mkw 0x7fdffeeffff7ffcd 0x6dff7ffbbfffdfff 0xffffffffffffffff 0xffffffffffffffff

def z661 : W := mkw 0x0002080200008100 0x0000082008000204 0x001e0003800781c8 0xc80078000e001e07

def z662 : W := mkw 0x0810004c8e1c36d0 0x04204001323870db 0xc810003f9e3c7fdd 0xbf204000fe78f1ff

def z663 : W := mkw 0x8060811000182010 0x0601820440006080 0x00e0000000380000 0x000380000000e000

def z664 : W := mkw 0x3edfea8300000000 0x28fb7faa0c000000 0xbfffffc380000028 0x06ffffff0e000000

def z665 : W := mkw 0x000000440a0816d0 0x000000011028205b 0x0000000000000fc0 0x180000000000003f

def z666 : W := mkw 0x8870c1dddfbf76d1 0x0621c307777efddb 0xd8f1c3ffffffffff 0xff63c70fffffffff

def z667 : W := mkw 0x0a14000000000000 0x0028500000000000 0x2f1e000000000000 0x04bc780000000000

def z668 : W := mkw 0x01021c2220408908 0x4004087088810224 0x00003c0000000000 0x000000f000000000

def z669 : W := mkw 0x4000040071600802 0x0100001001c58020 0x0000000061c00002 0x0000000001870000

def z670 : W := mkw 0xf4e9e3d158025484 0xbbd3a78f45600952 0x10e1c3c018007021 0x2043870f006001c0

def z671 : W := mkw 0x781b6ecffe06dfc4 0x21e06dbb3ff81b7f 0xf81ffffffe07ffff 0xffe07ffffff81fff

def z672 : W := mkw 0x0b14142426c50a00 0x002c5050909b1428 0xef1e3c3c67c78e16 0xd7bc78f0f19f1e38

def z673 : W := mkw 0x3ffd913457ff6203 0x1cfff644d15ffd88 0x7fffc03c7ffff017 0xe5ffff00f1ffffc0

def z674 : W := mkw 0x0b14102880000000 0x402c5040a2000000 0x0f00003c00000010 0x003c0000f0000000

def z675 : W := mkw 0x700966c178025c84 0x21c0259b05e00972 0xf001ffc078007e27 0x37c007ff01e001f8

def z676 : W := mkw 0x08120c0ea6048b40 0x002048303a98122d 0xe81e3c3fe6078fde 0xdfa078f0ff981e3f

def z677 : W := mkw 0x4000044028009d84 0x0100001100a00276 0x0000000000000fc0 0x180000000000003f

def z678 : W := mkw 0xf02b6fdffa0adfd4 0x23c0adbf7fe82b7f 0xf01ffffff807ffff 0xffc07fffffe01fff

def z679 : W := mkw 0x802041dd8a0816d0 0x020081077628205b 0xd8e003ff9e380ffd 0x1f63800ffe78e03f

def z680 : W := mkw 0x0a16080e86858348 0x402858203a1a160d 0xc81e003f86078fdc 0xdf207800fe181e3f

def z681 : W := mkw 0x77af3f767b680e02 0xf9debcfdd9eda038 0xffee3ffc7ff80e37 0x17ffb8fff1ffe038

def z682 : W := mkw 0xbfffffbfa2408b48 0xfafffffefe89022d 0xbfffffff80000ff8 0x1efffffffe00003f

def z683 : W := mkw 0x0000000051326001 0x040000000144c980 0x0000000018387001 0x200000000060e1c0

def z684 : W := mkw 0x0000000403680202 0x00000000100da008 0x0000000007f80000 0x00000000001fe000

def z685 : W := mkw 0x3edd800055b76001 0x0cfb76000156dd80 0x1fe1c0001ff87001 0x207f8700007fe1c0

def z686 : W := mkw 0x8870c1d988183490 0x0621c307662060d2 0x98f1c3ff98387039 0x2663c70ffe60e1c0

def z687 : W := mkw 0x4b167eefaec59fcc 0x612c59fbbebb167f 0xef1e3fffe7c78ffe 0xdfbc78ffff9f1e3f

def z688 : W := mkw 0x00000004061c2250 0x0400000010187089 0x0000000006380000 0x000000000018e000

def z689 : W := mkw 0x3ed4800055b52001 0x0cfb52000156d480 0x7fe000007ff80007 0x05ff800001ffe000

def z690 : W := mkw 0x3eddc0c15db77481 0x0cfb77030576ddd2 0xffffc3c3ffffffef 0xffffff0f0fffffff

def z691 : W := mkw 0x700066c178001c80 0x01c0019b05e00072 0xf011ffc3f8047fef 0xbfc047ff0fe011ff

def z692 : W := mkw 0x0a14040426c58b48 0x00285010109b162d 0x6f1e000067c78fc6 0xddbc7800019f1e3f

def z693 : W := mkw 0x35a0373422400a00 0x10d680dcd0890028 0xffe03ffc67c00e36 0x17ff80fff19f0038

def z694 : W := mkw 0xbffd913880000000 0xdafff644e2000000 0x3fffc03c00000010 0x04ffff00f0000000

def z695 : W := mkw 0x0784102000000000 0xd81e104080000000 0x0700000000000000 0x001c000000000000

def z696 : W := mkw 0x0b161c2ea2400a00 0x402c5870ba890028 0xef1e3c3fe7c00e1e 0x17bc78f0ff9f0038

def z697 : W := mkw 0x3edd800051200000 0x08fb760001448000 0x7fffc0007ff80007 0x05ffff0001ffe000

def z698 : W := mkw 0x41027eefaa409fcc 0x610409fbbea9027f 0x80003fff80000ff8 0x1a0000fffe00003f

def z699 : W := mkw 0x34c9800051326001 0x0cd326000144c980 0x7fe1c0007ff87007 0x25ff870001ffe1c0

def z700 : W := mkw 0x3edf8c0275b7e901 0x0cfb7e3009d6dfa4 0xfffffc03ffffffcf 0xfffffff00fffffff

def z701 : W := mkw 0x75ab7ff77b680e02 0x31d6adffddeda038 0xfffffffffff80e3f 0x17ffffffffffe038

def z702 : W := mkw 0x8b56dcafa6d5bbd8 0x462d5b72be9b56ef 0xef1ffc3fe7c7ffde 0xffbc7ff0ff9f1fff

def z703 : W := mkw 0x0a54800004952001 0x0c29520000125480 0x0000000000000000 0x0000000000000000

def z704 : W := mkw 0x75a0337059280402 0x11d680cdc164a010 0xbfe03ffc18380031 0x06ff80fff060e000

def z705 : W := mkw 0x0a5fc8830497f185 0x2c297f220c125fc6 0x001fc0038007f1c8 0xe8007f000e001fc7

def z706 : W := mkw 0x00000000041430d0 0x04000000001050c3 0x00000000000471c0 0xa8000000000011c7

def z707 : W := mkw 0x400004442a488f4a 0x0100001110a9223d 0x0000000000000fc0 0x180000000000003f

def z708 : W := mkw 0x75a937747b6a4e02 0x11d6a4ddd1eda938 0xffee3ffc7ffb8e37 0x57ffb8fff1ffee38

def z709 : W := mkw 0x4b7db7742edf6e03 0x1d2df6ddd0bb7db8 0x801ffffc0007fe30 0xf2007ffff0001ff8

def z710 : W := mkw 0x700b6ec3792add86 0x21c02dbb0de4ab76 0xf01fffc3f83fffef 0xffc07fff0fe0ffff

def z711 : W := mkw 0x400004447fed0e02 0x0100001111ffb438 0x400000007fff8e07 0xd100000001fffe38

def z712 : W := mkw 0x35cb9c2ef372eb49 0x4cd72e70bbcdcbad 0x90e1fc3f98387fd9 0x3a4387f0fe60e1ff

def z713 : W := mkw 0xbffffbbb84850048 0xfaffffeeee121401 0xbfffffff80000038 0x06fffffffe000000

def z714 : W := mkw 0x8a5fc88b84952001 0xee297f222e125480 0x001fc00380000008 0x00007f000e000000

def z715 : W := mkw 0x87a67bbb80000000 0xfa1e99eeee000000 0x87003fff80000038 0x021c00fffe000000

def z716 : W := mkw 0xc1227fffaa489fdc 0x630489fffea9227f 0x80003fff80000ff8 0x1a0000fffe00003f

def z717 : W := mkw 0xbffffbbbd5b7e149 0xfeffffeeef56df85 0xfffffffffffff1ff 0xefffffffffffffc7

def z718 : W := mkw 0x400004447a4adf86 0x0100001111e92b7e 0x400000007807ffc7 0xf900000001e01fff

def z719 : W := mkw 0x400004442a489f86 0x0100001110a9227e 0x0000000000000fc0 0x180000000000003f

def z720 : W := mkw 0x37a4333000000000 0xd8de90ccc0000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z721 : W := mkw 0x300b6e832002d984 0x20c02dba0c800b66 0xf01fffc3e007ffee 0xffc07fff0f801fff

def z722 : W := mkw 0x75a037747b680e02 0x11d680ddd1eda038 0xfff1fffc7ffc7e37 0xb7ffc7fff1fff1f8

def z723 : W := mkw 0xb5e9f3b100000000 0xbad7a7cec4000000 0x90e1fffc00000030 0x024387fff0000000

def z724 : W := mkw 0x8a74c1dd8e9d36d0 0x0629d307763a74db 0xdff1c3ff9ffc7ffd 0xbf7fc70ffe7ff1ff

def z725 : W := mkw 0x3fffbb3a80000000 0x58fffeecea000000 0xbfffffff80000038 0x06fffffffe000000

def z726 : W := mkw 0x8970f3b980000000 0x1225c3cee6000000 0x98f1ffff80000038 0x0663c7fffe000000

def z727 : W := mkw 0x75a037747b681ed2 0x11d680ddd1eda07b 0xffe03ffc7ff80ff7 0x1fff80fff1ffe03f

def z728 : W := mkw 0xfdd0f6a9f57438d2 0x17f743daa7d5d0e3 0x2711fc03e1c471ca 0xa89c47f00f8711c7

def z729 : W := mkw 0x8b367bbb80000000 0xf22cd9eeee000000 0x8f003fff80000038 0x023c00fffe000000

def z730 : W := mkw 0x400004442a481ed2 0x0100001110a9207b 0x0000000000000fc0 0x180000000000003f

def z731 : W := mkw 0x0b161c2aa4858900 0x402c5870aa921624 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z732 : W := mkw 0xbffffbbb84976001 0xfeffffeeee125d80 0xffffffff9e3ff03d 0xe7fffffffe78ffc0

def z733 : W := mkw 0x8ff6fbbb85b52001 0xfe3fdbeeee16d480 0x8fe03fff87f80038 0x023f80fffe1fe000

def z734 : W := mkw 0x3489000055b76001 0x04d224000156dd80 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z735 : W := mkw 0xb5ebfbbbd1326001 0xfed7afeeef44c980 0x90e1ffff98387039 0x224387fffe60e1c0

def z736 : W := mkw 0x000004442e5cbfd8 0x0400001110b972ff 0x400000001e3c7fc5 0xb90000000078f1ff

def z737 : W := mkw 0xbffffbbb80818108 0xfaffffeeee020604 0xbfffffff80038038 0x46fffffffe000e00

def z738 : W := mkw 0x75a037747b680e02 0x11d680ddd1eda038 0xafe03ffc67f80e32 0x12bf80fff19fe038

def z739 : W := mkw 0x35a0333000000000 0x10d680ccc0000000 0xa7003ffc00000030 0x029c00fff0000000

def z740 : W := mkw 0x01223b3200000000 0xf00488ecc8000000 0x80003ffc00000030 0x020000fff0000000

def z741 : W := mkw 0xbffffbbbd0000000 0xfaffffeeef400000 0xfffffffff800003f 0x07ffffffffe00000

def z742 : W := mkw 0x05ab59b7036ad386 0x3016ad66dc0dab4e 0x0fffc03f87fff1d8 0xe83fff00fe1fffc7

def z743 : W := mkw 0x8972fbbb80000000 0xf225cbeeee000000 0x88e03fff80000038 0x022380fffe000000

def z744 : W := mkw 0x3fdffaab80000000 0x68ff7feaae000000 0xbfffffff80000038 0x06fffffffe000000

def z745 : W := mkw 0x35a9333000000000 0x10d6a4ccc0000000 0xbffffffc00000030 0x06fffffff0000000

def z746 : W := mkw 0x400004442ecd8f4a 0x0100001110bb363d 0x4000000067c78fc6 0xd9000000019f1e3f

def z747 : W := mkw 0x01227bb300000000 0x300489eecc000000 0x80003fff80000038 0x020000fffe000000

def z748 : W := mkw 0x785984447e1effd4 0x05e1661111f87bff 0x78ffc0007e3fffc7 0xfde3ff0001f8ffff

def z749 : W := mkw 0x400004447fed0e4a 0x0100001111ffb439 0x400000007ff80e07 0x1100000001ffe038

def z750 : W := mkw 0x812259bb80000000 0x42048966ee000000 0x80003fff80000038 0x020000fffe000000

def z751 : W := mkw 0xbff6fbbb80000000 0xfaffdbeeee000000 0xbfe03fff80000038 0x06ff80fffe000000

def z752 : W := mkw 0x300b6ac30802d584 0x20c02dab0c200b56 0xf01fffc39807ffed 0xffc07fff0e601fff

def z753 : W := mkw 0x0a5d800004976001 0x0c29760000125d80 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z754 : W := mkw 0x3edd8008d5b76001 0x0cfb76002356dd80 0xffffc03ffffff01f 0xe7ffff00ffffffc0

def z755 : W := mkw 0x748b6ec37922dd85 0x29d22dbb0de48b76 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z756 : W := mkw 0xbffffbbb8495b1d8 0xfeffffeeee1256c7 0xbfffffff8007f1f8 0xeefffffffe001fc7

def z757 : W := mkw 0x400004442a089fd4 0x0100001110a8227f 0x0000000000000fc0 0x180000000000003f

def z758 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0x90ffffff80000038 0x0243fffffe000000

def z759 : W := mkw 0x4a1404447fed0e02 0x0128501111ffb438 0x6f1e00007fff8e07 0xd5bc780001fffe38

def z760 : W := mkw 0x7b1d72eddec756cc 0x61ec75cbb77b1d5b 0x1f01c3fc1fc07031 0x207c070ff07f01c0

def z761 : W := mkw 0xb5ab7bbb80000000 0xfad6adeeee000000 0x80003fff80000038 0x020000fffe000000

def z762 : W := mkw 0xc85bcccffe1effd4 0x27216f333ff87bff 0x401fc003fe3fffcf 0xf9007f000ff8ffff

def z763 : W := mkw 0x8872c99b80000000 0x0221cb266e000000 0xb8ffffff80000038 0x06e3fffffe000000

def z764 : W := mkw 0x3b1f7aabd4874000 0x60ec7deaaf521d00 0xff1fffffffc7f03f 0xe7fc7fffffff1fc0

def z765 : W := mkw 0xb7effbb300000000 0xfadfbfeecc000000 0xbfeffffc00000030 0x06ffbffff0000000

def z766 : W := mkw 0x35a23b3a80000000 0x50d688ecea000000 0xbfe03fff80000038 0x06ff80fffe000000

def z767 : W := mkw 0xbffffbbbd1200000 0xfaffffeeef448000 0xbfffffffe1c0003a 0x06ffffffff870000

def z768 : W := mkw 0xb7af7bbbd1a34001 0xfadebdeeef468d00 0xa70e3fffe1c3803a 0x429c38ffff870e00

def z769 : W := mkw 0x8a74c1dd8e9d36d8 0x4629d307763a74db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z770 : W := mkw 0xbffffbbb80008100 0xfaffffeeee000204 0xbfffffff800781f8 0xcefffffffe001e07

def z771 : W := mkw 0x3f9f7aab80000000 0xf8fe7deaae000000 0xbf1fffff80000038 0x06fc7ffffe000000

def z772 : W := mkw 0x7eb62b5addad854a 0x51fad8ad6b76b615 0x10fe03c3983f81e9 0xc843f80f0e60fe07

def z773 : W := mkw 0xb4e9e79526c58b48 0xbad3a79e549b162d 0x50e1c3c067c78fe6 0xd943870f019f1e3f

def z774 : W := mkw 0x81227bbb80009184 0xf20489eeee000246 0x80003fff800001f8 0x0a0000fffe000007

def z775 : W := mkw 0x378f3a660e1c36d0 0xfcde3ce9983870db 0x670e3c001e3c7fc5 0xb99c38f00078f1ff

def z776 : W := mkw 0x3edd8008d5b76049 0x4cfb76002356dd81 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z777 : W := mkw 0x01223b3a80000000 0x500488ecea000000 0x80003fff80000038 0x020000fffe000000

def z778 : W := mkw 0x37af3b3251a34001 0xf8debcecc9468d00 0xffee3ffc7ffb8037 0x47ffb8fff1ffee00

def z779 : W := mkw 0x75a037747b6a4e02 0x11d680ddd1eda938 0xffe03ffc7ffffe37 0xf7ff80fff1fffff8

def z780 : W := mkw 0x400004447a080e00 0x0100001111e82038 0x400000007e380e07 0x1100000001f8e038

def z781 : W := mkw 0x8a5fc88b8497f185 0xee297f222e125fc6 0x001fc0038007f1c8 0xe8007f000e001fc7

def z782 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0xa71fffff80000038 0x029c7ffffe000000

def z783 : W := mkw 0xb6ad41dddbab56d1 0x0adab507776ead5b 0xa70e03ffe1c38ffa 0x5a9c380fff870e3f

def z784 : W := mkw 0xf4e9e3d1593a7496 0x37d3a78f4564e9d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z785 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0xffffffffe7c0003e 0x07ffffffff9f0000

def z786 : W := mkw 0x45a037742b680e02 0x111680ddd0ada038 0xefe03ffc67f80e36 0x17bf80fff19fe038

def z787 : W := mkw 0x400b4cc77b6adf86 0x21002d331dedab7e 0x401fc003ffffffcf 0xf9007f000fffffff

def z788 : W := mkw 0x712037747a480e00 0x01c480ddd1e92038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z789 : W := mkw 0x75a937747b6a4e03 0x19d6a4ddd1eda938 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z790 : W := mkw 0x8b367bbb80000000 0xf22cd9eeee000000 0x801e3fff80000038 0x020078fffe000000

def z791 : W := mkw 0x35a0333001280002 0x10d680ccc004a000 0xbfe03ffc00380030 0x06ff80fff000e000

def z792 : W := mkw 0x8366ddf328d9bd98 0x460d9b77cca366f6 0x37efffc079fbf023 0x60dfbfff01e7efc0

def z793 : W := mkw 0x3edda20055b76001 0x0cfb76880156dd80 0xffffffc07ffff027 0xe7ffffff01ffffc0

def z794 : W := mkw 0xf4e9e3d159327485 0xbfd3a78f4564c9d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z795 : W := mkw 0x8972fbbb80000000 0xf225cbeeee000000 0x8011ffff80000038 0x020047fffe000000

def z796 : W := mkw 0x3ffffbb355b76001 0x3cffffeecd56dd80 0xfffffffffffff03f 0xe7ffffffffffffc0

def z797 : W := mkw 0x778f3e227162c906 0xf9de3cf889c58b24 0x270e3c0061c38002 0x409c38f001870e00

def z798 : W := mkw 0x8b76d9bb84952000 0x462ddb66ee125480 0xfffffffffffff03f 0xe7ffffffffffffc0

def z799 : W := mkw 0x3edd800051224000 0x08fb760001448900 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z800 : W := mkw 0xf87baf1ef61eeb54 0x27e1eebc7bd87bad 0x28ee3c3c663b8012 0x40a3b8f0f198ee00

def z801 : W := mkw 0xb5ebfbbb80000000 0xfad7afeeee000000 0xbfe1ffff80000038 0x06ff87fffe000000

def z802 : W := mkw 0x45a037742b680e02 0x111680ddd0ada038 0xdfe03ffc1ff80e35 0x177f80fff07fe038

def z803 : W := mkw 0x01021c2ea2408b48 0x40040870ba89022d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z804 : W := mkw 0x3020231000000000 0x00c0808c40000000 0xb8e03ffc00000030 0x06e380fff0000000

def z805 : W := mkw 0xbffffbbbd0024000 0xfaffffeeef400900 0xbfffffff98007039 0x26fffffffe6001c0

def z806 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0xffffffff80040ffc 0x9ffffffffe00103f

def z807 : W := mkw 0x400004447a480e02 0x0100001111e92038 0x4000000078000e07 0x1100000001e00038

def z808 : W := mkw 0x3fb4333004850000 0x10fed0ccc0121400 0xfffe3ffc67c78036 0xc7fff8fff19f1e00

def z809 : W := mkw 0x81227bbb80000000 0xf20489eeee000000 0xa01e3fff80000038 0x068078fffe000000

def z810 : W := mkw 0x0b363b3a80000000 0x502cd8ecea000000 0xaf1e3fff80000038 0x06bc78fffe000000

def z811 : W := mkw 0x812073b980000000 0x120481cee6000000 0x80003fff80000038 0x020000fffe000000

def z812 : W := mkw 0xcff49578f802dd84 0xdb3fd255e3e00b76 0x4fe0003c7807ffd7 0xf93f8000f1e01fff

def z813 : W := mkw 0x0a5484442eddbfd8 0x0429521110bb76ff 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z814 : W := mkw 0xbffffbbbd1326001 0xfeffffeeef44c980 0xfffffffff83ff03f 0xe7ffffffffe0ffc0

def z815 : W := mkw 0x778f3e2271e3c90e 0x71de3cf889c78f24 0x270e3c0061c38002 0x409c38f001870e00

def z816 : W := mkw 0x85a27bbb80000000 0xf21689eeee000000 0x8fe03fff80000038 0x023f80fffe000000

def z817 : W := mkw 0x35ab7bb351224000 0x30d6adeecd448900 0xfffffffffffff03f 0xe7ffffffffffffc0

def z818 : W := mkw 0xbffffbbbd5a50000 0xfaffffeeef569400 0xffffffffffff803f 0xc7fffffffffffe00

def z819 : W := mkw 0x35ab3b3200000000 0x30d6acecc8000000 0xbfee3ffc00000030 0x06ffb8fff0000000

def z820 : W := mkw 0x400004447ff7ffcd 0x0500001111ffdfff 0x400000007fffffc7 0xf900000001ffffff

def z821 : W := mkw 0x3fb63b3a84858148 0x50fed8ecea121605 0xbffe3fff800781f8 0xcefff8fffe001e07

def z822 : W := mkw 0x35a9333050024000 0x10d6a4ccc1400900 0xfffffffc7807f037 0xe7fffffff1e01fc0

def z823 : W := mkw 0x802041dd8a0816d0 0x020081077628205b 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z824 : W := mkw 0x35a0333001200000 0x10d680ccc0048000 0xbfe03ffc07f80030 0x06ff80fff01fe000

def z825 : W := mkw 0x758036647b600e00 0x01d600d991ed8038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z826 : W := mkw 0x8870c1dd8edd36d8 0x0621c307763b74db 0xd8f1c3ff9ffc7ffd 0xbf63c70ffe7ff1ff

def z827 : W := mkw 0x000b4cc32802dd84 0x20002d330ca00b76 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z828 : W := mkw 0x8870c1dd8a1836d0 0x0621c307762860db 0x98f1c3ff98387ff9 0x3e63c70ffe60e1ff

def z829 : W := mkw 0xbffffbbb8497e149 0xfeffffeeee125f85 0xbfffffff8007f1f8 0xeefffffffe001fc7

def z830 : W := mkw 0xbffffbbbd5a74001 0xfaffffeeef569d00 0xffffffffe7c7803e 0xc7ffffffff9f1e00

def z831 : W := mkw 0x368d000051a34001 0x08da340001468d00 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z832 : W := mkw 0x0b161c2ea6ddab58 0x442c5870ba9b76ad 0xef1e3c3fe7ff8fde 0xdfbc78f0ff9ffe3f

def z833 : W := mkw 0x812b7bbb8002d184 0xf204adeeee000b46 0x801fffff8007f1f8 0xea007ffffe001fc7

def z834 : W := mkw 0x35ab7bb30002d184 0x30d6adeecc000b46 0xbfffffff8007f1f8 0xeefffffffe001fc7

def z835 : W := mkw 0x400004447b7a6e03 0x0500001111ede9b8 0x400000007ff87e07 0x3100000001ffe1f8

def z836 : W := mkw 0x0120333000000000 0x100480ccc0000000 0xaf003ffc00000030 0x06bc00fff0000000

def z837 : W := mkw 0x0ed4800005b52001 0x0c3b52000016d480 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z838 : W := mkw 0x8972fbbb84142000 0xf625cbeeee105080 0xd8f1ffff9e3c703d 0xa763c7fffe78f1c0

def z839 : W := mkw 0xbffffbbbd1a34001 0xfaffffeeef468d00 0xfffffffffffb803f 0x47ffffffffffee00

def z840 : W := mkw 0xbffffbbb84952000 0xfeffffeeee125480 0xfffffffffffff03f 0xe7ffffffffffffc0

def z841 : W := mkw 0x81227bbbd5b76001 0xf60489eeef56dd80 0xc0003ffffffff03f 0xe30000ffffffffc0

def z842 : W := mkw 0x3fffbb3255b76001 0xfcfffeecc956dd80 0xfffffffc7ffff037 0xe7fffffff1ffffc0

def z843 : W := mkw 0x40024cc37802dd84 0x010009330de00b76 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z844 : W := mkw 0x3ff4b33000000000 0x18ffd2ccc0000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z845 : W := mkw 0x8a74c1dd8e9d36d1 0x0e29d307763a74db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z846 : W := mkw 0x3fb63f3ef7e58b48 0x50fed8fcfbdf962d 0xfffe3fffffff8fff 0xdffff8fffffffe3f

def z847 : W := mkw 0x8a5fc88b849770d1 0xee297f222e125dc3 0x001fc0038007f1c8 0xe8007f000e001fc7

def z848 : W := mkw 0x0870c1d50e1c3680 0x0421c307543870da 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z849 : W := mkw 0x0b14142ca6c50a40 0x002c5050b29b1429 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z850 : W := mkw 0xb5a073b100000000 0xb2d681cec4000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z851 : W := mkw 0xfffffbbbd0024004 0xfbffffeeef400900 0xbfffffff80000038 0x06fffffffe000000

def z852 : W := mkw 0x8ff4913c86dd2258 0xde3fd244f21b7489 0x0fe0003c07f80010 0x003f8000f01fe000

def z853 : W := mkw 0x400004447a0adf84 0x0100001111e82b7e 0x400000007e3fffc7 0xf900000001f8ffff

def z854 : W := mkw 0x01027aab80000000 0x600409eaae000000 0x80003fff80000038 0x020000fffe000000

def z855 : W := mkw 0x0870815c8e1c2640 0x0421c20572387099 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z856 : W := mkw 0x400004447a42df84 0x0100001111e90b7e 0x400000007fc7ffc7 0xf900000001ff1fff

def z857 : W := mkw 0x0120113000000000 0x00048044c0000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z858 : W := mkw 0xb7af7bbb80000000 0xfadebdeeee000000 0xb71fffff80000038 0x06dc7ffffe000000

def z859 : W := mkw 0x778f3e2271a3c905 0xf9de3cf889c68f24 0x270e3c0061c38002 0x409c38f001870e00

def z860 : W := mkw 0x75a0337059280402 0x11d680cdc164a010 0xffe03ffc7ff80037 0x07ff80fff1ffe000

def z861 : W := mkw 0xbfffbb3a80000000 0xfafffeecea000000 0xbfee3ffc00000030 0x06ffb8fff0000000

def z862 : W := mkw 0x0edd800055b76001 0x0c3b76000156dd80 0x4fffc0007ffff007 0xe13fff0001ffffc0

def z863 : W := mkw 0x0ff4913c87fd224b 0x5c3fd244f21ff489 0x0fe0003c07f80010 0x003f8000f01fe000

def z864 : W := mkw 0x4a160c4effed8f4a 0x412858313bffb63d 0x401e0003ffff8fcf 0xd90078000ffffe3f

def z865 : W := mkw 0x700b6ec32802dd84 0x21c02dbb0ca00b76 0xb01fffc38007ffe8 0xfec07fff0e001fff

def z866 : W := mkw 0xbffffbbbd4976001 0xfeffffeeef525d80 0xfffffffff807f03f 0xe7ffffffffe01fc0

def z867 : W := mkw 0x8b367bbb84850000 0xf22cd9eeee121400 0xef1e3fffe7c7803e 0xc7bc78ffff9f1e00

def z868 : W := mkw 0x8a5fc88b8497f1d9 0x4e297f222e125fc7 0x001fc0038007f1c8 0xe8007f000e001fc7

def z869 : W := mkw 0xb5ebfbbb80000000 0xfad7afeeee000000 0xb0ffffff80000038 0x06c3fffffe000000

def z870 : W := mkw 0xbedd8008d5b76001 0xcefb76002356dd80 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z871 : W := mkw 0x400b6ec37802dd84 0x21002dbb0de00b76 0xc01fffc3f807ffef 0xfb007fff0fe01fff

def z872 : W := mkw 0x44a005547b680e02 0x1112801551eda038 0x40e000007ff80e07 0x1103800001ffe038

def z873 : W := mkw 0x4ed6eec32db5bd85 0x2d3b5bbb0cb6d6f6 0x8fe03fc387f80fe8 0x1a3f80ff0e1fe03f

def z874 : W := mkw 0xb12b7bbbd0024000 0xf2c4adeeef400900 0xf01ffffff807f03f 0xe7c07fffffe01fc0

def z875 : W := mkw 0x0a160c0ea6858b40 0x002858303a9a162d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z876 : W := mkw 0x0b16182e86850240 0x402c5860ba1a1409 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z877 : W := mkw 0x8a56cccfaeddbfd8 0x46295b333ebb76ff 0x401fc003ffffffcf 0xf9007f000fffffff

def z878 : W := mkw 0xb5e0f3b100000000 0x12d783cec4000000 0xbfe1fffc00000030 0x06ff87fff0000000

def z879 : W := mkw 0x8850c0cd8e1c36d0 0x06214303363870db 0x0011c00380047fc8 0xb80047000e0011ff

def z880 : W := mkw 0xbedd8008d5b76051 0x0efb76002356dd81 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z881 : W := mkw 0x400b6ec32802dd84 0x21002dbb0ca00b76 0xe01fffc3e007ffee 0xff807fff0f801fff

def z882 : W := mkw 0x8a5fc88b8497f1dc 0x66297f222e125fc7 0x001fc0038007f1c8 0xe8007f000e001fc7

def z883 : W := mkw 0xbfb67bbb80000000 0xf2fed9eeee000000 0xbffe3fff80000038 0x06fff8fffe000000

def z884 : W := mkw 0x778f3e2271e3c907 0x39de3cf889c78f24 0x270e3c0061c38002 0x409c38f001870e00

def z885 : W := mkw 0xbdfbfbbb80000000 0xfaf7efeeee000000 0x98f1ffff80000038 0x0663c7fffe000000

def z886 : W := mkw 0x412037742a480e02 0x110480ddd0a92038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z887 : W := mkw 0x75a937747b6a4e06 0x31d6a4ddd1eda938 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z888 : W := mkw 0x400004442b680e02 0x0100001110ada038 0x0000000007f80e00 0x10000000001fe038

def z889 : W := mkw 0x85e2fbbb80000000 0xfa178beeee000000 0x80e03fff80000038 0x020380fffe000000

def z890 : W := mkw 0x45a037747b680e02 0x111680ddd1eda038 0xcfe03ffc7ff80e37 0x133f80fff1ffe038

def z891 : W := mkw 0x300b6ac358025480 0x20c02dab0d600952 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z892 : W := mkw 0xbffffbbbd5b76001 0xfeffffeeef56dd80 0xbfffffffe1c7f03a 0xe6ffffffff871fc0

def z893 : W := mkw 0xc850c4cdff7c3ed2 0x0721431337fdf0fb 0x4011c003fffc7fcf 0xb90047000ffff1ff

def z894 : W := mkw 0x310b7aab80000000 0x60c42deaae000000 0xb01fffff80000038 0x06c07ffffe000000

def z895 : W := mkw 0x816bfbbb80000000 0xfa05afeeee000000 0x8001ffff80000038 0x020007fffe000000

def z896 : W := mkw 0x8972fbbb841430d0 0xf625cbeeee1050c3 0x8011ffff800471f8 0xaa0047fffe0011c7

def z897 : W := mkw 0x3a5d800054976000 0x04e9760001525d80 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z898 : W := mkw 0xbff4f3b980000000 0xdaffd3cee6000000 0xbff1ffff80000038 0x06ffc7fffe000000

def z899 : W := mkw 0xbffffbbb81302001 0xfeffffeeee04c080 0xbfffffff80380038 0x06fffffffe00e000

def z900 : W := mkw 0xbffffbbbd5b76001 0xfeffffeeef56dd80 0xbfffffff9ff87039 0x26fffffffe7fe1c0

def z901 : W := mkw 0xb5e0b33000000000 0x9ad782ccc0000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z902 : W := mkw 0xbffffbbb80025084 0xfaffffeeee000942 0xbfffffff80007038 0x26fffffffe0001c0

def z903 : W := mkw 0xbb7ffbbb80000000 0xfaedffeeee000000 0xb01fffff80000038 0x06c07ffffe000000

def z904 : W := mkw 0x400b6ec32802dd84 0x21002dbb0ca00b76 0xd01fffc39807ffed 0xff407fff0e601fff

def z905 : W := mkw 0xbffffbbb80c10008 0xfaffffeeee030400 0xbfffffff81c00038 0x06fffffffe070000

def z906 : W := mkw 0x381b6a8b80000000 0x20e06daa2e000000 0xb81fffff80000038 0x06e07ffffe000000

def z907 : W := mkw 0x35a23b3200000000 0xf0d688ecc8000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z908 : W := mkw 0x3000220050000000 0x00c0008801400000 0xf0003fc078000027 0x07c000ff01e00000

def z909 : W := mkw 0x700b6ec37802dd84 0x21c02dbb0de00b76 0xff1fffc3ffc7ffef 0xfffc7fff0fff1fff

def z910 : W := mkw 0xbffffbbb84040040 0xfaffffeeee101001 0xbfffffff800401f8 0x8efffffffe001007

def z911 : W := mkw 0x3edd84447fffffd9 0x0cfb761111ffffff 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z912 : W := mkw 0x3df0b33004142000 0x14f7c2ccc0105080 0xfff1fffc1e3c7035 0xa7ffc7fff078f1c0

def z913 : W := mkw 0x75a037747b688f4a 0x11d680ddd1eda23d 0xffe03ffc7ff80ff7 0x1fff80fff1ffe03f

def z914 : W := mkw 0xbfbf7bbb80000000 0xfafefdeeee000000 0xaf1e3fff80000038 0x06bc78fffe000000

def z915 : W := mkw 0x8a74c1dd8e1c36d0 0xce29d307763870db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z916 : W := mkw 0xc1227fffaa489fda 0x530489fffea9227f 0x80003fff80000ff8 0x1a0000fffe00003f

def z917 : W := mkw 0xbffffbbb84976001 0xfeffffeeee125d80 0xffffffffe7c7f03e 0xe7ffffffff9f1fc0

def z918 : W := mkw 0x8b7fd9bb80000000 0xea2dff66ee000000 0xbfffffff80000038 0x06fffffffe000000

def z919 : W := mkw 0x3fbf7bbb80000000 0x70fefdeeee000000 0xbfffffff80000038 0x06fffffffe000000

def z920 : W := mkw 0xb5a073b980000000 0x12d681cee6000000 0xbfe03fff80000038 0x06ff80fffe000000

def z921 : W := mkw 0x8870c19d86142240 0x0621c30676185089 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z922 : W := mkw 0x400004447a0adfd4 0x0100001111e82b7f 0x400000007807ffc7 0xf900000001e01fff

def z923 : W := mkw 0x8b569c2ea6d5ab58 0x462d5a70ba9b56ad 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z924 : W := mkw 0x35a073b100000000 0x10d681cec4000000 0xbff1ffff80000038 0x06ffc7fffe000000

def z925 : W := mkw 0x400004447b681e82 0x0100001111eda07a 0x400000007ffc7fc7 0xb900000001fff1ff

def z926 : W := mkw 0xbff6fbbb80000000 0x52ffdbeeee000000 0xbfffffff80000038 0x06fffffffe000000

def z927 : W := mkw 0x89327bbb80000000 0xf224c9eeee000000 0x88103fff80000038 0x062040fffe000000

def z928 : W := mkw 0x75a037747b680e02 0x11d680ddd1eda038 0xfff03ffffffc0fff 0x9fffc0fffffff03f

def z929 : W := mkw 0xbffffbbb800010d0 0xfaffffeeee000043 0xbfffffff800001f8 0x0efffffffe000007

def z930 : W := mkw 0x458014647b680e02 0x1116005191eda038 0x470000007ff80e07 0x111c000001ffe038

def z931 : W := mkw 0x0b161c2aa0c18908 0x402c5870aa830624 0xef1e3c3fe1c78fde 0xdfbc78f0ff871e3f

def z932 : W := mkw 0x400004447b6a5e86 0x0100001111eda97a 0x400000007ff87e07 0x3100000001ffe1f8

def z933 : W := mkw 0x7edd84447fffef4b 0x0dfb761111ffffbd 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z934 : W := mkw 0x400b4cc32802dd84 0x21002d330ca00b76 0x001fc0038007ffc8 0xf8007f000e001fff

def z935 : W := mkw 0xb87beb9b8416f1d4 0x26e1efae6e105bc7 0xb8ffffff8007f1f8 0xeee3fffffe001fc7

def z936 : W := mkw 0x3fb4333000000000 0x10fed0ccc0000000 0xbffe3ffc00000030 0x06fff8fff0000000

def z937 : W := mkw 0x400004447e1c3ed0 0x0500001111f870fb 0x400000007e3c7fc7 0xb900000001f8f1ff

def z938 : W := mkw 0x8060c1dd8a1836d0 0x06018307762860db 0xd0f1c3ff983c7ffd 0xbf43c70ffe60f1ff

def z939 : W := mkw 0x8ffffbbb80000000 0xfa3fffeeee000000 0x8fffffff80000038 0x023ffffffe000000

def z940 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0xffffffff9804703d 0xa7fffffffe6011c0

def z941 : W := mkw 0xbffffbbb84142000 0xfeffffeeee105080 0xbfffffff86380038 0x06fffffffe18e000

def z942 : W := mkw 0xbffffbbbd5b770d1 0xfeffffeeef56ddc3 0xfffffffffffff1ff 0xefffffffffffffc7

def z943 : W := mkw 0xbffffbbb84850000 0xfaffffeeee121400 0xbfffffff80078038 0xc6fffffffe001e00

def z944 : W := mkw 0x748b6ec37802dd84 0x21d22dbb0de00b76 0xffffffc3f807ffef 0xffffffff0fe01fff

def z945 : W := mkw 0x7edd84447ff7ffcd 0x0dfb761111ffdfff 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z946 : W := mkw 0xbffffbbb81600002 0xfaffffeeee058000 0xbfffffff81c00038 0x06fffffffe070000

def z947 : W := mkw 0x34c9800051326001 0x0cd326000144c980 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z948 : W := mkw 0xbff6bb3a80000000 0xdaffdaecea000000 0xbffe3fff80000038 0x06fff8fffe000000

def z949 : W := mkw 0x81227fffaa489fd8 0xf20489fffea9227f 0x80003fff80000ff8 0x1a0000fffe00003f

def z950 : W := mkw 0xbffffbbb84858148 0xfaffffeeee121605 0xffffffffe7c781fe 0xcfffffffff9f1e07

def z951 : W := mkw 0x400004447a400e00 0x0100001111e90038 0x400000007fc00e07 0x1100000001ff0038

def z952 : W := mkw 0x3ffffbb300000000 0x38ffffeecc000000 0xbfffffff80000038 0x06fffffffe000000

def z953 : W := mkw 0x8870c1d98c143480 0x0621c307663050d2 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z954 : W := mkw 0xb5ab7bbb80000000 0xf2d6adeeee000000 0xbfffffff80000038 0x06fffffffe000000

def z955 : W := mkw 0x05a0333403680202 0x101680ccd00da008 0x8fe03ffc07f80030 0x023f80fff01fe000

def z956 : W := mkw 0xc1227fffaa489f86 0xf30489fffea9227e 0x80003fff80000ff8 0x1a0000fffe00003f

def z957 : W := mkw 0x0b1658ab80000000 0x402c5962ae000000 0xbf1fffff80000038 0x06fc7ffffe000000

def z958 : W := mkw 0x8b367bbb84858148 0xf22cd9eeee121605 0x801e3fff800781f8 0xca0078fffe001e07

def z959 : W := mkw 0x400004447b783e92 0x0500001111ede0fa 0x400000007ff87e07 0x3100000001ffe1f8

def z960 : W := mkw 0x0b569c2ea6d5ab48 0x442d5a70ba9b56ad 0xef1ffc3fe7c7ffde 0xffbc7ff0ff9f1fff

def z961 : W := mkw 0x35a033745b280600 0x10d680cdd16ca018 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z962 : W := mkw 0x002041d50e1c36d0 0x04008107543870db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z963 : W := mkw 0x8060c1dd8a1836d0 0x06018307762860db 0xd8e1c3ff9e387ffd 0x3f63870ffe78e1ff

def z964 : W := mkw 0xbffffbbb80834001 0xfaffffeeee020d00 0xbfffffff80038038 0x46fffffffe000e00

def z965 : W := mkw 0x7cd084447f7c3ed2 0x05f3421111fdf0fb 0x7ff1c0007ffc7fc7 0xbdffc70001fff1ff

def z966 : W := mkw 0xba7feb9b80000000 0xeae9ffae6e000000 0xb8ffffff80000038 0x06e3fffffe000000

def z967 : W := mkw 0x832f7bbb80000000 0xfa0cbdeeee000000 0x800e3fff80000038 0x020038fffe000000

def z968 : W := mkw 0x700b6ec37922dd84 0x21c02dbb0de48b76 0xf01fffc3ffffffef 0xffc07fff0fffffff

def z969 : W := mkw 0x8ff6fbbb80000000 0xfa3fdbeeee000000 0x9ff1ffff80000038 0x067fc7fffe000000

def z970 : W := mkw 0xca5fcccffb680e02 0xeb297f333feda038 0x401fc003fff80e0f 0x11007f000fffe038

def z971 : W := mkw 0x778f3e2271e3c90b 0x59de3cf889c78f24 0x270e3c0061c38002 0x409c38f001870e00

def z972 : W := mkw 0x75a037747b688f02 0x11d680ddd1eda23c 0xffe03ffc7fff8ff7 0xdfff80fff1fffe3f

def z973 : W := mkw 0x36cd800051b36001 0x0cdb36000146cd80 0x7fefc0007ffbf007 0x65ffbf0001ffefc0

def z974 : W := mkw 0x8a5fc88b8497f1d5 0x2e297f222e125fc7 0x001fc0038007f1c8 0xe8007f000e001fc7

def z975 : W := mkw 0xfffffbbbd1200002 0xfbffffeeef448000 0xbfffffff80000038 0x06fffffffe000000

def z976 : W := mkw 0x748026447b680e02 0x11d2009911eda038 0x400000007ff80e07 0x1100000001ffe038

def z977 : W := mkw 0xb5a27bbb80000000 0xf2d689eeee000000 0x90e03fff80000038 0x024380fffe000000

def z978 : W := mkw 0x400004447f7c2e02 0x0500001111fdf0b8 0x400000007ffc7e07 0xb100000001fff1f8

def z979 : W := mkw 0xb5e9f3b151326001 0xbed7a7cec544c980 0xffe1fffc7ff87037 0x27ff87fff1ffe1c0

def z980 : W := mkw 0x400004447b688f02 0x0100001111eda23c 0x400000007fff8fc7 0xd900000001fffe3f

def z981 : W := mkw 0x3fb4333880000000 0x50fed0cce2000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z982 : W := mkw 0x0a54800055b76001 0x042952000156dd80 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z983 : W := mkw 0x700004447b680e02 0x01c0001111eda038 0x700000007ff80e07 0x15c0000001ffe038

def z984 : W := mkw 0x3edda20055b76001 0xbcfb76880156dd80 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z985 : W := mkw 0x75a937747b6adf86 0x11d6a4ddd1edab7e 0xfffffffc7ffffff7 0xfffffffff1ffffff

def z986 : W := mkw 0xbdf0b33880000000 0x12f7c2cce2000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z987 : W := mkw 0x0b167aab80000000 0x602c59eaae000000 0xaf1e3fff80000038 0x06bc78fffe000000

def z988 : W := mkw 0xbb3f7bbb80000000 0xf2ecfdeeee000000 0xbf1fffff80000038 0x06fc7ffffe000000

def z989 : W := mkw 0x0b161c2ea6c58b48 0x402c5870ba9b162d 0xfffe3c3fffff8fdf 0xdffff8f0fffffe3f

def z990 : W := mkw 0x748004447b680e02 0x01d2001111eda038 0x670000007ff80e07 0x119c000001ffe038

def z991 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0x3feffffc00000030 0x00ffbffff0000000

def z992 : W := mkw 0x3fffbb3200000000 0xf8fffeecc8000000 0xbffffffc00000030 0x06fffffff0000000

def z993 : W := mkw 0x8ff4913c87f52249 0xde3fd244f21fd489 0x0fe0003c07f80010 0x003f8000f01fe000

def z994 : W := mkw 0x8ff6fbbb80000000 0xfa3fdbeeee000000 0xaffe3fff80000038 0x06bff8fffe000000

def z995 : W := mkw 0x35a0333051200000 0x10d680ccc1448000 0xbfe03ffc18380031 0x06ff80fff060e000

def z996 : W := mkw 0x37a63b3200000000 0x50de98ecc8000000 0xbfee3ffc00000030 0x06ffb8fff0000000

def z997 : W := mkw 0xb5a27bbb80000000 0xf2d689eeee000000 0xa7003fff80000038 0x029c00fffe000000

def z998 : W := mkw 0x75a937747b6a4e02 0x11d6a4ddd1eda938 0xffe1fffc7ff87e37 0x37ff87fff1ffe1f8

def z999 : W := mkw 0xbffffbbbd1224000 0xfaffffeeef448900 0xfffffffffffff03f 0xe7ffffffffffffc0

def z1000 : W := mkw 0x35a0373423680a02 0x10d680dcd08da028 0xffe03ffc67f80e36 0x17ff80fff19fe038

def z1001 : W := mkw 0x74e9e3d1593a7487 0x3dd3a78f4564e9d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z1002 : W := mkw 0x37af3b3200000000 0xf8debcecc8000000 0xa70e3ffc00000030 0x029c38fff0000000

def z1003 : W := mkw 0xbffffbbbd5b52001 0xfeffffeeef56d480 0xfffffffffff8003f 0x07ffffffffffe000

def z1004 : W := mkw 0x35a9333000000000 0xb8d6a4ccc0000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z1005 : W := mkw 0x75a0333051200002 0x11d680ccc1448000 0xbfe03ffc00000030 0x06ff80fff0000000

def z1006 : W := mkw 0x03061c2622c18b08 0x400c1870988b062c 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z1007 : W := mkw 0x400004447b688f4a 0x0100001111eda23d 0x400000007ff80fc7 0x1900000001ffe03f

def z1008 : W := mkw 0x400004442ec59fcc 0x0100001110bb167f 0x4000000067c78fc6 0xd9000000019f1e3f

def z1009 : W := mkw 0x8a5fc88b8495b1d8 0xee297f222e1256c7 0x001fc0038007f1c8 0xe8007f000e001fc7

def z1010 : W := mkw 0x400004447b689f86 0x0100001111eda27e 0x400000007ff80fc7 0x1900000001ffe03f

def z1011 : W := mkw 0x35a0333000000000 0x10d680ccc0000000 0x90e03ffc00000030 0x024380fff0000000

def z1012 : W := mkw 0x4ed484447ffd2e03 0x0d3b521111fff4b8 0x4fe000007ff80e07 0x113f800001ffe038

def z1013 : W := mkw 0xbffdb33880000000 0xdafff6cce2000000 0xbffffffc00000030 0x06fffffff0000000

def z1014 : W := mkw 0xb4e9e3d1593a7491 0xbed3a78f4564e9d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z1015 : W := mkw 0x448004447b680e02 0x0112001111eda038 0x4fe000007ff80e07 0x113f800001ffe038

def z1016 : W := mkw 0x0b36193a80000000 0x402cd864ea000000 0xbffe3fff80000038 0x06fff8fffe000000

def z1017 : W := mkw 0x400004447edfffdc 0x0500001111fb7fff 0x400000007fffffc7 0xf900000001ffffff

def z1018 : W := mkw 0x400004442a480e02 0x0100001110a92038 0x4000000067c00e06 0x11000000019f0038

def z1019 : W := mkw 0x312b7bb300000000 0x30c4adeecc000000 0xb01fffff80000038 0x06c07ffffe000000

def z1020 : W := mkw 0x400004447b681ed2 0x0100001111eda07b 0x400000007ff80fc7 0x1900000001ffe03f

def z1021 : W := mkw 0x75a037747b6a5e86 0x11d680ddd1eda97a 0xffe03ffc7ff87e37 0x37ff80fff1ffe1f8

def z1022 : W := mkw 0xb87beb9bd4166000 0x26e1efae6f505980 0xf8fffffffe3ff03f 0xe7e3fffffff8ffc0

def z1023 : W := mkw 0xbffdb338d5b76001 0xdefff6cce356dd80 0xfffffffc7ffff037 0xe7fffffff1ffffc0

def z1024 : W := mkw 0x3ed4800055b52000 0x04fb52000156d480 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z1025 : W := mkw 0xbffffbbb84142050 0xfeffffeeee105081 0xbfffffff80000038 0x06fffffffe000000

def z1026 : W := mkw 0x8b76d9bb8495b1d8 0x462ddb66ee1256c7 0xbfffffff8007f1f8 0xeefffffffe001fc7

def z1027 : W := mkw 0x748004447b680e02 0x01d2001111eda038 0x50e000007ff80e07 0x1143800001ffe038

def z1028 : W := mkw 0xbcfbeb9b80000000 0xbaf3efae6e000000 0xb8ffffff80000038 0x06e3fffffe000000

def z1029 : W := mkw 0xb02b6b9b80000000 0x22c0adae6e000000 0xb01fffff80000038 0x06c07ffffe000000

def z1030 : W := mkw 0x700b2e427802cd00 0x01c02cb909e00b34 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z1031 : W := mkw 0x8970d1b980000000 0x0225c346e6000000 0xbff1ffff80000038 0x06ffc7fffe000000

def z1032 : W := mkw 0x3fb63b3ad5a50000 0x50fed8eceb569400 0xfffe3fffffff803f 0xc7fff8fffffffe00

def z1033 : W := mkw 0x000004442ec59fc8 0x0000001110bb167f 0x400000007fc7ffc7 0xf900000001ff1fff

def z1034 : W := mkw 0x35a033740b680602 0x10d680cdd02da018 0xffe03ffc1ff80e35 0x17ff80fff07fe038

def z1035 : W := mkw 0x35a0373473600a00 0x10d680dcd1cd8028 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z1036 : W := mkw 0x0b161c2626c58b00 0x002c5870989b162c 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z1037 : W := mkw 0x3580322051200000 0x10d600c881448000 0x27003c0061c00002 0x009c00f001870000

def z1038 : W := mkw 0xbffffbbbd1200000 0xfaffffeeef448000 0xbfffffff98380039 0x06fffffffe60e000

def z1039 : W := mkw 0x3ffdb33004976001 0x1cfff6ccc0125d80 0xbffffffc0007f030 0xe6fffffff0001fc0

def z1040 : W := mkw 0xbffffbbb85b52001 0xfeffffeeee16d480 0xffffffff9ffc703d 0xa7fffffffe7ff1c0

def z1041 : W := mkw 0x75a037747b689f86 0x11d680ddd1eda27e 0xffe03ffc7ff80ff7 0x1fff80fff1ffe03f

def z1042 : W := mkw 0x3e9d000055a74000 0x00fa740001569d00 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z1043 : W := mkw 0x8b569c2ea6c58b48 0xca2d5a70ba9b162d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z1044 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0xffffffffe007803e 0xc7ffffffff801e00

def z1045 : W := mkw 0xbffffbbbd1224001 0xfaffffeeef448900 0xbfffffff80000038 0x06fffffffe000000

def z1046 : W := mkw 0x75a037747b680e02 0x11d680ddd1eda038 0xfffe3ffc7fff8e37 0xd7fff8fff1fffe38

def z1047 : W := mkw 0x300b6e837002c900 0x20c02dba0dc00b24 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z1048 : W := mkw 0xbffffbbb84040000 0xfaffffeeee101000 0xffffffff8604003c 0x87fffffffe181000

def z1049 : W := mkw 0x0b161c2ea6c58b48 0x402c5870ba9b162d 0xaf0e3c3fe7c38fda 0x5abc38f0ff9f0e3f

def z1050 : W := mkw 0x812073b100000000 0xb20481cec4000000 0x80003ffc00000030 0x020000fff0000000

def z1051 : W := mkw 0x400004447b6a4e02 0x0100001111eda938 0x400000007ffffe07 0xf100000001fffff8

def z1052 : W := mkw 0xbdf2fbbb80000000 0xf2f7cbeeee000000 0xbff1ffff80000038 0x06ffc7fffe000000

def z1053 : W := mkw 0xbffffbbb849770d1 0xfeffffeeee125dc3 0xbfffffff8007f1f8 0xeefffffffe001fc7

def z1054 : W := mkw 0x8b7ffbbb80000000 0xfa2dffeeee000000 0x98ffffff80000038 0x0663fffffe000000

def z1055 : W := mkw 0xbffffbbbd1b36001 0xfeffffeeef46cd80 0xbffffffff9fbf03b 0x66ffffffffe7efc0

def z1056 : W := mkw 0x35a27bb300000000 0x30d689eecc000000 0xbfe03fff80000038 0x06ff80fffe000000

def z1057 : W := mkw 0xbffffbbb8487d1cc 0xfaffffeeee121f47 0xbfffffff8007f1f8 0xeefffffffe001fc7

def z1058 : W := mkw 0x35a0333000000000 0x10d680ccc0000000 0xffe03ffc1e380035 0x07ff80fff078e000

def z1059 : W := mkw 0x35a23b3200000000 0x10d688ecc8000000 0xbffe3fff80000038 0x06fff8fffe000000

def z1060 : W := mkw 0x41227fffaa489fce 0x710489fffea9227f 0x80003fff80000ff8 0x1a0000fffe00003f

def z1061 : W := mkw 0xb870e39980000000 0x02e1c38e66000000 0xb8f1ffff80000038 0x06e3c7fffe000000

def z1062 : W := mkw 0x8870c1dd8e1c36d0 0x0621c307763870db 0xf8ffc3fffe3fffff 0xffe3ff0ffff8ffff

def z1063 : W := mkw 0xbffffbbbd0024000 0xfaffffeeef400900 0xbfffffffe003803a 0x46ffffffff800e00

def z1064 : W := mkw 0x35a0333453680202 0x10d680ccd14da008 0xffe03ffc7ff80037 0x07ff80fff1ffe000

def z1065 : W := mkw 0x05a0333000000000 0x101680ccc0000000 0x8fe03ffc00000030 0x023f80fff0000000

def z1066 : W := mkw 0x03061c2ea2c18b48 0x400c1870ba8b062d 0xef0e3c3fe7c38fde 0x5fbc38f0ff9f0e3f

def z1067 : W := mkw 0x000004442ecd8f48 0x0000001110bb363d 0x400000007fff8fc7 0xd900000001fffe3f

def z1068 : W := mkw 0x74c984447b7a6e03 0x0dd3261111ede9b8 0x50e1c0007ff87e07 0x3143870001ffe1f8

def z1069 : W := mkw 0x700b6ec37802dd84 0x21c02dbb0de00b76 0xf8ffffc3fe3fffef 0xffe3ffff0ff8ffff

def z1070 : W := mkw 0x8b7ffbbb84976001 0xfe2dffeeee125d80 0x801fffff8007f038 0xe2007ffffe001fc0

def z1071 : W := mkw 0x35a0333051200000 0x10d680ccc1448000 0xbfe03ffc61c00032 0x06ff80fff1870000

def z1072 : W := mkw 0x0a160c0ea6c58b48 0x402858303a9b162d 0x001e000380078fc8 0xd80078000e001e3f

def z1073 : W := mkw 0xbffffbbb81280002 0xfaffffeeee04a000 0xbfffffff80380038 0x06fffffffe00e000

def z1074 : W := mkw 0xbffffbbb81200000 0xfaffffeeee048000 0xbfffffff87f80038 0x06fffffffe1fe000

def z1075 : W := mkw 0x05a0113001200000 0x10168044c0048000 0x0fe0003c07f80010 0x003f8000f01fe000

def z1076 : W := mkw 0x8ff4913c87fd2259 0x4e3fd244f21ff489 0x0fe0003c07f80010 0x003f8000f01fe000

def z1077 : W := mkw 0x75a0377079200c00 0x11d680ddc1e48030 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z1078 : W := mkw 0x03061c2ea6c58b48 0x400c1870ba9b162d 0xe70e3c3fe7c78fde 0xdb9c38f0ff9f1e3f

def z1079 : W := mkw 0xbffffbbbd002d184 0xfaffffeeef400b46 0xfffffffff807f1ff 0xefffffffffe01fc7

def z1080 : W := mkw 0x75a037747b680e02 0x11d680ddd1eda038 0x3fe03ffc7ff80033 0x00ff80fff1ffe000

def z1081 : W := mkw 0xb12b7bbb80000000 0xf2c4adeeee000000 0xa00e3fff80000038 0x028038fffe000000

def z1082 : W := mkw 0xbffdf3b100000000 0xbafff7cec4000000 0xbffffffc00000030 0x06fffffff0000000

def z1083 : W := mkw 0x0a5fc88b8497f1cd 0x6c297f222e125fc7 0x001fc0038007f1c8 0xe8007f000e001fc7

def z1084 : W := mkw 0x35e9b33000000000 0x18d7a6ccc0000000 0xbfe1fffc00000030 0x06ff87fff0000000

def z1085 : W := mkw 0x8060c1dd8e1c36d0 0x06018307763870db 0xd0e1c3ff9e3c7ffd 0xbb43870ffe78f1ff

def z1086 : W := mkw 0x0b161c2ea6c58b48 0x402c5870ba9b162d 0xa71e3c3fe1c78fda 0xda9c78f0ff871e3f

def z1087 : W := mkw 0xf4e9e3d1592a5486 0xbbd3a78f4564a952 0x10e1c3c018387021 0x2043870f0060e1c0

def z1088 : W := mkw 0x0100102000000000 0x0004004080000000 0xef003c3c67c00016 0x07bc00f0f19f0000

def z1089 : W := mkw 0xf4e9e3d1593a7495 0x2fd3a78f4564e9d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z1090 : W := mkw 0x400004447ffd2e03 0x0500001111fff4b8 0x400000007ff80e07 0x1100000001ffe038

def z1091 : W := mkw 0x412015747b680e02 0x01048055d1eda038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z1092 : W := mkw 0xbffffbbb80024000 0xfaffffeeee000900 0xbfffffff8007f038 0xe6fffffffe001fc0

def z1093 : W := mkw 0xbffffbbb84142000 0xfeffffeeee105080 0xbfffffff80047038 0xa6fffffffe0011c0

def z1094 : W := mkw 0x0120333000000000 0x100480ccc0000000 0x98e03ffc00000030 0x066380fff0000000

def z1095 : W := mkw 0x75ab7ff37922dd84 0x31d6adffcde48b76 0xffffffffffffffff 0xffffffffffffffff

def z1096 : W := mkw 0xbffffbbb8002c104 0xfaffffeeee000b04 0xbfffffff80038038 0x46fffffffe000e00

def z1097 : W := mkw 0x700b6ec37962dd86 0x21c02dbb0de58b76 0xf01fffc3f9c7ffef 0xffc07fff0fe71fff

def z1098 : W := mkw 0x300b4cc37802dd80 0x00c02d330de00b76 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z1099 : W := mkw 0x700904447b6a4e02 0x01c0241111eda938 0x701fc0007ffffe07 0xf5c07f0001fffff8

def z1100 : W := mkw 0xbffffbbb84952001 0xfeffffeeee125480 0xbfffffff80000038 0x06fffffffe000000

def z1101 : W := mkw 0xbeffeb9b80000000 0x2afbffae6e000000 0xbfffffff80000038 0x06fffffffe000000

def z1102 : W := mkw 0x700b6ec37802dd84 0x21c02dbb0de00b76 0xa01fffc3e007ffea 0xfa807fff0f801fff

def z1103 : W := mkw 0x812b7bbb80000000 0xf204adeeee000000 0x801fffff80000038 0x02007ffffe000000

def z1104 : W := mkw 0x7edd84447fbfffd5 0x0dfb761111feffff 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z1105 : W := mkw 0x000004447fffffd9 0x0400001111ffffff 0x400000007fffffc7 0xf900000001ffffff

def z1106 : W := mkw 0x400004447e06dfc4 0x0100001111f81b7f 0x400000007e07ffc7 0xf900000001f81fff

def z1107 : W := mkw 0x35a973b100000000 0x30d6a5cec4000000 0xbfe1fffc00000030 0x06ff87fff0000000

def z1108 : W := mkw 0x3fbf3b3a80000000 0xf8fefcecea000000 0xbffe3fff80000038 0x06fff8fffe000000

def z1109 : W := mkw 0xbffffbbb80126001 0xfeffffeeee004980 0xbfffffff80007038 0x26fffffffe0001c0

def z1110 : W := mkw 0xbeffeb9bd5b76001 0x2efbffae6f56dd80 0xfffffffffffff03f 0xe7ffffffffffffc0

def z1111 : W := mkw 0xbffffbbb80103090 0xfeffffeeee0040c2 0xbfffffff80007038 0x26fffffffe0001c0

def z1112 : W := mkw 0x700966c178025c80 0x01c0259b05e00972 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z1113 : W := mkw 0x700b6ec37802dd84 0x21c02dbb0de00b76 0x901fffc39807ffe9 0xfa407fff0e601fff

def z1114 : W := mkw 0x400004447a42dfcc 0x0100001111e90b7f 0x400000007807ffc7 0xf900000001e01fff

def z1115 : W := mkw 0x400004442a409fcc 0x0100001110a9027f 0x0000000000000fc0 0x180000000000003f

def z1116 : W := mkw 0x7edda20055b76005 0x2dfb76880156dd80 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z1117 : W := mkw 0x400004447be98f0a 0x0100001111efa63c 0x400000007ffb8e07 0x5100000001ffee38

def z1118 : W := mkw 0x400004447f7effd6 0x0500001111fdfbff 0x400000007fffffc7 0xf900000001ffffff

def z1119 : W := mkw 0x310b7aa300000000 0x20c42dea8c000000 0xbf1fffff80000038 0x06fc7ffffe000000

def z1120 : W := mkw 0x8ff4913c87fd225a 0x563fd244f21ff489 0x0fe0003c07f80010 0x003f8000f01fe000

def z1121 : W := mkw 0x8870c1dd8e1c36d0 0x0621c307763870db 0x90f1c3ff983c7ff9 0xba43c70ffe60f1ff

def z1122 : W := mkw 0xb5a27bbbd1200000 0xf2d689eeef448000 0xffe03ffffff8003f 0x07ff80ffffffe000

def z1123 : W := mkw 0x7a1d04447ec7dfcc 0x01e8741111fb1f7f 0x7f1fc0007fc7ffc7 0xfdfc7f0001ff1fff

def z1124 : W := mkw 0x000004442e5c3ed0 0x0400001110b970fb 0x400000007ffc7fc7 0xb900000001fff1ff

def z1125 : W := mkw 0x400004447b6acf06 0x0100001111edab3c 0x400000007ffb8e07 0x5100000001ffee38

def z1126 : W := mkw 0x83267bbb80000000 0xf20c99eeee000000 0xa70e3fff80000038 0x029c38fffe000000

def z1127 : W := mkw 0x3ff4b33005b52001 0x1cffd2ccc016d480 0xbfe03ffc07f80030 0x06ff80fff01fe000

def z1128 : W := mkw 0x8a74c1dd8e1c36d0 0x0629d307763870db 0xffffc3ff9e3c7ffd 0xbfffff0ffe78f1ff

def z1129 : W := mkw 0x485084447f7c2e02 0x0521421111fdf0b8 0x58f1c0007ffc7e07 0xb563c70001fff1f8

def z1130 : W := mkw 0xbdf0f3fddf3c36d0 0x16f7c3cff77cf0db 0xfff1fffffffc7fff 0xbfffc7fffffff1ff

def z1131 : W := mkw 0x8870c1dd8e1c36d0 0x0621c307763870db 0x98e1c3ff9e387ff9 0x3a63870ffe78e1ff

def z1132 : W := mkw 0x35a0333000000000 0x10d680ccc0000000 0xffe03ffc67c00036 0x07ff80fff19f0000

def z1133 : W := mkw 0xb97bfbbb80000000 0xf2e5efeeee000000 0xb8ffffff80000038 0x06e3fffffe000000

def z1134 : W := mkw 0xbffffbbbd5342000 0xfeffffeeef54d080 0xfffffffffffc703f 0xa7fffffffffff1c0

def z1135 : W := mkw 0x7edd84447b680e02 0x09fb761111eda038 0x7fffc0007ff80e07 0x15ffff0001ffe038

def z1136 : W := mkw 0x0b161c2ea2408b00 0x402c5870ba89022c 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z1137 : W := mkw 0x3edd800055b76001 0x0cfb76000156dd80 0xffffc003ffffffcf 0xffffff000fffffff

def z1138 : W := mkw 0xbffffbbbd5b76001 0xfeffffeeef56dd80 0xbfffffff983ff039 0xe6fffffffe60ffc0

def z1139 : W := mkw 0xbffdf3b980000000 0x1afff7cee6000000 0xbfffffff80000038 0x06fffffffe000000

def z1140 : W := mkw 0x8870c1dd8e1c36d0 0x0621c307763870db 0xfff1c3fffffc7fff 0xbfffc70ffffff1ff

def z1141 : W := mkw 0x8ff4913c87bd2251 0xde3fd244f21ef489 0x0fe0003c07f80010 0x003f8000f01fe000

def z1142 : W := mkw 0x3120333000000000 0x10c480ccc0000000 0xb0003ffc00000030 0x06c000fff0000000

def z1143 : W := mkw 0x3b1f7aab8487d1cc 0x60ec7deaae121f47 0xbf1fffff8007f1f8 0xeefc7ffffe001fc7

def z1144 : W := mkw 0x05a015742b680e02 0x10168055d0ada038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z1145 : W := mkw 0xbffffbbbd1326001 0xfeffffeeef44c980 0xfffffffffff8703f 0x27ffffffffffe1c0

def z1146 : W := mkw 0x3b163a2a80000000 0x40ec58e8aa000000 0xbf1e3fff80000038 0x06fc78fffe000000

def z1147 : W := mkw 0x81227bbb80008148 0xf20489eeee000205 0x80003fff800001f8 0x0a0000fffe000007

def z1148 : W := mkw 0x74a027547b280e00 0x01d2809d51eca038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z1149 : W := mkw 0x34a0231051200000 0x10d2808c41448000 0x10e003c018380021 0x0043800f0060e000

def z1150 : W := mkw 0xbffffbbbd5b76001 0xfeffffeeef56dd80 0xbfffffffe7fb803a 0x46ffffffff9fee00

def z1151 : W := mkw 0xbffffbbbd1a34001 0xfaffffeeef468d00 0xfffffffff9c7f03f 0xe7ffffffffe71fc0

def z1152 : W := mkw 0xbffdf3b9d5b76001 0x1efff7cee756dd80 0xfffffffffffff03f 0xe7ffffffffffffc0

def z1153 : W := mkw 0x400004447fffef4b 0x0500001111ffffbd 0x400000007fffffc7 0xf900000001ffffff

def z1154 : W := mkw 0x75a037747b681e82 0x11d680ddd1eda07a 0xffe03ffc7ffc7ff7 0xbfff80fff1fff1ff

def z1155 : W := mkw 0x4a1f4ccffec7dfcc 0x61287d333ffb1f7f 0x401fc003ffc7ffcf 0xf9007f000fff1fff

def z1156 : W := mkw 0xbffffbbb80009184 0xfaffffeeee000246 0xbfffffff800001f8 0x0efffffffe000007

def z1157 : W := mkw 0xbffffbbb80001080 0xfaffffeeee000042 0xbfffffff800471f8 0xaefffffffe0011c7

def z1158 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0xafee3fff80000038 0x02bfb8fffe000000

def z1159 : W := mkw 0x400004447fffff87 0x0500001111fffffe 0x400000007fffffc7 0xf900000001ffffff

def z1160 : W := mkw 0x37af7bb300000000 0xf8debdeecc000000 0xbfffffff80000038 0x06fffffffe000000

def z1161 : W := mkw 0x8a5fc88b8497e149 0xee297f222e125f85 0x001fc0038007f1c8 0xe8007f000e001fc7

def z1162 : W := mkw 0x3edd8008d5b76041 0x0cfb76002356dd81 0x7fffc003fffff1cf 0xedffff000fffffc7

def z1163 : W := mkw 0x81227bbb80000000 0xf20489eeee000000 0x9011ffff80000038 0x064047fffe000000

def z1164 : W := mkw 0x0850c0cd8e1436c0 0x04214303363850db 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z1165 : W := mkw 0x3fffbb3ad5b76001 0x5cfffeeceb56dd80 0xfffffffffffff03f 0xe7ffffffffffffc0

def z1166 : W := mkw 0xbffffbbbd5b7f185 0xfeffffeeef56dfc6 0xfffffffffffff1ff 0xefffffffffffffc7

def z1167 : W := mkw 0x400004447fff7ed3 0x0500001111fffdfb 0x400000007fffffc7 0xf900000001ffffff

def z1168 : W := mkw 0x768d04447beb4e03 0x09da341111efad38 0x670e00007ffb8e07 0x519c380001ffee38

def z1169 : W := mkw 0x000004442ecd9fd8 0x0000001110bb367f 0x4000000067c78fc6 0xd9000000019f1e3f

def z1170 : W := mkw 0xbb5ffaab80000000 0xeaed7feaae000000 0xbf1fffff80000038 0x06fc7ffffe000000

def z1171 : W := mkw 0x35a015747b680e00 0x00d68055d1eda038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z1172 : W := mkw 0x000004442e1cbfd0 0x0400001110b872ff 0x400000007e3fffc7 0xf900000001f8ffff

def z1173 : W := mkw 0xbffffbbb80182010 0xfeffffeeee006080 0xbfffffff80380038 0x06fffffffe00e000

def z1174 : W := mkw 0x400004447f6c0e42 0x0100001111fdb039 0x400000007ffc0fc7 0x9900000001fff03f

def z1175 : W := mkw 0x400004447beb4e03 0x0100001111efad38 0x400000007ffb8e07 0x5100000001ffee38

def z1176 : W := mkw 0x083041dd8e0c16c0 0x0020c1077638305b 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z1177 : W := mkw 0x400004442e5c3ed2 0x0500001110b970fb 0x400000001e3c7fc5 0xb90000000078f1ff

def z1178 : W := mkw 0xbffffbbbd4874000 0xfaffffeeef521d00 0xffffffffffc7f03f 0xe7ffffffffff1fc0

def z1179 : W := mkw 0x3fdffaabd5b76001 0x6cff7feaaf56dd80 0xfffffffffffff03f 0xe7ffffffffffffc0

def z1180 : W := mkw 0x8ff6d9bb80000000 0xda3fdb66ee000000 0xbfffffff80000038 0x06fffffffe000000

def z1181 : W := mkw 0x7edd84447fff7ed3 0x0dfb761111fffdfb 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z1182 : W := mkw 0x8ff4913c87fd2253 0x1e3fd244f21ff489 0x0fe0003c07f80010 0x003f8000f01fe000

def z1183 : W := mkw 0x8ff4b33880000000 0xda3fd2cce2000000 0x8fe03ffc00000030 0x023f80fff0000000

def z1184 : W := mkw 0x400004442a480e02 0x0100001110a92038 0x400000001e380e05 0x110000000078e038

def z1185 : W := mkw 0xbffffbbb85b76001 0xfeffffeeee16dd80 0xbfffffff87fff038 0xe6fffffffe1fffc0

def z1186 : W := mkw 0x378f3e2271e3c909 0xf8de3cf889c78f24 0x270e3c0061c38002 0x409c38f001870e00

def z1187 : W := mkw 0xbffffbbb8416f1d4 0xfeffffeeee105bc7 0xbfffffff8007f1f8 0xeefffffffe001fc7

def z1188 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0xffffffff9e38003d 0x07fffffffe78e000

def z1189 : W := mkw 0xb12b7bbb80000000 0xf2c4adeeee000000 0x9001ffff80000038 0x024007fffe000000

def z1190 : W := mkw 0x7edda20055b76003 0x1dfb76880156dd80 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z1191 : W := mkw 0xb5a0333880000000 0xd2d680cce2000000 0xbfe03ffc00000030 0x06ff80fff0000000

def z1192 : W := mkw 0x4a5d84447fff6e03 0x0d29761111fffdb8 0x401fc0007ffffe07 0xf1007f0001fffff8

def z1193 : W := mkw 0x35a0333055b76001 0x14d680ccc156dd80 0xffe03ffc7ffff037 0xe7ff80fff1ffffc0

def z1194 : W := mkw 0x778f3e2271e3c90d 0x69de3cf889c78f24 0x270e3c0061c38002 0x409c38f001870e00

def z1195 : W := mkw 0x8b76fbbb80000000 0xf22ddbeeee000000 0xbfffffff80000038 0x06fffffffe000000

def z1196 : W := mkw 0x35e9b33051326001 0x1cd7a6ccc144c980 0xbfe1fffc18387031 0x26ff87fff060e1c0

def z1197 : W := mkw 0x3edd800055b76001 0x0cfb76000156dd80 0x3fefc0007ffbf003 0x60ffbf0001ffefc0

def z1198 : W := mkw 0x70026ec378009d80 0x01c009bb0de00276 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z1199 : W := mkw 0x400004447fbfffd5 0x0500001111feffff 0x400000007fffffc7 0xf900000001ffffff

def z1200 : W := mkw 0x400004447b680e02 0x0100001111eda038 0x58e000007ff80e07 0x1563800001ffe038

def z1201 : W := mkw 0x75a0373473680a02 0x11d680dcd1cda028 0xbfe03ffc67f80032 0x06ff80fff19fe000

def z1202 : W := mkw 0x8060c1d50a183690 0x06018307542860da 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z1203 : W := mkw 0x400004447f7c2e52 0x0500001111fdf0b9 0x400000007ff80e07 0x1100000001ffe038

def z1204 : W := mkw 0x400004447b680e02 0x0100001111eda038 0x6f0000007ff80e07 0x15bc000001ffe038

def z1205 : W := mkw 0x40026ec328009d84 0x210009bb0ca00276 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z1206 : W := mkw 0xbfffd9bb80000000 0x4affff66ee000000 0xbfffffff80000038 0x06fffffffe000000

def z1207 : W := mkw 0x748b6ec37922dd86 0x31d22dbb0de48b76 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z1208 : W := mkw 0x748b6ec37922dd84 0x21d22dbb0de48b76 0xf71fffc3f9c7ffef 0xffdc7fff0fe71fff

def z1209 : W := mkw 0x75a037742b680e02 0x11d680ddd0ada038 0xbfe03ffc07f80e30 0x16ff80fff01fe038

def z1210 : W := mkw 0x0b569c2ea6d5ab49 0x4c2d5a70ba9b56ad 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z1211 : W := mkw 0x3db0333880000000 0x10f6c0cce2000000 0xbff03fff80000038 0x06ffc0fffe000000

def z1212 : W := mkw 0x400004442e1cbfd4 0x0500001110b872ff 0x400000001e3c7fc5 0xb90000000078f1ff

def z1213 : W := mkw 0x748b6ec37922dd84 0x21d22dbb0de48b76 0xf0ffffc3f83fffef 0xffc3ffff0fe0ffff

def z1214 : W := mkw 0xbfffd9bbd5b76001 0x4effff66ef56dd80 0xfffffffffffff03f 0xe7ffffffffffffc0

def z1215 : W := mkw 0x80226b9b80000000 0x220089ae6e000000 0x80003fff80000038 0x020000fffe000000

def z1216 : W := mkw 0x8972d9bb80000000 0x4225cb66ee000000 0x98f1ffff80000038 0x0663c7fffe000000

def z1217 : W := mkw 0x8b7ffbbb80000000 0xfa2dffeeee000000 0xaf1fffff80000038 0x06bc7ffffe000000

def z1218 : W := mkw 0x8870c1d988183490 0x0621c307662060d2 0xd8f1c3ff983c7ffd 0xbf63c70ffe60f1ff

def z1219 : W := mkw 0x8a74c1dd8e9d36d0 0x0629d307763a74db 0xd8ffc3ff9e3ffffd 0xff63ff0ffe78ffff

def z1220 : W := mkw 0xbb7ffbbb80000000 0x62edffeeee000000 0xbfffffff80000038 0x06fffffffe000000

def z1221 : W := mkw 0x0b569c2ea6d5ab48 0x442d5a70ba9b56ad 0xeffe3c3fe7ff8fde 0xdfbff8f0ff9ffe3f

def z1222 : W := mkw 0x37ad333000000000 0x18deb4ccc0000000 0xbfee3ffc00000030 0x06ffb8fff0000000

def z1223 : W := mkw 0x8120333880000000 0xd20480cce2000000 0x80003ffc00000030 0x020000fff0000000

def z1224 : W := mkw 0xb5ebfbb300000000 0xbad7afeecc000000 0xbfffffff80000038 0x06fffffffe000000

def z1225 : W := mkw 0x3edd800004952000 0x0cfb760000125480 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z1226 : W := mkw 0x8162fbbb80000000 0xf2058beeee000000 0x90e1ffff80000038 0x024387fffe000000

def z1227 : W := mkw 0x75a033745b680602 0x11d680cdd16da018 0xbfe03ffc1ff80031 0x06ff80fff07fe000

def z1228 : W := mkw 0xb7af7bbb80000000 0xfadebdeeee000000 0xbfee3fff80000038 0x06ffb8fffe000000

def z1229 : W := mkw 0x0b161c2ea2c18b48 0x402c5870ba8b062d 0xaf1e3c3fe1c38fda 0x5ebc78f0ff870e3f

def z1230 : W := mkw 0x0b569c2ea6c58b48 0x402d5a70ba9b162d 0xfffffc3fe7c78fde 0xdffffff0ff9f1e3f

def z1231 : W := mkw 0x75a0373071600802 0x11d680dcc1c58020 0xffe03ffc7ff80037 0x07ff80fff1ffe000

def z1232 : W := mkw 0x75a037747b6acf06 0x11d680ddd1edab3c 0xffe03ffc7ffb8e37 0x57ff80fff1ffee38

def z1233 : W := mkw 0x8870c1dd8e9d36d0 0x0621c307763a74db 0xd8f1c3ffffffffff 0xff63c70fffffffff

def z1234 : W := mkw 0x75a937747b680e02 0x11d6a4ddd1eda038 0xfffffffc7ff80e37 0x17fffffff1ffe038

def z1235 : W := mkw 0xbffffbbb81a10001 0xfaffffeeee068400 0xbfffffff81c00038 0x06fffffffe070000

def z1236 : W := mkw 0x400004447b680e02 0x0100001111eda038 0x0000000061c00e02 0x1000000001870038

def z1237 : W := mkw 0x8b3659bb80000000 0x422cd966ee000000 0xaf1e3fff80000038 0x06bc78fffe000000

def z1238 : W := mkw 0x8b76fbbb80000000 0xfa2ddbeeee000000 0x80003fff80000038 0x020000fffe000000

def z1239 : W := mkw 0xbffdf3b980000000 0xfafff7cee6000000 0xbfe1fffc00000030 0x06ff87fff0000000

def z1240 : W := mkw 0xbffdf3b155b76001 0xbefff7cec556dd80 0xfffffffc7ffff037 0xe7fffffff1ffffc0

def z1241 : W := mkw 0x000004442a480e00 0x0000001110a92038 0x400000007ff80e07 0x1100000001ffe038

def z1242 : W := mkw 0x400004447fefdfce 0x0100001111ffbf7f 0x400000007fffffc7 0xf900000001ffffff

def z1243 : W := mkw 0xbff4b338d5b52001 0xdeffd2cce356d480 0xffe03ffc7ff80037 0x07ff80fff1ffe000

def z1244 : W := mkw 0x302b6b9300000000 0x20c0adae4c000000 0xb8ffffff80000038 0x06e3fffffe000000

def z1245 : W := mkw 0xbdf0f3b9841430d0 0x16f7c3cee61050c3 0xbff1ffff800471f8 0xaeffc7fffe0011c7

def z1246 : W := mkw 0xb1227bbb80000000 0xf2c489eeee000000 0xb0003fff80000038 0x06c000fffe000000

def z1247 : W := mkw 0xbffffbbbd5366001 0xfeffffeeef54d980 0xffffffff9e3c703d 0xa7fffffffe78f1c0

def z1248 : W := mkw 0xbdf0f3b9d5342000 0x16f7c3cee754d080 0xfff1fffffffc703f 0xa7ffc7fffffff1c0

def z1249 : W := mkw 0x748904447b6adf86 0x01d2241111edab7e 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z1250 : W := mkw 0xbffffbbb80102000 0xfeffffeeee004080 0xbfffffff98387039 0x26fffffffe60e1c0

def z1251 : W := mkw 0x0020011000000000 0x0000800440000000 0xd8e003fc1e380035 0x0763800ff078e000

def z1252 : W := mkw 0xb7effbbb80000000 0xfadfbfeeee000000 0xb7efffff80000038 0x02dfbffffe000000

def z1253 : W := mkw 0x3100322000000000 0x00c400c880000000 0xbf003ffc00000030 0x06fc00fff0000000

def z1254 : W := mkw 0x81227bbb80000000 0xf20489eeee000000 0xaf003fff80000038 0x06bc00fffe000000

def z1255 : W := mkw 0x400004447ec58f48 0x0100001111fb163d 0x400000007fc78fc7 0xd900000001ff1e3f

def z1256 : W := mkw 0x400004447ffdbfda 0x0500001111fff6ff 0x400000007fffffc7 0xf900000001ffffff

def z1257 : W := mkw 0x35a037742a480e00 0x10d680ddd0a92038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z1258 : W := mkw 0x03061c2ea2c18b48 0x400c1870ba8b062d 0xe71e3c3fe1c78fde 0xdf9c78f0ff871e3f

def z1259 : W := mkw 0x0b161c2ea6d5ab48 0x442c5870ba9b56ad 0xef1e3c3fffffffdf 0xffbc78f0ffffffff

def z1260 : W := mkw 0x09121c2ea6448b40 0x00244870ba99122d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z1261 : W := mkw 0x81227bbb80000000 0xf20489eeee000000 0x98e03fff80000038 0x066380fffe000000

def z1262 : W := mkw 0x81227bbb800010d0 0xf20489eeee000043 0x80003fff800001f8 0x0a0000fffe000007

def z1263 : W := mkw 0xbffffbbb80810000 0xfaffffeeee020400 0xbfffffffe1c3803a 0x46ffffffff870e00

def z1264 : W := mkw 0x8872eb9b80000000 0x2221cbae6e000000 0x98f1ffff80000038 0x0663c7fffe000000

def z1265 : W := mkw 0x01021c2626c58b48 0x00040870989b162d 0xef1e3c3fe7c78fde 0xdfbc78f0ff9f1e3f

def z1266 : W := mkw 0x400004447b680e02 0x0100001111eda038 0x0000000018380e01 0x100000000060e038

def z1267 : W := mkw 0xbffffbbb84850000 0xfaffffeeee121400 0xbfffffff87c00038 0x06fffffffe1f0000

def z1268 : W := mkw 0xbdf9f3b980000000 0xbaf7e7cee6000000 0xbff1ffff80000038 0x06ffc7fffe000000

def z1269 : W := mkw 0x75a037747b680e02 0x11d680ddd1eda038 0x9fe03ffc1ff80e31 0x127f80fff07fe038

def z1270 : W := mkw 0x0b161c2ea6c58b48 0x402c5870ba9b162d 0xff1ffc3fffc7ffdf 0xfffc7ff0ffff1fff

def z1271 : W := mkw 0xbffffbbbd4166000 0xfeffffeeef505980 0xfffffffffe3ff03f 0xe7fffffffff8ffc0

def z1272 : W := mkw 0xbffffbbb85b52001 0xfeffffeeee16d480 0xffffffffe7ff803e 0xc7ffffffff9ffe00

def z1273 : W := mkw 0x7e9404447fed8f4a 0x01fa501111ffb63d 0x7ffe00007fff8fc7 0xddfff80001fffe3f

def z1274 : W := mkw 0x300b6ec328009d80 0x20c02dbb0ca00276 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z1275 : W := mkw 0xbffffbbb8497f185 0xfeffffeeee125fc6 0xbfffffff8007f1f8 0xeefffffffe001fc7

def z1276 : W := mkw 0xbffffbbb80000000 0xfaffffeeee000000 0x9fe1ffff80000038 0x027f87fffe000000

def z1277 : W := mkw 0x7edd84447fffff87 0x0dfb761111fffffe 0x7fffc0007fffffc7 0xfdffff0001ffffff

def z1278 : W := mkw 0x000004442a489fd8 0x0000001110a9227f 0x0000000000000fc0 0x180000000000003f

def z1279 : W := mkw 0xf4e9e3d1593a7493 0x1fd3a78f4564e9d2 0x10e1c3c018387021 0x2043870f0060e1c0

def z1280 : W := mkw 0x37ad333051a34001 0x18deb4ccc1468d00 0xbfee3ffc61c38032 0x46ffb8fff1870e00

def z1281 : W := mkw 0xc1227fffaa489fd6 0x330489fffea9227f 0x80003fff80000ff8 0x1a0000fffe00003f

def z1282 : W := mkw 0x8870c1dd8a081680 0x0221c3077628205a 0xd8f1c3ff9e3c7ffd 0xbf63c70ffe78f1ff

def z1283 : W := mkw 0x36cd800055b76001 0x0cdb36000156dd80 0x77efc0007ffff007 0xe1dfbf0001ffffc0

def z1284 : W := mkw 0x3df0b33000000000 0x10f7c2ccc0000000 0xbff1fffc00000030 0x06ffc7fff0000000

def z1285 : W := mkw 0x3cd9800055366000 0x04f366000154d980 0x7fffc0007ffff007 0xe5ffff0001ffffc0

def z1286 : W := mkw 0x748b6ec37802dd84 0xb9d22dbb0de00b76 0xf01fffc3f807ffef 0xffc07fff0fe01fff

def z1287 : W := mkw 0xbffffbbb841430d0 0xfeffffeeee1050c3 0xffffffff9e3c71fd 0xaffffffffe78f1c7

def z1288 : W := mkw 0xbffffbbb80008148 0xfaffffeeee000205 0xbfffffff800001f8 0x0efffffffe000007

def z1289 : W := mkw 0xbdfbfbbb80000000 0x32f7efeeee000000 0xbfffffff80000038 0x06fffffffe000000

def z1290 : W := mkw 0x75a937747b680e02 0xb9d6a4ddd1eda038 0xffe03ffc7ff80e37 0x17ff80fff1ffe038

def z1291 : W := mkw 0x35a0333050000000 0x10d680ccc1400000 0xffe03ffc78000037 0x07ff80fff1e00000

def z1292 : W := mkw 0x35a0333001600002 0x10d680ccc0058000 0xbfe03ffc01c00030 0x06ff80fff0070000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z9,z2,z3,z5,z6]),(1,[z7,z2,z3,z4,z5,z10]),(0,[z7,z2,z3,z4,z11,z5,z12]),(0,[z7,z2,z3,z4,z13,z5,z14]),(0,[z15,z7,z2,z3,z4,z5,z6])],[(0,[z16,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z17,z5,z6]),(0,[z7,z18,z2,z3,z4,z5,z6]),(0,[z7,z19,z2,z3,z4,z5,z6]),(0,[z20,z7,z2,z3,z4,z13,z5]),(0,[z7,z21,z2,z3,z4,z5,z22])],[(0,[z23,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z24]),(0,[z25,z7,z2,z3,z4,z5,z6]),(0,[z26,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z28,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z13,z5,z29]),(0,[z7,z8,z2,z3,z4,z5,z12])],[(0,[z30,z2,z31,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z32,z13,z5]),(0,[z7,z2,z3,z4,z5,z6,z33]),(1,[z2,z3,z34,z4,z5,z6]),(0,[z2,z3,z34,z4,z35,z5,z6]),(0,[z7,z36,z2,z3,z4,z5,z6])],[(0,[z37,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z3,z4,z4,z5,z6]),(0,[z7,z38,z2,z3,z4,z5,z6]),(0,[z7,z18,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z12,z39]),(0,[z7,z19,z2,z3,z4,z5,z12]),(0,[z40,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z41,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z42,z6])],[(0,[z7,z2,z3,z43,z4,z5,z6]),(0,[z44,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z45,z5,z6]),(0,[z7,z46,z2,z3,z4,z5,z6]),(0,[z7,z47,z2,z27,z3,z4,z5]),(0,[z48,z7,z2,z27,z3,z4,z5])],[(1,[z7,z2,z3,z4,z5,z49]),(0,[z7,z50,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z51,z6]),(0,[z40,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z52,z5,z6]),(0,[z7,z2,z53,z3,z4,z5,z6])]],
   [[(0,[z44,z7,z2,z3,z4,z5,z6]),(0,[z54,z7,z2,z3,z4,z13,z5]),(0,[z55,z7,z2,z3,z4,z5,z6]),(0,[z56,z7,z2,z27,z3,z4,z5])],[(0,[z57,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z58,z3,z4,z5]),(1,[z59,z7,z3,z4,z5,z6]),(0,[z60,z7,z2,z3,z4,z5,z6]),(0,[z44,z7,z9,z2,z3,z5,z6]),(1,[z7,z2,z3,z4,z5,z61]),(0,[z7,z2,z62,z3,z4,z5,z6]),(0,[z63,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z64,z3,z4,z5,z6])],[(0,[z65,z7,z2,z3,z4,z5,z6]),(0,[z66,z67,z7,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z13,z5,z68]),(0,[z69,z7,z2,z3,z4,z5,z6]),(0,[z7,z8,z2,z27,z3,z4,z5]),(1,[z44,z7,z70,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z71]),(0,[z7,z72,z9,z2,z3,z4,z5])],[(0,[z73,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z74]),(0,[z75,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z76,z5,z6]),(0,[z7,z2,z77,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z51,z12]),(0,[z78,z7,z3,z4,z13,z5,z6]),(0,[z79,z7,z2,z3,z4,z6,z80]),(0,[z7,z2,z3,z81,z4,z5,z6]),(0,[z82,z7,z2,z3,z4,z5,z6])],[(0,[z16,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z3,z83,z4,z5,z12]),(0,[z7,z2,z84,z3,z4,z5,z6]),(0,[z7,z50,z70,z3,z4,z5,z6]),(0,[z7,z18,z2,z27,z3,z4,z5]),(1,[z7,z8,z9,z2,z3,z5]),(0,[z44,z7,z2,z3,z4,z5,z12]),(1,[z7,z2,z3,z4,z5,z85]),(0,[z7,z2,z3,z4,z86,z5,z6]),(0,[z7,z2,z3,z87,z4,z5,z6]),(0,[z26,z7,z2,z88,z3,z5,z6])],[(0,[z7,z2,z3,z89,z4,z5,z6]),(0,[z7,z2,z3,z4,z90,z5,z6]),(0,[z91,z7,z2,z3,z4,z5,z6]),(0,[z92,z7,z2,z3,z4,z5,z12])],[(1,[z7,z2,z3,z4,z5,z93]),(0,[z7,z50,z2,z3,z4,z5,z94]),(0,[z7,z2,z3,z4,z5,z95,z6]),(0,[z7,z2,z96,z3,z4,z5,z6]),(0,[z7,z2,z97,z3,z4,z6,z80])],[(0,[z7,z2,z3,z4,z98,z5,z6]),(0,[z7,z2,z3,z99,z4,z5,z6]),(0,[z7,z2,z3,z4,z13,z13,z5]),(0,[z7,z2,z3,z100,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z80]),(0,[z7,z2,z3,z4,z101,z5,z6]),(0,[z7,z102,z2,z3,z4,z5,z6])]],
   [[(0,[z103,z7,z2,z3,z4,z5,z6])],[(0,[z104,z7,z2,z3,z4,z105,z5]),(0,[z7,z2,z3,z4,z106,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z107]),(0,[z108,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z109,z4,z5,z6])],[(0,[z16,z7,z2,z3,z83,z5,z6]),(0,[z110,z7,z2,z3,z4,z5,z6]),(0,[z54,z7,z2,z3,z35,z5,z6])],[(0,[z7,z111,z2,z3,z4,z5,z6]),(0,[z0,z7,z2,z3,z4,z112,z6]),(0,[z44,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z113,z3,z4,z5,z6]),(0,[z7,z21,z2,z3,z4,z5,z114]),(0,[z7,z2,z3,z4,z5,z6,z115]),(1,[z7,z2,z3,z4,z105,z116])],[(0,[z117,z7,z2,z3,z4,z5,z6]),(0,[z7,z118,z2,z3,z4,z5,z6]),(0,[z7,z119,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z120,z6]),(0,[z1,z7,z2,z3,z4,z5,z6]),(0,[z7,z50,z8,z3,z4,z5,z6]),(0,[z7,z2,z3,z121,z4,z5,z6]),(0,[z122,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z5,z80]),(0,[z7,z9,z2,z123,z3,z4,z5]),(0,[z7,z2,z3,z4,z124,z5,z6]),(0,[z69,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z125])],[(0,[z7,z2,z126,z3,z4,z127,z5]),(0,[z7,z2,z3,z4,z128,z29,z6]),(0,[z79,z7,z2,z3,z4,z13,z5]),(0,[z129,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z130,z5,z6]),(0,[z7,z2,z27,z3,z4,z112,z5]),(0,[z7,z131,z3,z4,z5,z6,z12]),(0,[z7,z9,z2,z3,z132,z4,z5])]],
   [[(0,[z133,z7,z2,z3,z4,z5,z6]),(0,[z134,z7,z2,z3,z4,z5,z6]),(0,[z7,z135,z2,z3,z4,z5,z6]),(0,[z104,z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z136,z5,z6]),(0,[z79,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z5,z22])],[(0,[z7,z137,z2,z3,z4,z5,z6]),(0,[z1,z7,z2,z3,z4,z5,z12]),(0,[z0,z7,z2,z3,z4,z29,z6]),(0,[z7,z2,z138,z3,z4,z5,z6]),(0,[z7,z2,z139,z3,z4,z5,z6]),(0,[z7,z2,z97,z3,z4,z13,z5]),(0,[z7,z2,z140,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z5,z115])],[(0,[z7,z2,z3,z4,z141,z5,z6]),(0,[z7,z2,z142,z3,z4,z5,z6]),(0,[z7,z2,z143,z3,z4,z5,z6]),(0,[z144,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z145,z6]),(0,[z54,z26,z7,z2,z3,z5,z6])],[(1,[z7,z2,z3,z146,z4,z6]),(0,[z147,z7,z9,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z148,z6]),(0,[z7,z2,z3,z4,z5,z5,z6]),(1,[z149,z2,z3,z4,z5,z68]),(1,[z7,z2,z150,z3,z5,z6])],[(0,[z151,z2,z31,z3,z4,z5,z6])],[(0,[z152,z7,z2,z3,z4,z5,z29]),(0,[z7,z9,z2,z3,z4,z153,z5]),(0,[z7,z9,z2,z3,z4,z5,z154]),(0,[z7,z2,z143,z3,z4,z5,z12]),(0,[z7,z155,z2,z3,z4,z5,z6]),(0,[z7,z2,z156,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z49]),(0,[z7,z2,z3,z4,z157,z5,z6]),(0,[z7,z2,z3,z158,z4,z13,z5]),(0,[z66,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z159,z6]),(0,[z7,z119,z2,z27,z3,z4,z5])]],
   [[(0,[z2,z58,z3,z83,z4,z5,z6]),(0,[z7,z131,z2,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z160,z5,z6]),(0,[z7,z2,z3,z4,z5,z161,z6])],[(0,[z7,z162,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z163,z6]),(0,[z7,z164,z2,z3,z4,z5,z6]),(0,[z149,z104,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z165]),(0,[z7,z8,z2,z166,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z61]),(0,[z7,z2,z3,z4,z5,z12,z115]),(0,[z7,z2,z3,z158,z4,z5,z6]),(0,[z54,z7,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z167])],[(0,[z7,z2,z3,z4,z5,z6,z168]),(0,[z7,z131,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z169]),(0,[z48,z7,z170,z2,z3,z4,z6])],[(0,[z66,z7,z2,z3,z4,z5,z12]),(0,[z79,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z27,z97,z3,z4,z5]),(0,[z171,z7,z2,z3,z4,z5,z6])],[(0,[z7,z7,z2,z3,z4,z5,z6]),(0,[z172,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z173,z4,z5,z6]),(0,[z174,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z85]),(0,[z7,z2,z3,z4,z13,z5,z175]),(0,[z7,z2,z3,z4,z5,z6,z114]),(0,[z7,z2,z140,z27,z3,z4,z5])],[(0,[z7,z2,z3,z176,z4,z5,z6]),(0,[z177,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z178,z3,z4,z153,z5]),(0,[z7,z2,z3,z4,z5,z179,z6]),(0,[z7,z2,z143,z27,z3,z4,z5])],[(0,[z180,z7,z2,z3,z4,z5,z6]),(0,[z7,z50,z3,z4,z181,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z182]),(0,[z7,z2,z183,z3,z4,z5,z6]),(0,[z7,z131,z2,z3,z4,z5,z12]),(1,[z7,z2,z88,z35,z5,z6]),(0,[z7,z2,z3,z4,z5,z184,z6]),(0,[z7,z2,z27,z3,z4,z185,z5])],[(0,[z7,z2,z3,z4,z186,z5,z6]),(1,[z7,z187,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z188,z5,z6]),(0,[z189,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z123,z3,z4,z13,z5]),(0,[z7,z190,z2,z3,z4,z5,z6]),(0,[z7,z2,z191,z3,z4,z5,z6])]],
   [[(0,[z192,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z193,z5,z6]),(0,[z79,z66,z7,z2,z3,z4,z6]),(0,[z48,z7,z2,z123,z3,z4,z5]),(0,[z194,z7,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z105,z5])],[(0,[z7,z2,z3,z195,z4,z5,z6]),(0,[z7,z2,z196,z3,z4,z5,z6]),(0,[z197,z7,z2,z3,z4,z5,z6]),(0,[z7,z198,z2,z3,z4,z5,z6]),(0,[z189,z7,z2,z3,z4,z5,z6]),(0,[z7,z3,z4,z128,z5,z154,z6]),(0,[z7,z199,z2,z3,z4,z5,z6]),(0,[z7,z2,z123,z3,z4,z5,z6])],[(0,[z7,z2,z3,z200,z4,z5,z6]),(0,[z7,z2,z3,z4,z201,z5,z6]),(0,[z202,z7,z2,z3,z4,z5,z6]),(0,[z59,z7,z3,z4,z5,z29,z6]),(0,[z7,z2,z3,z203,z4,z5,z6]),(0,[z7,z18,z2,z3,z4,z5,z204]),(0,[z7,z2,z3,z4,z5,z6,z205]),(0,[z7,z2,z3,z4,z206,z5,z6]),(1,[z7,z2,z97,z4,z207,z6]),(0,[z7,z2,z27,z3,z4,z5,z114]),(0,[z66,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z3,z4,z208,z5,z6])],[(1,[z7,z2,z3,z4,z209,z6]),(0,[z210,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z211,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z212,z6]),(0,[z213,z7,z2,z3,z4,z128,z6]),(0,[z7,z2,z3,z4,z5,z214,z6]),(0,[z7,z2,z215,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z216,z5,z6]),(0,[z7,z2,z3,z4,z13,z5,z217]),(0,[z7,z2,z3,z4,z5,z6,z218]),(0,[z7,z2,z3,z4,z5,z154,z12]),(0,[z7,z2,z3,z4,z5,z6,z219])],[(0,[z151,z7,z31,z3,z4,z5,z6]),(0,[z7,z131,z2,z27,z3,z4,z5]),(0,[z7,z2,z123,z3,z4,z5,z12])],[(0,[z7,z2,z3,z4,z5,z220,z80])],[(0,[z7,z2,z3,z4,z221,z5,z6]),(0,[z7,z2,z3,z4,z5,z222,z6]),(0,[z7,z2,z3,z4,z5,z223,z6]),(0,[z7,z224,z2,z3,z4,z5,z6]),(0,[z7,z225,z2,z3,z4,z5,z6])]],
   [[(0,[z7,z2,z226,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z227,z5,z6])],[(0,[z228,z7,z2,z3,z4,z5,z6]),(0,[z7,z229,z2,z3,z4,z5,z6]),(0,[z230,z7,z2,z3,z4,z5,z6]),(0,[z7,z231,z2,z3,z4,z5,z6]),(0,[z7,z50,z2,z3,z4,z13,z5]),(0,[z7,z232,z2,z3,z4,z5,z6])],[(0,[z233,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z234])],[(0,[z7,z2,z3,z4,z5,z6,z235]),(0,[z7,z50,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z236,z5,z6]),(0,[z7,z2,z88,z3,z4,z13,z5]),(0,[z237,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z238,z5,z6]),(0,[z7,z2,z3,z4,z5,z239,z6])],[(0,[z7,z240,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z5,z29]),(0,[z7,z2,z3,z4,z5,z12,z182]),(0,[z26,z7,z2,z4,z35,z5,z6]),(0,[z7,z2,z3,z4,z241,z5,z6]),(0,[z7,z2,z123,z27,z3,z4,z5])],[(0,[z242,z7,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z80]),(1,[z7,z2,z3,z243,z5,z6])],[(0,[z7,z2,z244,z3,z4,z5,z6]),(0,[z7,z72,z2,z3,z4,z5,z6]),(0,[z245,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z246]),(0,[z7,z247,z2,z3,z4,z13,z5])],[(0,[z7,z2,z3,z4,z127,z13,z5]),(0,[z7,z9,z2,z3,z4,z112,z5]),(0,[z7,z2,z3,z4,z248,z5,z6]),(0,[z249,z7,z2,z3,z4,z5,z6]),(0,[z7,z50,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z250,z6]),(0,[z251,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z252,z3,z4,z5,z6])]],
   [[(0,[z253,z7,z2,z3,z4,z5,z6]),(0,[z7,z18,z2,z4,z181,z5,z6]),(0,[z7,z2,z3,z4,z5,z22,z12]),(0,[z66,z7,z2,z3,z132,z5,z6])],[(0,[z7,z2,z3,z4,z127,z5,z6]),(0,[z7,z2,z3,z4,z5,z254,z6]),(0,[z7,z2,z3,z4,z13,z5,z255]),(0,[z256,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z257,z3,z4,z5,z6])],[(0,[z7,z258,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z259,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z260]),(1,[z7,z9,z2,z3,z4,z5])],[(0,[z7,z2,z31,z3,z4,z13,z5]),(0,[z7,z261,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z127,z5,z12]),(0,[z7,z3,z4,z262,z5,z29,z6]),(0,[z44,z7,z2,z3,z4,z5,z263]),(0,[z7,z2,z264,z3,z4,z5,z6]),(0,[z7,z2,z88,z3,z35,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z265])],[(0,[z7,z50,z2,z27,z3,z4,z5]),(1,[z7,z2,z3,z4,z5,z254]),(0,[z7,z9,z2,z3,z4,z128,z5]),(0,[z7,z2,z3,z4,z13,z5,z266]),(0,[z7,z2,z3,z267,z4,z5,z6]),(0,[z268,z7,z2,z3,z4,z5,z6]),(0,[z48,z7,z2,z3,z4,z5,z6])],[(0,[z7,z269,z2,z3,z4,z5,z6]),(0,[z67,z2,z58,z3,z4,z5,z6]),(0,[z149,z2,z3,z4,z5,z68,z6]),(0,[z7,z2,z3,z4,z5,z270,z6])]],
   [[(1,[z7,z50,z4,z181,z5,z6]),(0,[z7,z2,z3,z4,z13,z207,z5]),(0,[z7,z2,z3,z4,z5,z271,z6]),(0,[z48,z7,z2,z3,z4,z5,z116])],[(0,[z151,z7,z2,z3,z4,z209,z6]),(0,[z37,z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z272,z6]),(0,[z7,z2,z27,z3,z4,z181,z5]),(0,[z7,z9,z2,z273,z3,z4,z5])],[(0,[z274,z7,z2,z3,z4,z5,z6]),(0,[z67,z7,z9,z2,z3,z4,z5]),(1,[z7,z2,z3,z4,z5,z94]),(1,[z7,z2,z3,z4,z5,z275]),(0,[z276,z7,z2,z3,z4,z5,z6]),(0,[z48,z7,z2,z3,z4,z5,z12]),(0,[z7,z21,z9,z2,z3,z4,z5])],[(0,[z277,z7,z2,z3,z4,z5,z6]),(0,[z2,z3,z83,z4,z127,z5,z6]),(0,[z16,z7,z2,z3,z4,z5,z33]),(0,[z7,z9,z131,z2,z3,z4,z5]),(0,[z7,z2,z278,z3,z4,z35,z5]),(0,[z7,z2,z3,z4,z5,z6,z279]),(1,[z7,z2,z3,z4,z208,z5])],[(0,[z280,z7,z2,z3,z4,z5,z6]),(0,[z7,z70,z3,z4,z153,z5,z6]),(0,[z7,z281,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z282]),(0,[z7,z247,z2,z3,z4,z154,z6]),(0,[z7,z247,z3,z4,z128,z5,z6]),(0,[z7,z2,z3,z4,z283,z5,z6]),(1,[z78,z7,z3,z4,z13,z5]),(0,[z284,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z285])],[(0,[z7,z2,z3,z286,z4,z5,z6])],[(0,[z287,z7,z2,z3,z4,z5,z6]),(0,[z288,z2,z58,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z29,z6]),(0,[z7,z2,z289,z3,z4,z5,z6]),(0,[z7,z2,z290,z3,z4,z5,z6]),(0,[z291,z7,z2,z3,z4,z5,z6]),(0,[z20,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z132,z4,z13,z5]),(0,[z7,z292,z2,z3,z4,z5,z6])],[(0,[z147,z7,z2,z3,z4,z5,z6]),(1,[z152,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z275,z6]),(0,[z293,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z13,z5,z154]),(0,[z54,z7,z2,z88,z4,z5,z6])]],
   [[(0,[z16,z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z6,z294]),(0,[z7,z21,z2,z4,z5,z6,z114])],[(0,[z7,z2,z3,z4,z32,z5,z6]),(0,[z288,z7,z9,z2,z3,z4,z5]),(0,[z7,z2,z295,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z296]),(0,[z297,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z27,z3,z4,z298,z5])],[(0,[z7,z2,z3,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z299,z5,z6]),(0,[z7,z2,z3,z4,z300,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z114])],[(0,[z7,z2,z3,z4,z301,z5,z6]),(0,[z7,z2,z3,z302,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z303,z6]),(0,[z304,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z305,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z32,z5,z12]),(0,[z7,z2,z3,z4,z5,z6,z306]),(0,[z7,z2,z3,z4,z5,z307,z6]),(0,[z54,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z308,z4,z5,z6])],[(0,[z1,z7,z2,z3,z4,z29,z6])],[(0,[z309,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z310,z6]),(0,[z7,z2,z3,z4,z5,z311,z6]),(0,[z7,z2,z3,z4,z312,z5,z6])]],
   [[(0,[z213,z7,z2,z3,z4,z5,z61])],[(1,[z7,z2,z4,z5,z313,z6]),(0,[z7,z2,z314,z3,z4,z5,z6]),(0,[z54,z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z13,z105,z5])],[(0,[z7,z9,z2,z3,z4,z32,z5]),(0,[z0,z2,z3,z4,z112,z5,z6]),(0,[z315,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z316,z3,z4,z5]),(0,[z7,z2,z3,z4,z105,z5,z6])],[(0,[z7,z2,z3,z4,z128,z112,z6]),(0,[z7,z2,z3,z4,z5,z310,z12]),(0,[z7,z2,z3,z5,z51,z6,z12]),(0,[z7,z9,z2,z3,z4,z35,z5]),(1,[z7,z21,z2,z4,z5,z114]),(0,[z7,z2,z3,z132,z4,z185,z6]),(0,[z7,z2,z3,z4,z5,z317,z6])],[(0,[z213,z151,z7,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z13,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z318]),(0,[z7,z2,z126,z3,z4,z5,z6]),(0,[z26,z7,z2,z70,z3,z5,z6]),(0,[z7,z2,z3,z4,z319,z5,z6])],[(0,[z7,z2,z320,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z120]),(0,[z7,z8,z2,z321,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z12,z294]),(0,[z7,z2,z3,z4,z13,z5,z116]),(0,[z322,z7,z2,z3,z4,z5,z6])],[(0,[z7,z323,z2,z3,z4,z5,z6])]],
   [[(0,[z7,z187,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z324]),(0,[z0,z7,z2,z3,z4,z13,z5]),(0,[z325,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z326,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z13,z5,z12]),(0,[z54,z7,z2,z27,z3,z4,z5]),(0,[z327,z7,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z328,z6])],[(0,[z7,z30,z2,z3,z4,z13,z5]),(0,[z149,z7,z21,z2,z3,z4,z5]),(0,[z7,z2,z27,z226,z3,z4,z5]),(0,[z78,z7,z131,z3,z4,z5,z6]),(0,[z7,z329,z3,z4,z35,z5,z6]),(0,[z7,z2,z330,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z331,z6]),(0,[z7,z170,z2,z3,z4,z6,z116])],[(0,[z332,z7,z2,z3,z4,z5,z6]),(0,[z333,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z334,z5,z6]),(1,[z230,z7,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z94]),(0,[z7,z2,z335,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z336,z6]),(0,[z7,z2,z3,z4,z5,z12,z306]),(0,[z337,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z338]),(1,[z7,z2,z339,z3,z4,z5])],[(0,[z7,z2,z3,z4,z262,z5,z6]),(0,[z7,z9,z2,z70,z3,z4,z5])],[(0,[z7,z2,z3,z4,z340,z5,z6]),(1,[z110,z7,z2,z3,z5,z6]),(0,[z7,z8,z2,z70,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z341,z6]),(0,[z7,z2,z342,z3,z4,z5,z6])],[(0,[z343,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z344,z5,z6]),(0,[z7,z345,z2,z3,z4,z5,z6]),(0,[z7,z50,z2,z3,z346,z5,z6]),(0,[z7,z2,z150,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z255,z6]),(0,[z7,z2,z97,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z159])],[(0,[z347,z7,z31,z3,z4,z5,z6]),(0,[z348,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z349,z3,z4,z5,z6]),(0,[z79,z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z27,z3,z5,z175,z6])]],
   [[(0,[z7,z2,z3,z4,z350,z5,z6]),(0,[z7,z18,z50,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z351,z5,z6])],[(0,[z37,z7,z2,z4,z207,z5,z6]),(0,[z2,z58,z3,z4,z32,z5,z6]),(0,[z352,z7,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z181,z5]),(0,[z7,z2,z27,z3,z4,z208,z5])],[(0,[z353,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z354,z3,z4,z5,z6]),(0,[z37,z2,z3,z4,z32,z5,z6]),(0,[z7,z2,z355,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z356,z29]),(0,[z7,z18,z226,z3,z4,z5,z6]),(0,[z7,z2,z97,z3,z4,z5,z12]),(0,[z297,z7,z9,z2,z3,z4,z5]),(0,[z48,z7,z2,z3,z4,z105,z6])],[(0,[z7,z2,z3,z357,z4,z5,z6]),(0,[z59,z7,z2,z3,z4,z5,z6]),(1,[z358,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z359])],[(1,[z7,z2,z3,z4,z360,z6]),(0,[z7,z2,z3,z4,z5,z361,z6]),(0,[z362,z7,z2,z3,z4,z5,z6]),(0,[z7,z363,z2,z3,z4,z5,z6])],[(0,[z7,z2,z364,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z12,z217]),(1,[z7,z2,z3,z4,z13,z5]),(0,[z365,z7,z2,z3,z4,z5,z6])],[(0,[z366,z7,z2,z3,z4,z5,z6]),(0,[z347,z2,z3,z4,z5,z29,z6]),(0,[z7,z2,z3,z4,z367,z5,z6]),(0,[z7,z2,z3,z4,z368,z5,z6]),(0,[z44,z7,z2,z70,z3,z5,z6]),(1,[z189,z7,z2,z3,z4,z5]),(0,[z213,z7,z247,z3,z4,z5,z6]),(0,[z369,z7,z9,z2,z3,z4,z5])],[(1,[z7,z2,z3,z4,z5,z6]),(0,[z151,z7,z2,z3,z4,z5,z93]),(0,[z370,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z371,z5,z6]),(0,[z7,z2,z3,z185,z5,z6,z14]),(0,[z7,z2,z372,z3,z4,z5,z6])]],
   [[(0,[z373,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z374,z6]),(0,[z7,z2,z3,z5,z175,z6,z115]),(0,[z7,z2,z375,z27,z3,z4,z5]),(0,[z7,z2,z3,z4,z376,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z93]),(0,[z7,z2,z364,z3,z4,z127,z5]),(0,[z213,z7,z2,z3,z4,z13,z5]),(1,[z7,z2,z3,z5,z51,z6]),(0,[z7,z377,z2,z3,z4,z5,z6]),(0,[z7,z378,z2,z3,z4,z5,z6]),(0,[z7,z2,z123,z3,z4,z105,z5])],[(0,[z7,z379,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z380,z6]),(1,[z7,z2,z3,z4,z5,z12])],[(0,[z347,z30,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z58,z3,z4,z5]),(0,[z67,z7,z2,z3,z4,z13,z5]),(0,[z7,z381,z2,z3,z4,z5,z6]),(0,[z7,z21,z2,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z382,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z383])],[(0,[z7,z2,z3,z4,z384,z5,z6]),(0,[z7,z9,z247,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z385,z5,z6]),(0,[z67,z7,z2,z3,z4,z5,z6]),(0,[z386,z7,z2,z3,z4,z5,z6]),(0,[z79,z7,z2,z3,z4,z207,z6]),(0,[z7,z21,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z14])],[(0,[z2,z3,z4,z5,z68,z6,z217]),(1,[z44,z7,z9,z2,z3,z5]),(0,[z7,z2,z70,z3,z35,z5,z6]),(0,[z387,z7,z2,z3,z4,z5,z6]),(0,[z388,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z64,z3,z4,z5]),(1,[z7,z2,z27,z3,z5,z175])]],
   [[(0,[z7,z2,z389,z3,z4,z5,z6]),(1,[z79,z7,z2,z4,z6,z80]),(0,[z7,z2,z27,z53,z3,z4,z5])],[(0,[z0,z7,z9,z2,z3,z4,z5]),(0,[z66,z7,z2,z3,z4,z6,z14]),(0,[z7,z2,z3,z4,z5,z6,z390])],[(0,[z7,z30,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z391,z6]),(0,[z392,z7,z2,z3,z4,z5,z6]),(0,[z67,z7,z2,z3,z4,z5,z12]),(0,[z149,z7,z9,z2,z3,z4,z5]),(1,[z7,z2,z27,z3,z4,z5])],[(0,[z288,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z393,z13,z5]),(0,[z7,z2,z3,z4,z5,z6,z394])],[(1,[z7,z2,z3,z4,z5,z395]),(0,[z396,z7,z2,z3,z4,z5,z6]),(0,[z288,z7,z2,z4,z32,z5,z6]),(0,[z7,z397,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z5,z14])],[(0,[z288,z7,z2,z3,z4,z5,z6]),(0,[z7,z398,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z399,z4,z5,z6]),(0,[z7,z2,z226,z3,z4,z5,z6]),(0,[z26,z7,z2,z3,z153,z5,z6]),(0,[z400,z7,z2,z3,z4,z13,z5]),(0,[z401,z7,z2,z3,z4,z35,z6]),(0,[z7,z2,z3,z4,z5,z402,z14])],[(1,[z288,z2,z58,z4,z5,z6]),(0,[z149,z7,z2,z3,z4,z5,z217]),(0,[z403,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z404]),(0,[z7,z2,z3,z4,z5,z6,z405])],[(0,[z400,z7,z2,z3,z4,z5,z6]),(0,[z406,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z313,z6]),(0,[z213,z7,z2,z3,z4,z154,z6]),(0,[z7,z2,z407,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z408]),(1,[z7,z9,z2,z27,z3,z5])]],
   [[(0,[z16,z7,z2,z3,z127,z5,z6]),(0,[z7,z2,z3,z4,z409,z13,z5]),(0,[z7,z2,z88,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z185,z5,z6])],[(0,[z288,z7,z2,z3,z4,z5,z12]),(0,[z67,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z226,z3,z4,z5,z12]),(0,[z7,z9,z2,z226,z3,z4,z5]),(0,[z7,z21,z2,z27,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z410,z6]),(0,[z7,z2,z3,z4,z5,z411,z6])],[(0,[z151,z7,z2,z3,z4,z360,z6]),(0,[z7,z2,z3,z4,z409,z5,z6]),(1,[z7,z155,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z412])],[(0,[z151,z7,z2,z3,z4,z13,z5]),(0,[z413,z7,z2,z3,z4,z5,z6]),(0,[z7,z247,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z414,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z22])],[(0,[z7,z2,z3,z415,z4,z5,z6]),(0,[z7,z2,z88,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z12,z14]),(0,[z7,z2,z3,z4,z185,z5,z12]),(0,[z7,z2,z3,z4,z416,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z115])],[(0,[z7,z2,z3,z4,z5,z6,z417]),(0,[z7,z418,z9,z2,z3,z4,z5]),(0,[z392,z7,z2,z27,z3,z4,z5])],[(0,[z7,z2,z27,z3,z4,z5,z68]),(0,[z7,z2,z3,z4,z5,z6,z419]),(0,[z7,z2,z3,z420,z4,z5,z6])],[(0,[z421,z7,z2,z3,z4,z5,z6]),(0,[z67,z7,z2,z3,z83,z5,z6]),(0,[z230,z7,z2,z4,z5,z29,z6]),(0,[z48,z104,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z181,z13,z5]),(0,[z422,z213,z2,z3,z4,z5,z6]),(0,[z7,z247,z2,z3,z4,z5,z12]),(0,[z7,z423,z2,z3,z5,z6,z12]),(0,[z7,z2,z3,z4,z424,z13,z5])]],
   [[(0,[z288,z7,z2,z27,z3,z4,z5]),(0,[z7,z247,z2,z3,z4,z5,z425]),(0,[z7,z2,z3,z4,z426,z5,z6])],[(0,[z7,z2,z31,z3,z4,z5,z6]),(0,[z7,z2,z427,z3,z4,z5,z6]),(0,[z428,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z153,z13,z5]),(0,[z7,z2,z3,z4,z5,z429,z6]),(0,[z7,z430,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z431,z5,z6]),(0,[z7,z432,z2,z3,z4,z5,z6])],[(0,[z7,z2,z433,z3,z4,z5,z6]),(0,[z434,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z68,z6]),(0,[z7,z2,z4,z35,z181,z5,z6]),(0,[z7,z2,z435,z3,z4,z5,z6]),(0,[z213,z7,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z436])],[(0,[z151,z7,z30,z3,z4,z5,z6]),(0,[z2,z3,z4,z112,z5,z29,z6]),(0,[z7,z2,z27,z3,z4,z13,z5])],[(0,[z437,z7,z2,z3,z4,z5,z6]),(0,[z54,z7,z2,z4,z181,z5,z6]),(0,[z7,z2,z316,z3,z4,z5,z80]),(0,[z438,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z439]),(0,[z327,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z31,z3,z4,z5,z12]),(0,[z440,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z441]),(0,[z7,z2,z3,z442,z4,z5,z6]),(0,[z7,z50,z2,z3,z4,z5,z443]),(0,[z7,z2,z3,z4,z5,z444,z6]),(0,[z7,z2,z3,z4,z35,z13,z5])],[(0,[z7,z2,z3,z4,z5,z68,z12]),(0,[z7,z2,z445,z3,z4,z5,z6]),(0,[z7,z247,z2,z27,z3,z4,z5]),(0,[z7,z2,z3,z146,z4,z35,z6]),(0,[z7,z9,z2,z97,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z402,z6])],[(1,[z7,z2,z3,z4,z5,z380]),(0,[z446,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z447]),(0,[z7,z448,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z449,z4,z5,z6])]],
   [[(0,[z151,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z450,z6]),(0,[z66,z7,z2,z3,z5,z6,z14]),(0,[z7,z2,z451,z3,z4,z5,z6]),(0,[z452,z7,z2,z3,z4,z5,z6])],[(1,[z151,z31,z3,z4,z5,z6]),(0,[z151,z7,z3,z4,z128,z5,z6]),(0,[z7,z453,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z127,z5]),(0,[z1,z2,z3,z4,z5,z29,z6]),(1,[z7,z2,z3,z5,z454,z6]),(1,[z7,z2,z166,z4,z5,z6]),(0,[z7,z2,z3,z4,z455,z5,z6]),(0,[z456,z7,z2,z3,z4,z5,z6]),(0,[z457,z7,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z185,z5]),(0,[z458,z7,z2,z3,z4,z5,z6])],[(0,[z104,z2,z3,z4,z5,z6,z217]),(0,[z7,z2,z459,z3,z4,z5,z6]),(0,[z7,z2,z3,z460,z4,z5,z6]),(0,[z461,z7,z2,z3,z4,z5,z6]),(0,[z462,z7,z2,z3,z4,z5,z6]),(0,[z7,z463,z2,z3,z4,z5,z6])],[(0,[z1,z7,z2,z3,z4,z112,z6]),(0,[z7,z2,z123,z3,z4,z5,z114]),(0,[z7,z2,z3,z132,z4,z5,z6]),(1,[z7,z2,z3,z132,z185,z6])],[(0,[z7,z2,z31,z27,z3,z4,z5]),(0,[z464,z7,z2,z3,z4,z5,z6]),(0,[z66,z16,z7,z2,z3,z5,z6]),(0,[z104,z7,z21,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z465,z6]),(0,[z466,z7,z2,z3,z4,z5,z6]),(1,[z66,z7,z2,z3,z6,z14])],[(0,[z7,z2,z467,z3,z4,z5,z6])],[(0,[z297,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z143,z70,z3,z4,z5]),(0,[z7,z2,z329,z3,z4,z5,z6]),(0,[z26,z7,z2,z3,z5,z175,z6]),(0,[z468,z7,z2,z3,z4,z5,z6])],[(0,[z469,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z270]),(0,[z7,z2,z3,z132,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z12,z116]),(1,[z7,z2,z278,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z470,z6])]],
   [[(0,[z37,z7,z2,z58,z4,z5,z6]),(1,[z7,z9,z2,z3,z35,z5]),(0,[z7,z2,z27,z27,z3,z4,z5]),(0,[z471,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z472,z5,z6]),(0,[z7,z2,z473,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z246]),(0,[z7,z2,z3,z4,z5,z12,z12]),(0,[z7,z2,z3,z4,z13,z5,z474]),(1,[z7,z2,z3,z4,z5,z475]),(0,[z7,z476,z2,z3,z4,z185,z5]),(0,[z7,z9,z2,z342,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z477,z6]),(1,[z7,z2,z3,z346,z5,z6]),(0,[z297,z7,z2,z3,z4,z5,z12]),(2,[z7,z423,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z6,z478]),(0,[z369,z7,z2,z3,z4,z5,z6]),(0,[z7,z479,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z480,z5,z6])],[(0,[z151,z7,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z112,z13,z5]),(0,[z7,z481,z2,z3,z4,z5,z6]),(0,[z7,z482,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z483,z5,z6]),(0,[z484,z7,z2,z3,z4,z5,z6]),(0,[z461,z7,z2,z27,z3,z4,z5])],[(0,[z7,z8,z2,z3,z5,z175,z6])],[(0,[z7,z2,z485,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z29]),(0,[z149,z7,z2,z3,z4,z5,z68]),(0,[z486,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z105,z5,z116])]],
   [[(0,[z2,z31,z3,z4,z5,z29,z6]),(0,[z487,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z395,z6]),(0,[z7,z2,z3,z4,z5,z488,z6]),(0,[z7,z2,z3,z4,z5,z29,z6]),(0,[z7,z2,z3,z4,z128,z13,z5]),(0,[z7,z481,z2,z3,z4,z5,z12]),(0,[z7,z2,z27,z3,z4,z5,z175])],[(0,[z7,z2,z3,z4,z5,z6,z489]),(0,[z7,z2,z490,z3,z4,z5,z6]),(0,[z491,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z178,z3,z4,z5]),(0,[z7,z2,z3,z4,z105,z5,z12]),(0,[z297,z7,z2,z27,z3,z4,z5])],[(0,[z7,z492,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z493]),(0,[z7,z2,z3,z4,z5,z6,z217]),(0,[z494,z7,z2,z3,z4,z5,z6]),(0,[z7,z224,z2,z3,z4,z35,z5]),(0,[z7,z2,z3,z4,z495,z5,z6]),(0,[z496,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z497]),(0,[z498,z7,z2,z3,z4,z5,z6])],[(1,[z67,z2,z3,z127,z5,z6]),(0,[z7,z499,z2,z3,z4,z5,z6]),(0,[z7,z226,z3,z4,z181,z5,z6]),(0,[z7,z2,z3,z500,z4,z5,z6]),(0,[z7,z2,z3,z4,z501,z5,z6]),(0,[z7,z2,z27,z3,z4,z4,z5]),(0,[z7,z2,z502,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z29,z12]),(0,[z7,z2,z3,z4,z5,z6,z503]),(0,[z149,z7,z2,z3,z4,z13,z5]),(1,[z7,z2,z3,z4,z5,z263]),(1,[z7,z247,z3,z4,z128,z6]),(0,[z7,z2,z3,z4,z5,z175,z6])],[(0,[z7,z2,z3,z4,z5,z504,z6]),(0,[z0,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z505,z3,z4,z5,z6]),(0,[z189,z7,z2,z70,z3,z4,z5]),(0,[z7,z506,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z507,z5,z6])],[(0,[z7,z30,z2,z3,z4,z5,z6]),(0,[z149,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z13,z5,z341]),(0,[z7,z2,z3,z4,z5,z220,z6]),(0,[z7,z9,z2,z3,z4,z508,z5])],[(0,[z7,z2,z3,z4,z509,z5,z6]),(0,[z44,z7,z2,z3,z5,z175,z6]),(0,[z78,z7,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z510,z6])]],
   [[(0,[z7,z2,z244,z3,z4,z32,z5]),(0,[z7,z2,z3,z4,z511,z5,z6]),(0,[z7,z2,z375,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z5,z217]),(0,[z7,z2,z3,z4,z5,z175,z12]),(0,[z7,z2,z4,z5,z22,z6,z114])],[(0,[z0,z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z512,z6]),(0,[z7,z2,z3,z321,z4,z5,z6]),(0,[z44,z7,z2,z3,z4,z5,z10]),(0,[z7,z2,z3,z4,z513,z13,z5]),(0,[z7,z2,z3,z4,z13,z5,z80])],[(0,[z7,z514,z2,z3,z4,z5,z6]),(0,[z7,z30,z2,z3,z4,z5,z12]),(0,[z515,z7,z2,z3,z4,z5,z6]),(0,[z67,z7,z2,z3,z127,z5,z6]),(0,[z7,z2,z3,z4,z112,z154,z6]),(0,[z7,z2,z516,z3,z4,z5,z6]),(0,[z149,z7,z2,z3,z4,z5,z12]),(0,[z7,z517,z2,z3,z4,z5,z6]),(0,[z518,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z35,z5,z175,z6]),(0,[z7,z2,z3,z4,z5,z519,z6]),(0,[z7,z2,z3,z4,z185,z5,z475])],[(0,[z7,z2,z3,z4,z513,z5,z6]),(0,[z7,z520,z2,z3,z4,z5,z6]),(0,[z7,z8,z226,z3,z4,z5,z6]),(0,[z7,z2,z521,z3,z4,z5,z6])],[(0,[z79,z288,z7,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z522,z6]),(0,[z7,z18,z2,z226,z4,z5,z6]),(0,[z7,z2,z339,z3,z4,z5,z6])],[(0,[z7,z2,z3,z523,z4,z5,z6]),(0,[z110,z7,z2,z3,z5,z29,z6]),(0,[z104,z7,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z13,z5,z115]),(0,[z7,z2,z3,z4,z5,z6,z524]),(0,[z7,z9,z170,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z525,z5,z6]),(0,[z7,z2,z166,z3,z4,z5,z6])],[(0,[z347,z151,z2,z3,z4,z5,z6]),(0,[z422,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z526]),(0,[z7,z2,z4,z207,z5,z6,z80]),(0,[z7,z2,z3,z4,z5,z527,z6])]],
   [[(0,[z0,z7,z2,z27,z3,z4,z5]),(0,[z528,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z70,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z5,z6,z529]),(1,[z7,z476,z2,z3,z4,z5])],[(0,[z530,z7,z2,z3,z4,z5,z6]),(0,[z7,z30,z2,z27,z3,z4,z5]),(0,[z531,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z532]),(0,[z7,z9,z2,z3,z4,z127,z5]),(1,[z7,z2,z3,z4,z5,z33]),(0,[z149,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z533,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z534,z5,z6]),(0,[z535,z7,z2,z3,z4,z5,z6]),(0,[z536,z7,z2,z3,z4,z13,z5]),(0,[z7,z418,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z537,z4,z5,z6]),(0,[z7,z2,z538,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z539,z5,z6]),(0,[z7,z2,z70,z3,z4,z5,z6]),(0,[z213,z358,z2,z3,z4,z5,z6]),(0,[z7,z3,z4,z13,z5,z6,z12]),(0,[z540,z7,z2,z3,z4,z5,z6])],[(0,[z7,z30,z2,z3,z4,z5,z395]),(0,[z7,z2,z3,z4,z541,z5,z6]),(0,[z7,z2,z542,z3,z4,z5,z6])],[(0,[z7,z2,z27,z3,z83,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z266])],[(0,[z347,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z3,z543,z4,z5,z6]),(0,[z7,z50,z2,z4,z181,z5,z6]),(0,[z535,z7,z2,z3,z4,z5,z12]),(0,[z7,z9,z2,z3,z35,z5,z6]),(0,[z7,z21,z2,z123,z4,z5,z6])],[(0,[z79,z37,z7,z2,z4,z5,z6]),(0,[z7,z2,z544,z3,z4,z5,z6]),(0,[z7,z2,z3,z545,z4,z5,z6]),(0,[z7,z2,z70,z3,z4,z5,z12]),(0,[z213,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z546,z5,z6]),(0,[z7,z21,z2,z3,z4,z105,z5])],[(0,[z7,z2,z3,z4,z5,z6,z547]),(1,[z7,z2,z3,z4,z5,z425]),(0,[z7,z170,z2,z3,z4,z13,z5]),(0,[z63,z2,z3,z4,z35,z5,z6])]],
   [[(0,[z7,z2,z58,z3,z4,z13,z5]),(0,[z7,z2,z3,z548,z4,z5,z6]),(1,[z7,z2,z3,z5,z51,z12]),(0,[z7,z2,z27,z88,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z549]),(0,[z550,z7,z2,z3,z4,z5,z6])],[(0,[z7,z8,z3,z4,z153,z5,z6]),(0,[z7,z2,z3,z4,z551,z5,z6]),(0,[z7,z2,z552,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z207,z5,z6]),(0,[z79,z7,z2,z3,z132,z4,z6])],[(0,[z553,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z554,z6]),(0,[z152,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z226,z4,z35,z5,z6]),(0,[z213,z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z555,z3,z4,z5,z6]),(0,[z26,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z5,z556,z6])],[(0,[z7,z2,z3,z4,z5,z6,z557]),(0,[z7,z2,z3,z4,z5,z356,z6]),(0,[z7,z2,z3,z4,z5,z558,z6])],[(0,[z7,z2,z3,z559,z4,z5,z6]),(0,[z7,z2,z97,z3,z4,z207,z6]),(0,[z7,z2,z27,z3,z4,z207,z5]),(0,[z7,z2,z560,z3,z4,z5,z6])],[(0,[z347,z7,z30,z3,z4,z5,z6]),(0,[z561,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z207,z5,z12]),(0,[z7,z21,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z562,z5,z6]),(0,[z7,z2,z88,z4,z35,z5,z6]),(0,[z7,z2,z563,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z564,z5,z6]),(0,[z26,z7,z9,z2,z3,z5,z6]),(0,[z7,z565,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z298,z5,z6])],[(0,[z37,z288,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z566,z5,z6]),(0,[z7,z2,z3,z4,z567,z5,z6]),(0,[z7,z2,z3,z4,z13,z5,z114]),(0,[z48,z7,z21,z2,z3,z4,z5])],[(0,[z16,z7,z2,z3,z185,z5,z6]),(0,[z7,z2,z4,z5,z313,z29,z6]),(0,[z7,z568,z2,z3,z4,z5,z6]),(0,[z569,z7,z2,z3,z4,z5,z6]),(0,[z570,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z286,z4,z5]),(0,[z7,z2,z3,z4,z571,z5,z6])]],
   [[(0,[z572,z7,z2,z3,z4,z5,z6]),(0,[z573,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z574,z6]),(0,[z7,z2,z3,z4,z393,z5,z6]),(0,[z7,z575,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z175])],[(0,[z576,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z443]),(0,[z7,z577,z2,z3,z4,z5,z6]),(1,[z7,z2,z578,z3,z4,z5]),(0,[z213,z7,z2,z27,z3,z4,z5]),(1,[z7,z9,z2,z3,z5,z115]),(0,[z7,z2,z3,z4,z579,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z580]),(0,[z7,z2,z3,z4,z581,z5,z6])],[(0,[z347,z213,z7,z3,z4,z5,z6]),(0,[z347,z7,z3,z4,z128,z5,z6]),(0,[z7,z582,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z153,z5]),(0,[z7,z2,z27,z3,z4,z5,z154])],[(0,[z7,z2,z3,z4,z5,z443,z6]),(0,[z7,z18,z2,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z5,z583,z6]),(0,[z7,z2,z123,z3,z4,z5,z22]),(0,[z7,z9,z9,z2,z3,z4,z5]),(0,[z7,z170,z2,z27,z3,z4,z5])],[(0,[z7,z9,z2,z31,z3,z4,z5]),(0,[z7,z2,z3,z4,z584,z5,z6])],[(0,[z7,z585,z2,z3,z4,z5,z6]),(0,[z586,z7,z2,z3,z4,z5,z6]),(1,[z7,z2,z321,z4,z5,z6]),(0,[z7,z423,z2,z3,z4,z5,z6]),(0,[z54,z7,z2,z3,z4,z5,z587])],[(1,[z7,z2,z364,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z588,z6]),(0,[z7,z2,z3,z4,z5,z589,z6])]],
   [[(0,[z151,z7,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z217]),(0,[z7,z8,z2,z3,z153,z5,z6]),(0,[z7,z2,z41,z3,z4,z13,z5])],[(0,[z7,z590,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z34,z4,z5,z6]),(0,[z591,z7,z2,z3,z4,z5,z6]),(1,[z48,z7,z170,z2,z3,z4])],[(0,[z7,z187,z2,z3,z4,z32,z5]),(0,[z7,z2,z3,z4,z5,z6,z592]),(0,[z7,z2,z3,z4,z5,z6,z6]),(1,[z104,z2,z3,z4,z5,z217]),(0,[z7,z2,z578,z3,z4,z153,z5]),(0,[z213,z7,z3,z4,z5,z154,z6]),(0,[z7,z423,z2,z3,z4,z5,z12]),(0,[z7,z593,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z6,z594]),(0,[z7,z2,z3,z4,z595,z5,z6]),(0,[z7,z2,z3,z83,z4,z13,z5])],[(0,[z151,z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z6,z596]),(0,[z597,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z181,z5,z6]),(0,[z7,z2,z3,z4,z424,z5,z6]),(0,[z7,z226,z70,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z425,z6]),(0,[z7,z598,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z599,z6]),(0,[z7,z2,z3,z4,z5,z600,z6]),(0,[z7,z2,z3,z4,z5,z6,z116])],[(0,[z7,z2,z3,z83,z4,z5,z6]),(0,[z7,z2,z3,z4,z29,z154,z6]),(0,[z7,z601,z2,z3,z4,z5,z6]),(0,[z7,z2,z97,z4,z207,z5,z6]),(0,[z7,z2,z27,z3,z4,z105,z5])],[(0,[z92,z7,z2,z3,z4,z5,z6]),(0,[z347,z7,z9,z2,z3,z4,z5]),(0,[z67,z2,z3,z4,z127,z5,z6]),(0,[z7,z2,z3,z4,z153,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z12])],[(0,[z602,z7,z2,z3,z4,z5,z6]),(1,[z7,z8,z3,z153,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z603])]],
   [[(0,[z288,z7,z2,z58,z4,z5,z6]),(0,[z7,z2,z604,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z181,z5,z12]),(0,[z79,z7,z2,z97,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z5,z6])],[(0,[z7,z2,z3,z5,z454,z29,z6]),(0,[z44,z7,z2,z3,z153,z5,z6]),(0,[z78,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z605,z5,z6])],[(0,[z104,z7,z2,z3,z4,z5,z68]),(0,[z7,z2,z3,z4,z153,z5,z12]),(0,[z7,z2,z3,z4,z5,z10,z6]),(1,[z422,z2,z3,z4,z5,z6]),(0,[z606,z7,z2,z3,z4,z5,z6]),(0,[z607,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z35,z5,z6]),(0,[z7,z608,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z5,z116])],[(0,[z149,z7,z2,z123,z3,z4,z5]),(0,[z7,z609,z2,z3,z4,z5,z6]),(0,[z78,z7,z2,z3,z4,z5,z6]),(0,[z26,z7,z9,z2,z3,z4,z5])],[(0,[z7,z9,z2,z3,z83,z4,z5]),(0,[z7,z2,z3,z35,z153,z5,z6]),(0,[z7,z2,z27,z3,z4,z5,z12]),(0,[z7,z610,z2,z3,z4,z5,z6])],[(0,[z7,z2,z611,z3,z4,z5,z6])],[(0,[z347,z0,z2,z3,z4,z5,z6]),(0,[z37,z7,z9,z2,z3,z4,z5]),(0,[z7,z8,z2,z3,z4,z5,z246]),(0,[z7,z2,z3,z4,z35,z5,z12])],[(1,[z7,z2,z244,z3,z4,z5]),(0,[z104,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z578,z3,z4,z5,z6]),(0,[z78,z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z2,z3,z4,z13,z5]),(0,[z48,z7,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z612,z4,z5,z6]),(0,[z7,z2,z613,z3,z4,z5,z6])]],
   [[(0,[z7,z2,z3,z4,z614,z5,z6]),(0,[z1,z7,z2,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z615,z5,z6]),(0,[z7,z9,z2,z88,z3,z4,z5]),(1,[z54,z26,z7,z2,z5,z6]),(0,[z7,z2,z3,z4,z5,z616,z6]),(0,[z7,z2,z123,z4,z5,z22,z6])],[(0,[z7,z2,z2,z3,z4,z5,z6]),(0,[z104,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z617,z6]),(0,[z7,z2,z3,z4,z5,z6,z618])],[(0,[z7,z2,z3,z4,z5,z619,z6]),(0,[z7,z620,z2,z3,z4,z5,z6])],[(1,[z7,z2,z3,z4,z5,z204]),(0,[z7,z8,z9,z2,z3,z4,z5]),(1,[z7,z423,z2,z3,z5,z6]),(0,[z7,z2,z621,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z622,z5,z6]),(0,[z7,z2,z3,z4,z243,z5,z6])],[(0,[z7,z2,z3,z4,z5,z623,z6]),(0,[z7,z2,z3,z4,z624,z5,z6]),(0,[z7,z625,z2,z3,z4,z5,z6]),(0,[z7,z155,z3,z4,z35,z5,z6]),(0,[z7,z9,z2,z3,z4,z207,z5]),(1,[z7,z448,z2,z3,z5,z6])],[(0,[z16,z7,z9,z2,z3,z4,z5]),(0,[z7,z18,z9,z2,z3,z4,z5]),(0,[z7,z626,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z627,z6]),(0,[z7,z50,z2,z226,z4,z5,z6]),(0,[z7,z2,z3,z4,z628,z5,z6]),(0,[z7,z8,z2,z3,z4,z5,z254]),(0,[z213,z7,z2,z3,z4,z5,z270]),(0,[z78,z7,z2,z27,z3,z4,z5]),(1,[z401,z7,z2,z3,z4,z6])],[(0,[z7,z2,z3,z4,z629,z5,z6]),(0,[z7,z2,z630,z3,z4,z5,z6]),(1,[z7,z423,z2,z3,z5,z12]),(0,[z7,z9,z2,z3,z4,z5,z14]),(0,[z7,z2,z27,z3,z4,z5,z618]),(0,[z631,z7,z2,z3,z4,z5,z6])]],
   [[(0,[z7,z2,z3,z4,z632,z5,z6]),(0,[z7,z2,z3,z4,z633,z5,z6]),(0,[z7,z2,z278,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z587]),(0,[z7,z634,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z635,z6]),(0,[z7,z2,z3,z4,z112,z5,z6])],[(0,[z7,z2,z3,z4,z5,z636,z6]),(0,[z7,z637,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z12,z80]),(0,[z66,z7,z2,z3,z4,z13,z5])],[(0,[z7,z638,z2,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z128,z5]),(1,[z7,z2,z3,z4,z5,z402])],[(0,[z7,z2,z639,z3,z4,z5,z6]),(0,[z288,z7,z2,z4,z207,z5,z6]),(0,[z104,z7,z2,z27,z3,z4,z5]),(0,[z7,z18,z2,z3,z4,z5,z275]),(0,[z7,z640,z2,z3,z4,z5,z6]),(0,[z44,z7,z9,z2,z3,z4,z5]),(0,[z7,z9,z2,z339,z3,z4,z5])],[(0,[z7,z2,z641,z3,z4,z5,z6]),(0,[z1,z7,z2,z27,z3,z4,z5]),(0,[z7,z2,z642,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z112,z5,z12]),(0,[z7,z2,z3,z4,z5,z643,z6]),(0,[z7,z358,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z128,z5,z6]),(0,[z7,z247,z2,z3,z4,z5,z85]),(0,[z7,z2,z3,z4,z5,z644,z6]),(0,[z7,z645,z2,z3,z4,z5,z6]),(0,[z79,z7,z2,z4,z5,z6,z80]),(0,[z7,z2,z3,z132,z4,z6,z14]),(0,[z7,z9,z2,z27,z3,z5,z6])],[(0,[z7,z2,z3,z4,z360,z5,z6]),(0,[z37,z2,z3,z83,z4,z5,z6]),(0,[z149,z7,z2,z3,z4,z105,z5]),(0,[z7,z2,z646,z3,z4,z5,z6])],[(0,[z647,z7,z2,z3,z4,z5,z6]),(0,[z54,z7,z2,z3,z4,z5,z107]),(0,[z7,z2,z3,z4,z508,z5,z6])]],
   [[(0,[z7,z2,z3,z4,z5,z209,z6]),(0,[z151,z7,z2,z3,z4,z5,z380])],[(0,[z67,z7,z2,z3,z185,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z68]),(0,[z648,z7,z2,z3,z4,z5,z6]),(0,[z44,z7,z70,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z128,z5,z12]),(0,[z7,z2,z3,z4,z5,z644,z12]),(1,[z7,z2,z3,z158,z4,z5]),(1,[z7,z329,z3,z4,z5,z6]),(0,[z7,z448,z2,z123,z3,z5,z6])],[(0,[z7,z2,z649,z3,z4,z5,z6]),(0,[z7,z2,z3,z650,z4,z5,z6]),(0,[z7,z2,z651,z3,z4,z5,z6]),(0,[z652,z7,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z653,z4,z5,z6]),(0,[z7,z654,z2,z3,z4,z5,z6]),(0,[z655,z7,z2,z3,z4,z5,z6]),(0,[z401,z7,z2,z3,z4,z5,z6]),(0,[z7,z656,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z657,z6])],[(0,[z7,z2,z3,z4,z5,z454,z6]),(0,[z66,z7,z2,z97,z3,z4,z6]),(0,[z7,z2,z3,z4,z5,z658,z6])],[(0,[z7,z659,z2,z3,z4,z5,z6]),(0,[z16,z2,z3,z83,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z154,z6])],[(0,[z7,z2,z3,z4,z660,z5,z6]),(0,[z661,z7,z2,z3,z4,z5,z6]),(0,[z662,z7,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z13,z5])],[(0,[z7,z2,z3,z4,z663,z5,z6]),(0,[z7,z2,z664,z3,z4,z5,z6]),(0,[z665,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z666,z6]),(0,[z7,z2,z3,z4,z13,z5,z22]),(0,[z66,z7,z2,z3,z4,z185,z6])]],
   [[(0,[z667,z7,z2,z3,z4,z5,z6]),(0,[z668,z7,z2,z3,z4,z5,z6]),(0,[z7,z50,z2,z150,z3,z5,z6]),(0,[z7,z2,z669,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z6])],[(1,[z37,z2,z4,z32,z5,z6]),(0,[z1,z7,z9,z2,z3,z4,z5]),(1,[z7,z423,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z670])],[(0,[z7,z2,z3,z4,z671,z5,z6]),(0,[z44,z7,z8,z3,z4,z5,z6]),(0,[z672,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z673,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z5,z116])],[(0,[z674,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z675,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z204]),(0,[z665,z7,z2,z3,z4,z5,z12]),(0,[z676,z7,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z4,z605,z5]),(0,[z7,z2,z273,z3,z4,z5,z6])],[(0,[z104,z7,z2,z3,z4,z5,z217]),(0,[z7,z9,z2,z3,z4,z5,z12]),(0,[z79,z7,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z6,z475])],[(0,[z7,z2,z3,z4,z346,z5,z6]),(0,[z7,z2,z677,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z678])],[(0,[z536,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z679,z5,z6]),(1,[z7,z3,z4,z13,z5,z12]),(0,[z680,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z681,z5,z6])],[(0,[z7,z2,z27,z3,z4,z32,z5]),(0,[z7,z2,z178,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z12,z114])]],
   [[(0,[z67,z16,z2,z3,z4,z5,z6]),(0,[z16,z7,z2,z3,z4,z5,z120]),(0,[z54,z7,z2,z226,z4,z5,z6]),(0,[z7,z2,z27,z3,z4,z35,z5]),(0,[z7,z476,z2,z3,z4,z5,z6])],[(0,[z7,z2,z677,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z22,z6]),(0,[z7,z170,z2,z3,z4,z105,z5])],[(0,[z347,z7,z2,z3,z4,z5,z6]),(1,[z7,z3,z4,z262,z5,z6]),(1,[z7,z18,z226,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z220])],[(0,[z7,z2,z3,z4,z5,z6,z682]),(0,[z683,z7,z2,z3,z4,z5,z6]),(0,[z684,z7,z2,z3,z4,z5,z6]),(0,[z66,z7,z9,z2,z3,z4,z5]),(0,[z7,z9,z2,z27,z3,z4,z5]),(0,[z7,z2,z669,z27,z3,z4,z5])],[(0,[z7,z685,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z686,z5,z6]),(0,[z7,z2,z687,z3,z4,z5,z6]),(0,[z7,z2,z3,z146,z4,z5,z6]),(0,[z7,z2,z316,z3,z4,z5,z6]),(0,[z688,z7,z2,z3,z4,z5,z6]),(0,[z7,z170,z2,z3,z4,z5,z6])],[(0,[z7,z2,z58,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z13,z185,z5]),(0,[z7,z689,z2,z3,z4,z5,z6]),(0,[z7,z2,z690,z3,z4,z5,z6]),(0,[z7,z2,z691,z3,z4,z5,z6])],[(0,[z347,z7,z2,z3,z4,z5,z12]),(0,[z692,z7,z2,z3,z4,z13,z5]),(1,[z7,z2,z123,z4,z5,z22]),(0,[z7,z9,z2,z3,z5,z6,z115])],[(0,[z7,z2,z3,z4,z5,z6,z39]),(1,[z347,z30,z3,z4,z5,z6]),(0,[z7,z693,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z694,z6]),(0,[z7,z2,z3,z4,z5,z6,z263]),(1,[z7,z2,z143,z3,z4,z5]),(0,[z26,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z587,z6]),(0,[z695,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z97,z3,z132,z4,z6]),(0,[z7,z2,z123,z3,z243,z5,z6]),(0,[z7,z2,z27,z3,z132,z4,z5]),(0,[z171,z7,z9,z2,z3,z4,z5])]],
   [[(0,[z37,z7,z2,z3,z4,z13,z5]),(0,[z7,z247,z2,z3,z4,z128,z6]),(0,[z7,z170,z2,z3,z4,z5,z12]),(0,[z692,z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z64,z3,z4,z5,z14]),(0,[z696,z7,z2,z3,z4,z5,z6]),(0,[z7,z697,z2,z3,z4,z5,z6])],[(0,[z37,z7,z2,z4,z32,z5,z6]),(0,[z7,z2,z58,z3,z4,z5,z12]),(1,[z7,z2,z3,z4,z5,z356]),(0,[z7,z2,z27,z70,z3,z4,z5]),(1,[z213,z7,z3,z4,z154,z6]),(1,[z7,z131,z3,z4,z5,z12]),(0,[z48,z7,z2,z3,z4,z13,z5]),(1,[z63,z2,z3,z4,z5,z6]),(1,[z7,z2,z3,z4,z5,z107])],[(0,[z0,z2,z31,z3,z4,z5,z6]),(0,[z37,z7,z2,z3,z4,z5,z6]),(0,[z37,z67,z2,z3,z4,z5,z6]),(0,[z7,z2,z698,z3,z4,z5,z6]),(0,[z7,z699,z2,z3,z4,z5,z6]),(1,[z16,z2,z3,z83,z5,z6]),(0,[z7,z2,z3,z4,z105,z6,z116])],[(0,[z7,z30,z2,z3,z4,z5,z49]),(0,[z48,z149,z7,z2,z3,z4,z5]),(0,[z26,z7,z2,z3,z4,z5,z12]),(0,[z7,z190,z9,z2,z3,z4,z5]),(0,[z7,z47,z2,z3,z4,z5,z6]),(0,[z48,z7,z170,z2,z3,z4,z5])],[(0,[z7,z2,z700,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z112,z6]),(0,[z7,z2,z3,z4,z11,z5,z6]),(0,[z7,z2,z3,z4,z701,z5,z6]),(0,[z7,z2,z3,z4,z5,z702,z6]),(0,[z194,z7,z9,z2,z3,z4,z5])],[(0,[z347,z7,z2,z27,z3,z4,z5]),(0,[z703,z7,z2,z3,z4,z5,z6]),(0,[z7,z8,z2,z3,z4,z13,z5]),(1,[z7,z224,z2,z3,z4,z5]),(1,[z26,z7,z9,z2,z3,z5]),(0,[z7,z198,z9,z2,z3,z4,z5]),(0,[z189,z7,z9,z2,z3,z4,z5]),(0,[z56,z7,z2,z3,z4,z5,z6])],[(0,[z104,z7,z2,z123,z3,z4,z5]),(0,[z7,z2,z3,z704,z4,z5,z6]),(0,[z7,z2,z3,z132,z185,z5,z6]),(0,[z7,z9,z2,z3,z4,z4,z5]),(0,[z684,z7,z2,z27,z3,z4,z5])],[(1,[z7,z2,z126,z3,z4,z5]),(0,[z16,z7,z2,z3,z4,z13,z5]),(0,[z705,z7,z2,z3,z4,z5,z6]),(0,[z7,z8,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z6,z474]),(0,[z54,z26,z7,z2,z4,z5,z6]),(0,[z706,z7,z2,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z7,z2,z707,z3,z4,z5]),(0,[z7,z2,z3,z708,z5,z6]),(0,[z7,z70,z709,z3,z5,z6]),(0,[z7,z70,z3,z4,z208,z5]),(0,[z7,z2,z27,z710,z4,z5])],[(0,[z7,z2,z711,z3,z4,z5]),(0,[z7,z712,z3,z4,z5,z6]),(0,[z7,z162,z9,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z713]),(0,[z7,z2,z3,z185,z148,z6]),(0,[z7,z2,z3,z5,z714,z204]),(0,[z7,z70,z3,z509,z5,z6]),(0,[z7,z2,z3,z4,z715,z5])],[(0,[z7,z3,z4,z5,z6,z716]),(0,[z7,z2,z3,z4,z5,z717]),(0,[z7,z2,z718,z3,z4,z5]),(0,[z7,z2,z719,z3,z4,z5]),(0,[z7,z720,z2,z3,z4,z5]),(0,[z7,z721,z2,z27,z4,z5])],[(0,[z606,z2,z3,z4,z29,z6]),(0,[z7,z2,z278,z88,z35,z5])],[(0,[z7,z2,z3,z722,z5,z6]),(0,[z7,z2,z3,z4,z5,z723]),(0,[z7,z2,z27,z3,z426,z5]),(0,[z2,z278,z3,z34,z4,z5])],[(0,[z7,z2,z3,z4,z724,z6]),(0,[z7,z2,z725,z3,z4,z5]),(0,[z149,z2,z215,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z726]),(0,[z7,z2,z3,z727,z5,z6]),(0,[z63,z2,z278,z3,z4,z5]),(0,[z66,z7,z2,z3,z6,z728])],[(0,[z7,z2,z3,z4,z5,z729]),(0,[z7,z2,z730,z3,z4,z5])],[(0,[z731,z2,z3,z4,z5,z6]),(0,[z358,z2,z3,z4,z128,z6])]],
   [[(0,[z7,z9,z2,z3,z4,z209]),(0,[z7,z459,z3,z4,z5,z12]),(0,[z7,z329,z3,z4,z5,z6]),(0,[z7,z2,z88,z35,z13,z5]),(0,[z7,z2,z3,z4,z5,z732])],[(0,[z7,z2,z3,z4,z5,z733]),(0,[z7,z2,z27,z166,z4,z5]),(0,[z7,z8,z709,z3,z5,z6]),(0,[z7,z8,z3,z4,z208,z5]),(0,[z7,z423,z2,z27,z3,z5]),(0,[z7,z2,z27,z3,z146,z4]),(0,[z7,z734,z3,z4,z5,z6])],[(0,[z37,z187,z2,z4,z32,z5]),(0,[z7,z2,z4,z5,z313,z356]),(0,[z7,z2,z88,z35,z5,z6]),(0,[z7,z448,z2,z27,z3,z5])],[(0,[z7,z2,z3,z4,z5,z735]),(0,[z736,z7,z2,z3,z4,z5]),(0,[z7,z187,z2,z3,z4,z5]),(0,[z7,z9,z2,z3,z511,z5]),(0,[z7,z2,z3,z4,z5,z737]),(0,[z7,z2,z123,z442,z4,z5]),(0,[z7,z2,z3,z738,z5,z6]),(0,[z7,z8,z339,z3,z5,z6]),(0,[z7,z739,z2,z3,z4,z5]),(0,[z731,z2,z3,z4,z5,z12]),(0,[z740,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z741]),(0,[z7,z329,z3,z4,z5,z12]),(0,[z54,z742,z7,z2,z5,z6]),(0,[z7,z2,z3,z4,z5,z743])],[(0,[z7,z2,z744,z3,z4,z5]),(0,[z67,z9,z2,z3,z127,z5]),(0,[z7,z745,z2,z3,z346,z5]),(0,[z7,z423,z2,z3,z128,z5]),(0,[z7,z423,z2,z3,z5,z644]),(0,[z7,z2,z143,z3,z5,z51])],[(0,[z7,z2,z746,z3,z4,z5]),(0,[z7,z2,z88,z35,z5,z12]),(0,[z747,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z748,z5]),(0,[z7,z3,z4,z13,z5,z239])],[(0,[z7,z2,z3,z4,z209,z6]),(0,[z7,z3,z4,z128,z623,z6]),(0,[z7,z2,z749,z3,z4,z5]),(0,[z59,z7,z3,z5,z454,z6]),(0,[z7,z2,z3,z4,z750,z5]),(0,[z7,z9,z2,z3,z367,z5]),(0,[z7,z2,z3,z4,z5,z751])]],
   [[(0,[z37,z2,z4,z32,z5,z6]),(0,[z7,z423,z3,z13,z5,z12]),(0,[z7,z9,z448,z2,z3,z5]),(0,[z7,z752,z2,z27,z4,z5])],[(0,[z44,z7,z423,z2,z3,z5]),(0,[z7,z9,z2,z3,z5,z285])],[(0,[z753,z7,z3,z4,z5,z6]),(0,[z7,z754,z3,z4,z5,z6]),(0,[z535,z2,z3,z4,z5,z39])],[(0,[z7,z2,z755,z4,z5,z6]),(0,[z230,z7,z2,z4,z5,z356]),(0,[z7,z3,z4,z13,z5,z42])],[(0,[z37,z2,z4,z32,z5,z12]),(0,[z7,z2,z3,z5,z454,z756]),(0,[z7,z2,z27,z3,z704,z5]),(0,[z7,z2,z757,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z758]),(0,[z7,z2,z759,z3,z4,z5]),(0,[z69,z7,z423,z2,z3,z5])],[(0,[z37,z2,z4,z760,z5,z6]),(0,[z59,z7,z3,z4,z5,z761]),(0,[z110,z7,z2,z3,z5,z356]),(0,[z7,z423,z131,z2,z3,z5]),(0,[z79,z7,z2,z4,z13,z80]),(0,[z7,z9,z199,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z762])],[(0,[z7,z2,z3,z4,z5,z763]),(0,[z7,z764,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z765]),(0,[z7,z9,z2,z3,z301,z5]),(0,[z7,z2,z3,z243,z13,z5])]],
   [[(0,[z7,z766,z2,z3,z4,z5]),(0,[z288,z2,z27,z58,z4,z5]),(0,[z7,z2,z3,z4,z5,z767]),(0,[z7,z2,z3,z4,z5,z768]),(0,[z7,z423,z2,z88,z3,z5]),(0,[z7,z423,z170,z2,z3,z5])],[(0,[z7,z2,z3,z4,z769,z6]),(0,[z152,z59,z7,z3,z4,z5]),(0,[z7,z18,z226,z4,z5,z6]),(0,[z7,z2,z226,z346,z5,z6]),(0,[z422,z2,z3,z4,z5,z270])],[(0,[z7,z2,z3,z4,z5,z770]),(0,[z7,z2,z771,z3,z4,z5]),(1,[z2,z3,z772,z5,z6]),(0,[z59,z7,z4,z5,z313,z6]),(0,[z189,z7,z8,z2,z3,z5]),(0,[z7,z2,z41,z4,z424,z5])],[(0,[z7,z3,z4,z128,z209,z6]),(0,[z213,z7,z3,z4,z209,z6]),(0,[z79,z7,z2,z4,z627,z6]),(0,[z149,z2,z3,z4,z5,z773]),(0,[z7,z9,z2,z3,z5,z246]),(0,[z358,z9,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z774,z5]),(0,[z7,z21,z2,z4,z605,z5]),(0,[z48,z7,z775,z2,z3,z4])],[(0,[z7,z231,z3,z4,z5,z12])],[(0,[z7,z776,z3,z4,z5,z6]),(0,[z777,z7,z2,z3,z4,z5]),(0,[z7,z778,z2,z3,z4,z5]),(0,[z7,z155,z88,z35,z5,z6]),(0,[z7,z2,z123,z4,z5,z22]),(0,[z7,z2,z27,z3,z376,z5])],[(0,[z347,z30,z3,z4,z5,z6]),(0,[z7,z2,z3,z779,z5,z6]),(0,[z7,z2,z143,z3,z4,z5]),(0,[z26,z7,z9,z2,z273,z5]),(0,[z7,z2,z780,z3,z4,z5])],[(0,[z7,z2,z3,z13,z5,z454]),(0,[z7,z2,z3,z5,z781,z6]),(0,[z7,z2,z3,z4,z5,z782]),(0,[z7,z155,z3,z153,z5,z6]),(0,[z7,z3,z4,z5,z783,z6]),(0,[z2,z3,z4,z5,z6,z784])]],
   [[(0,[z7,z2,z3,z4,z5,z785]),(0,[z7,z2,z786,z3,z5,z6]),(0,[z63,z2,z3,z4,z5,z6]),(0,[z16,z2,z3,z83,z5,z33]),(0,[z7,z2,z3,z4,z5,z356]),(0,[z213,z7,z3,z4,z154,z6]),(0,[z7,z131,z3,z4,z5,z12]),(0,[z7,z9,z2,z787,z3,z5]),(0,[z79,z7,z2,z316,z4,z80])],[(0,[z7,z423,z2,z3,z32,z5]),(0,[z7,z2,z3,z788,z5,z6]),(0,[z2,z58,z4,z760,z5,z6]),(0,[z7,z8,z339,z3,z4,z5]),(0,[z7,z479,z3,z4,z13,z5])],[(0,[z347,z30,z3,z4,z5,z12]),(0,[z7,z2,z3,z789,z5,z6]),(0,[z7,z2,z3,z4,z5,z790]),(0,[z7,z50,z4,z181,z13,z5]),(0,[z7,z131,z3,z5,z51,z12]),(0,[z7,z423,z2,z3,z35,z5]),(0,[z401,z7,z9,z2,z3,z4])],[(0,[z7,z791,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z112,z6]),(0,[z2,z3,z4,z792,z5,z6]),(0,[z44,z7,z70,z3,z5,z263]),(0,[z665,z7,z423,z2,z3,z5]),(0,[z7,z2,z27,z3,z243,z5]),(0,[z7,z9,z793,z3,z4,z5])],[(0,[z7,z423,z2,z70,z3,z5]),(0,[z213,z7,z3,z4,z154,z12]),(0,[z63,z2,z3,z4,z5,z12]),(0,[z2,z3,z4,z5,z12,z794]),(0,[z26,z7,z9,z2,z3,z5]),(0,[z7,z224,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z795])],[(0,[z7,z247,z3,z4,z128,z85]),(0,[z7,z2,z796,z3,z4,z5]),(0,[z7,z2,z3,z4,z797,z6])],[(0,[z572,z2,z3,z4,z29,z6]),(0,[z0,z2,z3,z4,z130,z6]),(0,[z7,z2,z126,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z798]),(0,[z9,z2,z3,z34,z35,z5]),(0,[z7,z799,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z6,z800]),(0,[z7,z9,z697,z2,z3,z5])],[(0,[z7,z2,z3,z4,z5,z801]),(0,[z0,z2,z3,z4,z112,z12]),(0,[z7,z2,z802,z3,z5,z6]),(0,[z7,z50,z8,z9,z3,z5]),(0,[z803,z2,z3,z4,z5,z6]),(0,[z7,z2,z709,z3,z5,z6]),(0,[z7,z2,z3,z4,z208,z5]),(0,[z7,z47,z3,z4,z5,z12]),(0,[z20,z40,z7,z2,z3,z4]),(1,[z742,z7,z2,z5,z6]),(0,[z7,z2,z451,z35,z5,z6]),(0,[z7,z804,z2,z3,z4,z5]),(0,[z7,z2,z3,z6,z728,z14])]],
   [[(0,[z7,z2,z3,z4,z5,z805]),(0,[z7,z2,z3,z4,z5,z806]),(0,[z37,z430,z2,z4,z5,z6]),(0,[z7,z2,z807,z3,z4,z5]),(0,[z7,z2,z3,z158,z153,z5]),(0,[z147,z2,z342,z3,z4,z5]),(0,[z7,z2,z3,z4,z105,z159])],[(0,[z7,z2,z808,z3,z4,z5]),(0,[z7,z2,z3,z4,z809,z5]),(0,[z152,z7,z3,z4,z262,z5]),(0,[z0,z2,z27,z3,z4,z112]),(0,[z7,z810,z2,z3,z4,z5]),(0,[z7,z2,z27,z88,z35,z5]),(0,[z7,z9,z2,z278,z3,z5])],[(0,[z1,z2,z3,z4,z29,z6]),(0,[z7,z2,z3,z4,z811,z5]),(0,[z7,z2,z4,z5,z22,z812])],[(0,[z347,z30,z3,z4,z5,z395]),(0,[z2,z3,z34,z4,z5,z6]),(0,[z152,z7,z2,z3,z4,z5]),(0,[z813,z7,z2,z3,z4,z5]),(0,[z63,z2,z27,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z814]),(0,[z230,z59,z7,z4,z5,z6]),(0,[z7,z2,z473,z35,z5,z6]),(0,[z54,z7,z423,z2,z3,z5]),(0,[z7,z476,z2,z3,z132,z185])],[(0,[z7,z2,z3,z4,z815,z6]),(0,[z7,z9,z2,z321,z4,z5]),(0,[z742,z7,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z816,z5])],[(0,[z1,z2,z3,z4,z29,z12]),(0,[z7,z817,z2,z3,z4,z5]),(0,[z7,z9,z2,z3,z160,z5])],[(0,[z7,z2,z3,z4,z5,z818]),(0,[z110,z59,z7,z3,z5,z6]),(0,[z152,z110,z7,z2,z3,z5]),(0,[z7,z423,z2,z3,z5,z39]),(0,[z2,z3,z34,z4,z5,z12]),(0,[z40,z7,z170,z2,z3,z4]),(0,[z7,z9,z2,z3,z5,z524]),(0,[z7,z819,z2,z3,z4,z5])]],
   [[(0,[z59,z7,z3,z4,z5,z6]),(0,[z7,z2,z820,z3,z4,z5]),(0,[z347,z358,z3,z4,z5,z6]),(0,[z7,z2,z821,z3,z4,z5]),(0,[z7,z822,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z823,z6]),(0,[z7,z824,z2,z3,z4,z5]),(1,[z7,z775,z2,z3,z4])],[(0,[z7,z2,z3,z825,z5,z6]),(0,[z7,z2,z35,z206,z5,z6])],[(0,[z7,z2,z3,z4,z13,z209]),(0,[z7,z2,z3,z4,z826,z6]),(0,[z827,z7,z2,z4,z5,z6]),(0,[z48,z7,z423,z2,z3,z5]),(0,[z66,z7,z2,z3,z13,z14]),(0,[z7,z634,z3,z4,z13,z5])],[(0,[z7,z2,z3,z4,z828,z6]),(0,[z7,z2,z3,z4,z5,z829]),(0,[z7,z2,z3,z4,z5,z830]),(0,[z7,z8,z9,z2,z3,z5]),(0,[z63,z155,z3,z4,z5,z6]),(0,[z7,z831,z3,z4,z5,z6]),(0,[z832,z2,z3,z4,z5,z6])],[(0,[z59,z7,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z833,z5]),(0,[z7,z834,z2,z3,z4,z5]),(0,[z66,z7,z2,z3,z402,z14])],[(0,[z7,z2,z3,z4,z5,z93]),(0,[z7,z2,z835,z3,z4,z5]),(0,[z836,z7,z2,z3,z4,z5]),(0,[z7,z837,z3,z4,z5,z6]),(0,[z2,z3,z4,z112,z792,z6]),(0,[z149,z2,z53,z3,z4,z5]),(0,[z44,z7,z70,z3,z5,z12]),(0,[z7,z2,z3,z4,z5,z838]),(0,[z7,z3,z4,z571,z5,z12]),(0,[z155,z3,z34,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z839])],[(0,[z59,z7,z3,z4,z5,z840]),(0,[z7,z9,z2,z3,z567,z5]),(0,[z78,z7,z3,z4,z841,z5]),(0,[z7,z9,z2,z3,z5,z266]),(0,[z401,z7,z2,z278,z3,z4]),(0,[z7,z2,z842,z3,z4,z5])],[(0,[z7,z2,z843,z4,z5,z6]),(0,[z7,z2,z844,z3,z4,z5]),(0,[z7,z2,z3,z4,z845,z6]),(0,[z7,z423,z2,z846,z3,z5]),(0,[z7,z2,z41,z4,z5,z22])]],
   [[(0,[z7,z199,z70,z3,z5,z6]),(0,[z7,z2,z3,z5,z847,z6]),(0,[z7,z155,z3,z5,z175,z6])],[(0,[z7,z9,z2,z4,z5,z313]),(0,[z848,z7,z2,z3,z4,z6]),(0,[z849,z2,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z850]),(0,[z7,z2,z3,z4,z5,z851]),(0,[z7,z2,z3,z4,z5,z120]),(0,[z7,z9,z2,z326,z3,z5]),(0,[z7,z2,z3,z132,z13,z185]),(0,[z48,z7,z2,z3,z4,z618])],[(0,[z7,z2,z4,z5,z852,z6]),(0,[z7,z593,z3,z4,z5,z12]),(0,[z7,z2,z853,z3,z4,z5]),(0,[z7,z102,z2,z27,z3,z5])],[(0,[z854,z7,z2,z3,z4,z5]),(0,[z230,z7,z2,z4,z13,z5]),(0,[z149,z7,z448,z2,z3,z5]),(0,[z7,z2,z166,z4,z5,z246]),(0,[z7,z423,z131,z3,z5,z12]),(0,[z7,z2,z3,z5,z847,z12]),(0,[z747,z7,z329,z3,z4,z5]),(0,[z26,z742,z7,z2,z5,z6]),(0,[z79,z7,z2,z4,z6,z800])],[(0,[z855,z7,z2,z3,z4,z6]),(0,[z7,z2,z856,z3,z4,z5]),(0,[z857,z7,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z858]),(1,[z7,z824,z2,z3,z5]),(0,[z7,z2,z3,z4,z859,z12]),(0,[z7,z27,z329,z3,z4,z5])],[(0,[z7,z2,z3,z860,z5,z6]),(0,[z7,z423,z423,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z861]),(0,[z7,z2,z4,z5,z812,z114])],[(0,[z7,z2,z27,z3,z4,z209]),(0,[z347,z258,z3,z4,z5,z6]),(0,[z16,z7,z423,z2,z3,z5]),(0,[z110,z7,z2,z3,z13,z5]),(0,[z7,z2,z339,z3,z4,z5]),(0,[z297,z7,z423,z2,z3,z5]),(0,[z7,z2,z3,z4,z105,z250]),(0,[z7,z862,z9,z3,z4,z5]),(0,[z7,z9,z2,z3,z420,z5])]],
   [[(0,[z7,z863,z2,z4,z5,z6]),(0,[z2,z58,z211,z4,z5,z6]),(0,[z7,z2,z864,z3,z4,z5]),(0,[z7,z604,z3,z4,z13,z5]),(0,[z104,z7,z423,z2,z3,z5]),(0,[z189,z44,z7,z2,z3,z5]),(0,[z66,z7,z9,z2,z3,z14])],[(0,[z857,z110,z7,z2,z3,z5]),(0,[z7,z2,z865,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z866])],[(0,[z7,z2,z3,z4,z5,z867]),(0,[z7,z2,z3,z5,z868,z6]),(0,[z1,z2,z3,z454,z29,z6]),(0,[z7,z18,z226,z4,z5,z204]),(0,[z7,z2,z3,z860,z5,z12]),(0,[z7,z2,z3,z146,z4,z6])],[(0,[z7,z2,z3,z4,z5,z869]),(0,[z149,z2,z3,z4,z5,z68]),(0,[z104,z626,z2,z3,z4,z5]),(0,[z7,z2,z150,z3,z5,z6]),(0,[z7,z719,z329,z3,z4,z5]),(0,[z401,z7,z9,z2,z3,z35]),(0,[z7,z3,z4,z5,z870,z6]),(0,[z7,z9,z2,z871,z4,z5])],[(0,[z7,z2,z872,z3,z4,z5]),(0,[z67,z2,z27,z3,z127,z5]),(0,[z7,z2,z346,z181,z5,z6]),(0,[z7,z2,z873,z4,z5,z6]),(0,[z7,z50,z321,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z874]),(0,[z875,z2,z3,z4,z5,z6]),(0,[z7,z155,z226,z4,z5,z6]),(0,[z7,z2,z166,z4,z5,z254]),(0,[z876,z2,z3,z4,z5,z6]),(0,[z7,z862,z3,z4,z5,z6]),(0,[z26,z7,z9,z2,z605,z5])],[(0,[z152,z7,z2,z4,z5,z313]),(0,[z7,z8,z321,z153,z5,z6]),(0,[z358,z2,z3,z4,z13,z5])],[(0,[z7,z2,z3,z4,z5,z877]),(0,[z7,z50,z150,z181,z5,z6]),(0,[z7,z226,z321,z4,z5,z6]),(0,[z7,z709,z3,z153,z5,z6]),(0,[z7,z2,z3,z146,z4,z12]),(0,[z79,z7,z423,z2,z3,z5]),(0,[z7,z2,z677,z4,z5,z310]),(0,[z7,z2,z123,z4,z5,z310]),(0,[z54,z26,z7,z2,z5,z107])],[(0,[z358,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z538,z3,z5]),(0,[z7,z2,z150,z3,z5,z12]),(1,[z7,z423,z2,z3,z5]),(0,[z44,z7,z2,z339,z3,z5]),(0,[z213,z358,z3,z4,z154,z6]),(0,[z7,z423,z2,z3,z5,z80]),(0,[z7,z9,z2,z521,z3,z5])]],
   [[(0,[z7,z2,z3,z4,z360,z6]),(1,[z712,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z878]),(0,[z7,z8,z9,z3,z153,z5]),(0,[z876,z2,z3,z4,z5,z12]),(0,[z742,z7,z2,z3,z5,z6])],[(0,[z7,z2,z3,z4,z13,z5]),(0,[z7,z423,z2,z3,z112,z5]),(0,[z7,z423,z2,z3,z879,z5]),(0,[z78,z7,z3,z4,z208,z5]),(0,[z63,z9,z2,z3,z35,z5]),(0,[z7,z3,z4,z5,z880,z6]),(0,[z7,z2,z273,z4,z5,z22])],[(0,[z7,z2,z881,z4,z5,z6]),(0,[z7,z2,z3,z5,z882,z6]),(0,[z7,z423,z2,z3,z5,z22]),(0,[z401,z7,z2,z88,z35,z6]),(0,[z7,z2,z4,z207,z6,z800])],[(0,[z7,z2,z3,z4,z5,z883]),(0,[z7,z2,z3,z4,z884,z6]),(0,[z44,z7,z2,z178,z3,z5]),(0,[z7,z423,z2,z3,z5,z115]),(0,[z54,z26,z7,z9,z2,z5]),(0,[z26,z7,z2,z273,z5,z6]),(0,[z7,z418,z2,z3,z4,z508])],[(0,[z7,z2,z3,z4,z5,z885]),(0,[z7,z2,z886,z3,z5,z6]),(0,[z7,z2,z3,z887,z5,z6]),(0,[z152,z230,z7,z2,z4,z5]),(0,[z7,z2,z888,z3,z4,z5]),(0,[z7,z568,z9,z2,z3,z5]),(0,[z7,z2,z3,z727,z5,z12]),(0,[z400,z2,z3,z4,z5,z255])],[(0,[z7,z2,z3,z4,z889,z5]),(0,[z2,z3,z772,z127,z5,z6]),(0,[z110,z7,z9,z2,z3,z5]),(0,[z7,z2,z890,z3,z5,z6]),(0,[z7,z891,z2,z4,z5,z6]),(0,[z7,z3,z13,z5,z51,z12]),(0,[z7,z9,z329,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z892]),(0,[z7,z2,z3,z4,z5,z893])],[(0,[z7,z894,z2,z3,z4,z5]),(0,[z67,z2,z364,z3,z127,z5]),(0,[z7,z2,z3,z4,z895,z5]),(0,[z7,z2,z3,z4,z5,z896]),(0,[z401,z7,z224,z2,z3,z4])],[(0,[z7,z897,z3,z4,z5,z6]),(0,[z7,z70,z3,z346,z5,z6]),(1,[z7,z3,z4,z783,z6]),(0,[z535,z7,z423,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z898])]],
   [[(0,[z7,z2,z4,z760,z5,z6]),(0,[z7,z27,z3,z4,z262,z5]),(0,[z7,z3,z4,z750,z262,z5]),(0,[z0,z2,z3,z4,z112,z13])],[(0,[z7,z2,z3,z4,z5,z899]),(0,[z7,z2,z3,z4,z5,z900]),(0,[z7,z2,z3,z4,z5,z901]),(0,[z7,z2,z3,z4,z5,z902]),(0,[z7,z2,z3,z346,z5,z94]),(0,[z7,z2,z3,z4,z5,z903]),(0,[z7,z2,z904,z4,z5,z6]),(0,[z7,z2,z97,z4,z207,z6]),(0,[z7,z9,z2,z3,z5,z439])],[(0,[z7,z2,z3,z4,z5,z905]),(0,[z7,z906,z2,z3,z4,z5]),(0,[z358,z2,z27,z3,z4,z5]),(0,[z7,z907,z2,z3,z4,z5]),(0,[z7,z908,z423,z2,z3,z5]),(0,[z7,z224,z329,z3,z4,z5])],[(0,[z7,z2,z909,z4,z5,z6]),(0,[z712,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z910]),(0,[z7,z2,z911,z3,z4,z5]),(0,[z7,z38,z3,z4,z5,z12]),(0,[z358,z2,z3,z4,z154,z6]),(0,[z7,z912,z2,z3,z4,z5]),(0,[z7,z2,z3,z158,z393,z5])],[(0,[z7,z2,z3,z913,z5,z6]),(0,[z7,z2,z3,z4,z5,z914]),(0,[z7,z2,z3,z4,z915,z6])],[(0,[z7,z3,z4,z5,z6,z916]),(0,[z16,z2,z3,z772,z5,z6]),(0,[z7,z2,z3,z4,z5,z917]),(0,[z7,z2,z3,z4,z5,z918]),(0,[z230,z7,z9,z2,z4,z5]),(0,[z7,z2,z97,z4,z207,z12]),(0,[z7,z423,z481,z2,z3,z5]),(0,[z7,z21,z2,z4,z5,z474]),(0,[z7,z155,z3,z146,z4,z6])],[(0,[z7,z2,z3,z4,z209,z12]),(0,[z7,z2,z919,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z920]),(0,[z7,z432,z3,z4,z5,z12]),(0,[z7,z2,z123,z302,z4,z5])],[(0,[z151,z31,z3,z4,z5,z93]),(0,[z7,z2,z3,z4,z921,z6]),(0,[z59,z358,z3,z4,z5,z6]),(0,[z7,z2,z922,z3,z4,z5]),(0,[z7,z2,z3,z4,z841,z5]),(0,[z2,z3,z4,z5,z923,z6]),(0,[z7,z924,z2,z3,z4,z5])]],
   [[(0,[z288,z2,z58,z4,z13,z5]),(0,[z7,z8,z3,z346,z5,z6]),(0,[z7,z8,z27,z3,z153,z5]),(0,[z7,z2,z3,z913,z5,z12]),(0,[z7,z423,z2,z3,z185,z5]),(0,[z7,z463,z3,z4,z13,z5]),(0,[z7,z2,z925,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z926]),(0,[z7,z2,z3,z4,z5,z927]),(0,[z2,z3,z4,z5,z6,z794]),(0,[z7,z226,z559,z4,z5,z6]),(0,[z7,z190,z2,z4,z605,z5])],[(0,[z7,z9,z2,z321,z5,z6]),(0,[z7,z2,z3,z5,z175,z263])],[(0,[z151,z358,z3,z4,z5,z6]),(0,[z7,z2,z3,z928,z5,z6]),(0,[z7,z9,z2,z3,z509,z5]),(1,[z7,z9,z2,z321,z5]),(0,[z7,z2,z3,z4,z5,z929]),(0,[z7,z2,z3,z4,z921,z12]),(0,[z224,z2,z3,z34,z4,z5]),(0,[z7,z2,z930,z3,z4,z5]),(0,[z931,z2,z3,z4,z5,z6]),(0,[z7,z9,z2,z3,z681,z5])],[(0,[z7,z423,z2,z31,z3,z5]),(0,[z7,z2,z932,z3,z4,z5]),(0,[z7,z2,z3,z4,z933,z5]),(0,[z2,z3,z4,z792,z29,z6]),(0,[z0,z2,z3,z4,z792,z6]),(0,[z7,z423,z2,z934,z3,z5]),(0,[z7,z502,z3,z4,z5,z12]),(0,[z7,z565,z3,z4,z5,z12]),(0,[z7,z423,z2,z3,z5,z114]),(0,[z7,z155,z3,z4,z13,z5]),(0,[z7,z2,z3,z243,z5,z6])],[(0,[z347,z3,z4,z128,z29,z6]),(0,[z7,z2,z4,z13,z5,z313]),(0,[z7,z824,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z246]),(0,[z7,z2,z3,z4,z5,z935]),(0,[z7,z2,z97,z449,z4,z6]),(0,[z7,z448,z2,z3,z5,z114])],[(0,[z7,z2,z936,z3,z4,z5]),(0,[z7,z423,z2,z3,z5,z182]),(0,[z7,z2,z937,z3,z4,z5]),(0,[z684,z7,z448,z2,z3,z5])],[(0,[z7,z2,z3,z4,z938,z6]),(0,[z347,z3,z4,z5,z336,z6]),(0,[z7,z2,z3,z4,z5,z773]),(0,[z7,z2,z3,z4,z5,z939]),(0,[z7,z2,z3,z4,z5,z940]),(0,[z7,z2,z3,z4,z5,z941]),(0,[z7,z2,z3,z4,z5,z942])]],
   [[(0,[z7,z2,z3,z4,z5,z943]),(0,[z7,z9,z3,z4,z262,z5]),(0,[z230,z7,z2,z5,z454,z6]),(0,[z7,z2,z3,z243,z5,z12]),(0,[z7,z9,z2,z944,z4,z5]),(0,[z7,z9,z2,z3,z5,z331])],[(0,[z37,z9,z2,z4,z32,z5]),(0,[z7,z2,z3,z4,z945,z5]),(0,[z7,z2,z500,z35,z5,z6]),(0,[z189,z7,z2,z3,z5,z266]),(0,[z7,z3,z4,z13,z5,z470]),(0,[z7,z2,z3,z4,z5,z946])],[(0,[z7,z9,z2,z3,z4,z5]),(0,[z7,z947,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z948]),(0,[z7,z3,z4,z949,z5,z6]),(0,[z7,z2,z3,z4,z5,z950]),(0,[z79,z7,z2,z4,z12,z80])],[(0,[z7,z2,z951,z3,z4,z5]),(0,[z1,z7,z423,z2,z3,z5]),(0,[z7,z2,z952,z3,z4,z5]),(0,[z7,z2,z3,z4,z953,z6]),(0,[z7,z2,z3,z4,z5,z954]),(0,[z7,z2,z321,z153,z5,z6]),(0,[z955,z7,z2,z3,z13,z5]),(0,[z7,z3,z4,z5,z6,z956]),(0,[z684,z7,z9,z2,z3,z5]),(0,[z7,z957,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z958]),(0,[z7,z2,z959,z3,z4,z5]),(0,[z7,z2,z27,z321,z4,z5]),(0,[z960,z2,z3,z4,z5,z6]),(0,[z7,z961,z2,z3,z5,z6]),(0,[z327,z7,z3,z4,z13,z5]),(0,[z7,z155,z9,z2,z3,z5]),(0,[z962,z7,z2,z3,z4,z6])],[(0,[z7,z423,z2,z226,z3,z5]),(0,[z7,z2,z3,z4,z5,z254]),(0,[z7,z2,z70,z3,z158,z5]),(0,[z955,z7,z2,z3,z5,z6])],[(0,[z7,z2,z3,z4,z963,z6]),(0,[z7,z423,z2,z3,z5,z29]),(0,[z7,z2,z3,z4,z5,z964]),(0,[z7,z2,z3,z5,z781,z12]),(0,[z7,z2,z3,z4,z965,z5]),(0,[z7,z2,z3,z4,z5,z966]),(0,[z7,z2,z3,z4,z967,z5]),(0,[z7,z2,z27,z968,z4,z5])],[(0,[z7,z50,z4,z181,z5,z6]),(0,[z7,z2,z3,z4,z5,z969]),(0,[z7,z2,z3,z4,z953,z12]),(1,[z7,z2,z3,z5,z970])]],
   [[(0,[z7,z2,z3,z4,z971,z6]),(0,[z7,z2,z3,z972,z5,z6]),(0,[z7,z973,z3,z4,z5,z6]),(0,[z7,z3,z4,z262,z5,z356]),(0,[z7,z2,z3,z5,z974,z6]),(0,[z7,z961,z2,z3,z5,z12]),(0,[z401,z7,z2,z27,z3,z4]),(0,[z54,z26,z7,z2,z5,z587])],[(0,[z7,z2,z3,z4,z5,z975]),(0,[z149,z36,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z94]),(0,[z7,z2,z3,z4,z5,z275]),(0,[z26,z7,z9,z2,z35,z5])],[(0,[z7,z2,z3,z976,z4,z5]),(0,[z7,z18,z339,z3,z4,z5]),(0,[z7,z775,z2,z3,z4,z105])],[(0,[z151,z31,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z5,z977]),(0,[z7,z50,z4,z181,z5,z12]),(0,[z7,z2,z166,z4,z13,z5]),(0,[z7,z2,z978,z3,z4,z5]),(0,[z78,z7,z3,z4,z13,z5]),(0,[z7,z9,z2,z191,z3,z5])],[(0,[z2,z31,z3,z4,z209,z6]),(0,[z7,z2,z3,z4,z5,z979]),(0,[z602,z7,z9,z2,z3,z5]),(0,[z44,z7,z709,z3,z5,z6]),(0,[z7,z775,z2,z3,z4,z5])],[(0,[z7,z2,z980,z3,z4,z5]),(0,[z7,z2,z981,z3,z4,z5]),(0,[z7,z2,z3,z5,z454,z6]),(0,[z982,z7,z3,z4,z5,z6]),(0,[z7,z2,z166,z4,z5,z6]),(0,[z7,z2,z983,z3,z4,z5]),(0,[z213,z7,z3,z4,z270,z154])],[(0,[z7,z984,z3,z4,z5,z6]),(0,[z7,z50,z423,z2,z3,z5]),(0,[z461,z7,z2,z3,z4,z618])],[(0,[z7,z9,z2,z35,z181,z5]),(0,[z7,z18,z873,z4,z5,z6]),(0,[z358,z2,z3,z4,z5,z270]),(0,[z213,z7,z3,z4,z13,z154]),(0,[z7,z2,z3,z146,z4,z13]),(0,[z7,z2,z3,z985,z13,z5]),(0,[z7,z2,z3,z4,z5,z986]),(0,[z48,z7,z448,z2,z3,z5])]],
   [[(0,[z288,z2,z4,z5,z558,z6]),(0,[z7,z2,z27,z4,z5,z313]),(0,[z7,z987,z2,z3,z4,z5]),(0,[z7,z143,z3,z4,z208,z5]),(0,[z7,z2,z278,z3,z5,z175]),(0,[z66,z7,z2,z3,z6,z14]),(0,[z69,z7,z3,z4,z208,z5]),(0,[z7,z47,z143,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z988]),(0,[z7,z240,z3,z4,z5,z12]),(0,[z230,z7,z4,z262,z5,z6]),(0,[z7,z2,z3,z5,z454,z12]),(0,[z7,z2,z166,z4,z5,z12]),(0,[z989,z2,z3,z4,z5,z6]),(0,[z189,z7,z339,z3,z4,z5])],[(0,[z7,z2,z3,z4,z209,z380]),(0,[z7,z2,z3,z990,z4,z5]),(0,[z7,z423,z2,z97,z3,z5]),(0,[z79,z7,z9,z2,z4,z80])],[(0,[z151,z712,z3,z4,z5,z6]),(0,[z7,z50,z9,z4,z181,z5]),(0,[z7,z423,z2,z3,z181,z5]),(0,[z7,z2,z278,z3,z4,z5]),(0,[z79,z7,z2,z4,z220,z80]),(0,[z7,z198,z339,z3,z4,z5])],[(0,[z151,z31,z3,z4,z209,z6]),(0,[z7,z2,z3,z4,z5,z991]),(0,[z7,z2,z3,z4,z5,z761]),(0,[z7,z2,z3,z346,z13,z5]),(0,[z7,z2,z944,z4,z5,z6]),(0,[z7,z2,z992,z3,z4,z5]),(0,[z7,z423,z2,z339,z3,z5]),(0,[z7,z2,z27,z3,z308,z5])],[(0,[z7,z2,z4,z5,z993,z6]),(0,[z7,z2,z3,z4,z5,z994]),(0,[z7,z995,z2,z3,z4,z5]),(0,[z67,z2,z3,z221,z5,z6]),(0,[z7,z996,z2,z3,z4,z5]),(0,[z7,z9,z2,z3,z5,z529]),(0,[z7,z2,z3,z4,z6,z728]),(0,[z7,z2,z3,z4,z5,z997])],[(0,[z7,z2,z3,z346,z5,z6])],[(0,[z7,z2,z3,z998,z5,z6]),(0,[z7,z2,z871,z4,z5,z6]),(0,[z44,z7,z143,z70,z3,z5]),(0,[z7,z21,z423,z2,z3,z5]),(0,[z7,z232,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z999])]],
   [[(0,[z7,z2,z4,z5,z313,z6]),(0,[z7,z1000,z2,z3,z5,z6]),(0,[z2,z3,z1001,z4,z5,z6]),(0,[z7,z1002,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1003])],[(0,[z288,z7,z423,z2,z3,z5]),(0,[z7,z1004,z2,z3,z4,z5]),(0,[z7,z2,z3,z1005,z4,z5]),(0,[z7,z2,z321,z4,z5,z254]),(0,[z7,z2,z4,z5,z993,z12]),(0,[z7,z2,z316,z3,z4,z5]),(0,[z7,z2,z123,z286,z4,z5])],[(0,[z7,z2,z3,z346,z5,z12]),(0,[z1006,z2,z3,z4,z5,z6]),(0,[z7,z21,z2,z4,z5,z114])],[(0,[z7,z2,z1007,z3,z4,z5]),(0,[z30,z712,z3,z4,z5,z6]),(0,[z347,z30,z3,z4,z5,z49]),(0,[z104,z2,z3,z4,z5,z411]),(0,[z7,z9,z2,z3,z346,z5]),(0,[z401,z2,z3,z34,z4,z6]),(0,[z7,z2,z3,z4,z298,z116])],[(0,[z7,z2,z4,z5,z313,z12]),(0,[z7,z2,z1008,z3,z4,z5]),(0,[z7,z2,z321,z5,z175,z6])],[(0,[z67,z2,z3,z127,z13,z5]),(0,[z7,z2,z3,z5,z1009,z6]),(0,[z144,z2,z3,z4,z112,z6]),(0,[z7,z2,z1010,z3,z4,z5]),(0,[z7,z2,z178,z3,z4,z5]),(0,[z7,z2,z27,z3,z5,z161])],[(0,[z7,z1011,z2,z3,z4,z5]),(0,[z7,z2,z1012,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1013]),(0,[z2,z3,z4,z5,z1014,z6]),(0,[z66,z7,z2,z3,z12,z14])],[(0,[z7,z2,z1015,z3,z4,z5]),(0,[z7,z8,z178,z3,z153,z5]),(1,[z7,z155,z9,z3,z5]),(0,[z7,z2,z123,z4,z5,z812]),(0,[z7,z1016,z2,z3,z4,z5]),(0,[z369,z7,z2,z273,z4,z5])]],
   [[(0,[z2,z4,z760,z32,z5,z6]),(0,[z7,z2,z1017,z3,z4,z5]),(0,[z7,z2,z3,z4,z792,z6]),(0,[z7,z423,z2,z3,z5,z294]),(1,[z7,z2,z4,z6,z800])],[(0,[z7,z9,z2,z3,z4,z360]),(0,[z7,z2,z1018,z3,z4,z5]),(0,[z230,z7,z2,z4,z5,z6]),(0,[z7,z9,z2,z3,z5,z263]),(0,[z7,z1019,z2,z3,z4,z5]),(0,[z7,z2,z1020,z3,z4,z5]),(0,[z48,z7,z2,z3,z4,z338])],[(0,[z7,z2,z3,z1021,z5,z6]),(0,[z1,z2,z3,z4,z13,z29]),(0,[z7,z2,z3,z4,z5,z1022]),(0,[z7,z2,z3,z4,z5,z1023])],[(0,[z37,z7,z423,z2,z3,z5]),(0,[z7,z1024,z3,z4,z5,z6]),(0,[z7,z693,z2,z27,z3,z5]),(0,[z7,z50,z27,z4,z181,z5]),(0,[z742,z7,z2,z88,z5,z6]),(0,[z7,z2,z3,z4,z5,z1025]),(0,[z7,z2,z3,z4,z5,z812]),(0,[z56,z2,z375,z3,z4,z5])],[(0,[z110,z7,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z1026]),(0,[z7,z329,z88,z35,z5,z6]),(0,[z392,z2,z53,z3,z4,z5]),(0,[z7,z2,z27,z3,z612,z5])],[(0,[z7,z2,z3,z1027,z4,z5]),(0,[z7,z2,z3,z4,z5,z1028]),(0,[z230,z7,z2,z4,z5,z12]),(0,[z7,z709,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1029]),(0,[z7,z423,z2,z3,z5,z306]),(0,[z7,z155,z224,z3,z4,z5])],[(0,[z7,z2,z1030,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1031]),(0,[z7,z2,z1032,z3,z4,z5]),(0,[z7,z824,z2,z3,z5,z204]),(0,[z7,z155,z9,z3,z5,z6]),(0,[z7,z155,z278,z3,z4,z5]),(0,[z1033,z7,z2,z3,z4,z5]),(0,[z7,z1034,z2,z3,z5,z6]),(0,[z66,z7,z2,z27,z3,z14])],[(0,[z7,z1035,z2,z3,z5,z6]),(0,[z1036,z2,z3,z4,z5,z6]),(0,[z44,z7,z70,z3,z5,z10]),(0,[z26,z7,z281,z2,z5,z6]),(0,[z7,z3,z4,z841,z5,z6]),(0,[z7,z1037,z423,z2,z3,z5]),(0,[z7,z448,z2,z123,z5,z22])]],
   [[(0,[z7,z2,z3,z4,z5,z1038]),(0,[z110,z7,z2,z3,z5,z12]),(0,[z7,z9,z2,z1039,z3,z5]),(0,[z7,z423,z2,z143,z3,z5]),(0,[z7,z2,z3,z4,z5,z1040])],[(0,[z7,z2,z3,z4,z105,z303]),(0,[z7,z155,z3,z346,z5,z6]),(0,[z7,z2,z3,z1041,z5,z6]),(0,[z7,z2,z533,z35,z5,z6]),(0,[z7,z2,z3,z5,z175,z970])],[(0,[z347,z7,z423,z2,z3,z5]),(0,[z7,z1042,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z773,z217]),(0,[z7,z155,z3,z4,z5,z999]),(0,[z2,z3,z4,z5,z1043,z6]),(0,[z7,z119,z2,z4,z5,z114])],[(0,[z347,z712,z3,z4,z5,z6]),(0,[z7,z1035,z2,z3,z5,z12]),(0,[z7,z697,z3,z4,z5,z12]),(0,[z194,z72,z2,z3,z4,z5]),(0,[z7,z2,z669,z3,z4,z298])],[(0,[z7,z2,z3,z4,z5,z1044]),(0,[z7,z2,z3,z4,z5,z1045]),(0,[z7,z9,z2,z3,z5,z24]),(0,[z422,z213,z3,z4,z154,z6]),(0,[z7,z247,z3,z4,z783,z6]),(0,[z7,z2,z3,z5,z6,z728])],[(0,[z7,z2,z3,z1046,z5,z6]),(0,[z7,z1047,z2,z4,z5,z6]),(0,[z487,z2,z3,z4,z29,z6]),(0,[z189,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1048]),(0,[z7,z379,z3,z4,z13,z5]),(0,[z1049,z2,z3,z4,z5,z6]),(0,[z358,z2,z3,z4,z5,z12]),(0,[z7,z448,z2,z3,z5,z22]),(0,[z7,z2,z3,z132,z6,z728])],[(0,[z7,z2,z3,z4,z360,z12]),(0,[z7,z9,z2,z3,z523,z5]),(0,[z7,z2,z3,z4,z1050,z5]),(0,[z7,z2,z1051,z3,z4,z5])]],
   [[(0,[z67,z2,z3,z772,z5,z6]),(0,[z230,z110,z7,z2,z5,z6]),(0,[z7,z873,z3,z4,z5,z6]),(0,[z7,z2,z3,z5,z51,z6]),(0,[z7,z2,z3,z4,z5,z1052]),(0,[z7,z9,z2,z3,z5,z307]),(0,[z7,z2,z3,z4,z5,z1053]),(0,[z7,z278,z329,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1054]),(0,[z7,z1047,z2,z4,z5,z12]),(0,[z7,z2,z88,z146,z35,z6])],[(0,[z7,z2,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z5,z1055]),(0,[z7,z1056,z2,z3,z4,z5]),(0,[z7,z339,z70,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1057]),(0,[z110,z7,z2,z27,z3,z5]),(0,[z422,z2,z3,z4,z5,z61]),(0,[z7,z2,z3,z4,z5,z425]),(0,[z7,z2,z97,z4,z6,z800]),(0,[z684,z7,z119,z2,z4,z5]),(0,[z7,z775,z2,z3,z4,z6])],[(0,[z7,z9,z2,z3,z614,z5]),(0,[z7,z2,z3,z4,z5,z840]),(0,[z7,z2,z3,z5,z51,z12]),(0,[z7,z891,z2,z4,z5,z12]),(0,[z7,z9,z2,z3,z5,z51]),(0,[z7,z2,z339,z3,z35,z5]),(0,[z7,z224,z2,z3,z146,z4])],[(0,[z7,z2,z150,z3,z5,z443]),(0,[z7,z2,z3,z5,z714,z6]),(0,[z7,z1058,z2,z3,z4,z5]),(0,[z213,z7,z423,z2,z3,z5]),(0,[z7,z423,z2,z3,z132,z5])],[(0,[z7,z1059,z2,z3,z4,z5]),(0,[z44,z7,z9,z2,z3,z5]),(0,[z7,z8,z9,z2,z166,z5]),(0,[z7,z2,z64,z3,z4,z5]),(0,[z7,z2,z27,z3,z5,z175])],[(1,[z2,z4,z760,z5,z6]),(0,[z7,z1060,z3,z4,z5,z6]),(0,[z7,z339,z3,z4,z181,z5]),(0,[z7,z3,z4,z13,z841,z5]),(0,[z7,z2,z3,z4,z5,z1061]),(0,[z79,z7,z2,z4,z6,z80]),(0,[z7,z9,z2,z3,z286,z5])]],
   [[(0,[z7,z2,z3,z4,z1062,z6]),(0,[z7,z9,z2,z3,z537,z5]),(0,[z37,z2,z27,z4,z32,z5]),(0,[z110,z7,z2,z5,z313,z6]),(0,[z7,z2,z3,z4,z5,z1063]),(0,[z7,z1064,z2,z3,z5,z6])],[(0,[z7,z2,z27,z3,z4,z5]),(0,[z48,z7,z2,z3,z4,z374]),(0,[z1065,z7,z2,z3,z4,z5]),(0,[z1066,z2,z3,z4,z5,z6]),(0,[z1067,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z1068,z4,z5]),(0,[z66,z7,z2,z3,z488,z6]),(0,[z152,z7,z2,z3,z5,z454]),(0,[z56,z2,z3,z4,z5,z217]),(0,[z7,z2,z1069,z4,z5,z6]),(0,[z69,z7,z9,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z1070]),(0,[z7,z1071,z2,z3,z4,z5]),(0,[z1072,z7,z423,z2,z3,z5]),(0,[z63,z329,z3,z4,z5,z6])],[(0,[z7,z2,z3,z4,z5,z395]),(0,[z7,z2,z3,z4,z5,z1073]),(0,[z67,z225,z2,z3,z5,z6]),(0,[z1,z9,z2,z3,z4,z29]),(0,[z230,z7,z2,z27,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1074]),(0,[z7,z1064,z2,z3,z5,z12]),(0,[z1075,z7,z423,z2,z3,z5]),(0,[z7,z2,z3,z4,z11,z182]),(0,[z7,z372,z3,z4,z13,z5]),(0,[z63,z2,z88,z35,z5,z6]),(0,[z7,z155,z9,z3,z4,z5])],[(0,[z7,z2,z4,z5,z1076,z6]),(0,[z288,z2,z58,z4,z5,z6]),(0,[z7,z2,z3,z1077,z5,z6]),(0,[z7,z2,z578,z3,z4,z5]),(0,[z309,z7,z9,z2,z3,z5]),(0,[z1078,z2,z3,z4,z5,z6]),(0,[z213,z7,z3,z4,z783,z6])],[(0,[z7,z2,z3,z4,z5,z1079]),(0,[z7,z2,z97,z4,z13,z207]),(0,[z7,z9,z2,z27,z3,z5])],[(0,[z7,z2,z3,z1080,z5,z6]),(0,[z104,z2,z3,z4,z5,z773]),(0,[z7,z8,z578,z3,z153,z5]),(0,[z26,z7,z423,z2,z3,z5]),(0,[z7,z2,z787,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1081]),(0,[z7,z2,z140,z286,z4,z5])]],
   [[(0,[z7,z423,z2,z58,z3,z5]),(0,[z149,z2,z3,z4,z5,z644]),(0,[z7,z2,z321,z4,z13,z5]),(0,[z327,z7,z8,z9,z3,z5])],[(0,[z7,z2,z3,z4,z5,z1082]),(0,[z288,z2,z58,z4,z5,z12]),(0,[z7,z155,z3,z4,z5,z6]),(0,[z7,z2,z3,z1077,z5,z12])],[(0,[z1083,z7,z2,z3,z5,z6]),(0,[z7,z1084,z2,z3,z4,z5]),(1,[z7,z709,z3,z5,z6]),(0,[z7,z131,z3,z4,z841,z5]),(0,[z7,z9,z329,z3,z35,z5])],[(0,[z7,z2,z3,z4,z1085,z6]),(0,[z7,z2,z364,z3,z4,z5]),(0,[z7,z50,z346,z181,z5,z6]),(0,[z1086,z2,z3,z4,z5,z6]),(0,[z7,z793,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1087])],[(0,[z7,z3,z262,z5,z454,z6])],[(0,[z7,z721,z2,z4,z5,z6]),(0,[z7,z155,z3,z4,z5,z12]),(0,[z66,z7,z423,z2,z3,z5]),(0,[z1088,z7,z423,z2,z3,z5]),(0,[z7,z170,z775,z2,z3,z4])],[(1,[z2,z3,z4,z5,z773]),(0,[z7,z423,z2,z3,z5,z14])],[(0,[z705,z7,z9,z2,z3,z5]),(0,[z2,z3,z4,z5,z6,z1089]),(0,[z7,z2,z1090,z3,z4,z5])]],
   [[(0,[z7,z2,z1091,z3,z5,z6]),(0,[z7,z2,z1051,z3,z346,z5]),(0,[z7,z2,z3,z4,z5,z1092]),(0,[z7,z2,z3,z4,z5,z1093]),(0,[z1094,z7,z2,z3,z4,z5]),(0,[z7,z3,z4,z206,z5,z12]),(0,[z7,z423,z2,z3,z1095,z5]),(0,[z7,z3,z4,z208,z5,z12]),(0,[z536,z7,z2,z4,z5,z474]),(0,[z7,z2,z3,z4,z5,z1096]),(0,[z7,z9,z2,z3,z382,z5]),(0,[z7,z2,z27,z1097,z4,z5])],[(0,[z7,z1098,z2,z4,z5,z6]),(0,[z7,z2,z5,z454,z313,z6]),(0,[z7,z2,z1099,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1100]),(0,[z7,z8,z3,z153,z13,z5])],[(0,[z692,z2,z3,z4,z5,z68]),(0,[z7,z2,z3,z4,z5,z1101]),(0,[z7,z18,z824,z2,z3,z5]),(0,[z7,z2,z1102,z4,z5,z6]),(0,[z7,z2,z3,z4,z1103,z5]),(0,[z7,z2,z3,z4,z1104,z5]),(0,[z171,z7,z2,z3,z4,z159])],[(0,[z7,z2,z3,z4,z360,z380]),(0,[z1105,z7,z2,z3,z4,z5]),(0,[z7,z3,z4,z13,z5,z522])],[(0,[z59,z31,z3,z4,z5,z6]),(0,[z7,z2,z1106,z3,z4,z5]),(0,[z7,z4,z262,z5,z313,z6]),(0,[z7,z9,z2,z3,z500,z5]),(0,[z189,z26,z7,z2,z3,z5]),(0,[z422,z2,z3,z4,z13,z5]),(0,[z7,z155,z27,z3,z4,z5])],[(0,[z151,z31,z3,z4,z360,z6]),(0,[z7,z1107,z2,z3,z4,z5]),(0,[z7,z2,z1108,z3,z4,z5]),(0,[z59,z7,z3,z4,z128,z6])],[(0,[z7,z2,z3,z4,z5,z380]),(0,[z7,z2,z3,z4,z5,z1109]),(0,[z7,z8,z423,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z1110])],[(0,[z230,z1,z2,z4,z29,z6]),(0,[z213,z7,z9,z3,z4,z154]),(0,[z742,z7,z2,z35,z5,z6]),(0,[z7,z9,z47,z2,z3,z5]),(0,[z7,z2,z3,z5,z6,z970])]],
   [[(0,[z151,z31,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1111]),(0,[z7,z423,z2,z3,z5,z68]),(0,[z7,z2,z1112,z4,z5,z6]),(0,[z7,z482,z3,z4,z13,z5]),(0,[z7,z9,z2,z3,z5,z970])],[(0,[z7,z2,z1113,z4,z5,z6]),(0,[z59,z7,z3,z4,z209,z6]),(0,[z7,z2,z1114,z3,z4,z5]),(0,[z7,z2,z1115,z3,z4,z5]),(0,[z7,z3,z4,z1116,z5,z6]),(0,[z7,z2,z1117,z3,z4,z5]),(0,[z7,z2,z888,z150,z3,z5]),(0,[z2,z27,z3,z34,z4,z5]),(0,[z7,z2,z1118,z3,z4,z5])],[(0,[z37,z2,z244,z4,z32,z5]),(0,[z7,z1119,z2,z3,z4,z5]),(0,[z7,z2,z4,z5,z1120,z6]),(0,[z110,z1,z2,z3,z29,z6]),(0,[z2,z3,z4,z5,z773,z6]),(0,[z7,z2,z27,z3,z346,z5]),(0,[z54,z26,z7,z2,z13,z5]),(0,[z631,z7,z3,z4,z13,z5]),(0,[z7,z2,z3,z132,z185,z6])],[(0,[z7,z2,z3,z4,z1121,z6]),(0,[z7,z2,z244,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1122]),(0,[z7,z9,z2,z3,z414,z5]),(0,[z7,z19,z423,z2,z3,z5])],[(0,[z151,z31,z3,z4,z5,z12]),(0,[z7,z2,z3,z4,z1123,z5]),(0,[z1124,z7,z2,z3,z4,z5]),(0,[z2,z3,z4,z772,z5,z6]),(0,[z7,z2,z321,z4,z5,z246]),(0,[z7,z2,z3,z985,z5,z6]),(0,[z7,z224,z2,z88,z35,z5]),(0,[z7,z2,z1125,z3,z4,z5])],[(0,[z151,z7,z423,z2,z3,z5]),(0,[z1,z3,z4,z262,z29,z6]),(0,[z7,z2,z3,z4,z1126,z5]),(0,[z535,z2,z3,z4,z5,z217]),(0,[z7,z423,z2,z3,z13,z5])],[(0,[z7,z2,z3,z4,z209,z93]),(0,[z7,z2,z1127,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z270]),(0,[z7,z423,z2,z3,z5,z310]),(0,[z7,z2,z3,z132,z185,z12]),(0,[z7,z19,z2,z4,z5,z114]),(0,[z7,z448,z2,z3,z13,z5]),(0,[z63,z224,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z1128,z6]),(0,[z7,z2,z4,z207,z163,z6]),(0,[z2,z3,z83,z772,z5,z6]),(0,[z7,z2,z3,z4,z5,z204]),(0,[z7,z2,z1129,z3,z4,z5]),(0,[z7,z423,z2,z3,z5,z1130]),(0,[z7,z9,z2,z3,z35,z5])]],
   [[(0,[z7,z2,z3,z4,z360,z13]),(0,[z7,z2,z27,z3,z4,z360]),(0,[z79,z7,z2,z27,z4,z80]),(0,[z7,z2,z4,z5,z6,z812]),(0,[z7,z2,z3,z4,z5,z475]),(0,[z7,z170,z2,z3,z4,z508])],[(0,[z2,z3,z4,z760,z5,z6]),(0,[z7,z50,z4,z181,z5,z443])],[(0,[z7,z2,z3,z4,z1131,z6]),(0,[z7,z1132,z2,z3,z4,z5]),(0,[z104,z2,z342,z3,z4,z5]),(0,[z703,z7,z9,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z1133]),(0,[z329,z3,z34,z4,z5,z6]),(0,[z401,z7,z2,z3,z4,z6]),(0,[z7,z2,z3,z4,z5,z1134])],[(0,[z151,z31,z27,z3,z4,z5]),(0,[z7,z423,z2,z3,z127,z5]),(0,[z401,z7,z155,z3,z4,z6])],[(0,[z149,z7,z423,z2,z3,z5]),(0,[z7,z2,z968,z4,z5,z6]),(0,[z7,z2,z3,z4,z1135,z5]),(0,[z7,z2,z3,z4,z409,z341]),(0,[z7,z329,z3,z146,z4,z6]),(0,[z1136,z2,z3,z4,z5,z6])],[(0,[z7,z1137,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1138]),(0,[z67,z7,z423,z2,z3,z5]),(0,[z2,z3,z4,z5,z68,z773]),(0,[z7,z689,z226,z4,z5,z6]),(0,[z7,z8,z3,z153,z5,z246]),(0,[z7,z2,z3,z4,z5,z1139])],[(0,[z7,z2,z3,z4,z1140,z6]),(0,[z7,z9,z2,z3,z321,z5]),(0,[z44,z7,z3,z5,z239,z6]),(0,[z7,z2,z4,z5,z1141,z6]),(0,[z401,z7,z2,z3,z4,z12])],[(0,[z274,z7,z9,z2,z3,z5]),(1,[z7,z873,z4,z5,z6]),(0,[z7,z1142,z2,z3,z4,z5]),(0,[z213,z7,z27,z3,z4,z154]),(0,[z7,z2,z3,z4,z5,z402]),(0,[z7,z9,z2,z3,z132,z185])]],
   [[(0,[z712,z31,z3,z4,z5,z6]),(0,[z7,z1143,z2,z3,z4,z5]),(0,[z1144,z7,z2,z3,z5,z6]),(0,[z7,z2,z3,z4,z5,z1145]),(0,[z104,z7,z448,z2,z3,z5]),(0,[z7,z8,z9,z226,z3,z5]),(0,[z7,z1146,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z1147,z5]),(0,[z7,z2,z3,z1148,z5,z6]),(0,[z7,z1149,z423,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z1150]),(0,[z7,z2,z3,z4,z5,z1151]),(0,[z7,z2,z3,z4,z5,z1152])],[(0,[z7,z2,z1153,z3,z4,z5]),(0,[z67,z2,z3,z127,z5,z6]),(0,[z59,z7,z3,z4,z5,z356]),(0,[z7,z8,z9,z2,z321,z5]),(0,[z213,z7,z3,z4,z154,z61]),(0,[z7,z2,z4,z5,z1141,z12]),(0,[z7,z2,z3,z158,z5,z175]),(0,[z7,z2,z3,z1154,z5,z6]),(0,[z7,z21,z2,z4,z5,z383])],[(0,[z347,z59,z3,z4,z5,z6]),(0,[z7,z2,z1155,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1156]),(0,[z7,z2,z3,z4,z5,z263]),(0,[z7,z247,z3,z4,z128,z6]),(0,[z7,z329,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z5,z1157])],[(0,[z16,z2,z3,z5,z702,z6]),(0,[z7,z2,z710,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1158]),(0,[z7,z2,z1159,z3,z4,z5]),(0,[z7,z2,z1039,z3,z4,z5]),(0,[z7,z423,z247,z2,z3,z5]),(0,[z7,z2,z3,z35,z5,z587]),(0,[z7,z1160,z2,z3,z4,z5])],[(0,[z7,z2,z3,z5,z1161,z6]),(0,[z7,z1162,z3,z4,z5,z6]),(0,[z7,z2,z27,z3,z5,z454]),(0,[z7,z2,z3,z158,z4,z5]),(0,[z7,z8,z3,z153,z5,z254]),(0,[z7,z2,z3,z5,z51,z263]),(0,[z422,z9,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z1014,z12]),(0,[z7,z9,z2,z3,z158,z5])],[(0,[z67,z2,z3,z127,z5,z12]),(0,[z44,z7,z2,z1039,z3,z5]),(0,[z692,z2,z3,z4,z513,z5]),(0,[z7,z2,z3,z4,z1163,z5]),(0,[z7,z2,z1097,z4,z5,z6])],[(0,[z1164,z7,z2,z3,z4,z6]),(0,[z7,z2,z1165,z3,z4,z5]),(1,[z2,z3,z4,z792,z6]),(0,[z7,z9,z2,z150,z3,z5]),(0,[z7,z873,z4,z181,z5,z6]),(0,[z7,z2,z3,z4,z5,z1166])]],
   [[(0,[z7,z2,z3,z346,z5,z443]),(0,[z7,z2,z1167,z3,z4,z5]),(0,[z7,z247,z3,z4,z128,z425]),(0,[z7,z2,z3,z4,z1168,z5]),(0,[z1169,z7,z2,z3,z4,z5])],[(0,[z7,z2,z3,z4,z5,z1170]),(0,[z288,z2,z4,z760,z5,z6]),(0,[z7,z423,z2,z3,z5,z246]),(0,[z7,z2,z3,z5,z1161,z12])],[(0,[z2,z3,z83,z511,z5,z6]),(0,[z44,z7,z8,z9,z3,z5]),(0,[z7,z637,z9,z2,z3,z5]),(0,[z7,z423,z2,z3,z5,z175]),(0,[z7,z21,z2,z4,z5,z812])],[(0,[z7,z1171,z2,z3,z5,z6]),(0,[z7,z9,z2,z3,z221,z5]),(0,[z1172,z7,z2,z3,z4,z5]),(0,[z37,z2,z4,z32,z13,z5]),(0,[z7,z2,z3,z4,z5,z1173]),(0,[z7,z2,z1174,z3,z4,z5]),(0,[z7,z2,z1175,z3,z4,z5]),(0,[z7,z2,z27,z3,z5,z51])],[(0,[z16,z9,z2,z3,z83,z5]),(0,[z26,z7,z2,z3,z5,z587]),(0,[z15,z7,z9,z2,z3,z5])],[(0,[z16,z2,z3,z83,z5,z120]),(0,[z7,z84,z3,z4,z5,z12]),(0,[z7,z8,z166,z153,z5,z6]),(0,[z7,z423,z2,z3,z4,z5]),(0,[z7,z131,z339,z3,z4,z5]),(0,[z7,z9,z2,z3,z5,z279])],[(0,[z1176,z7,z2,z3,z4,z6]),(0,[z7,z2,z1177,z3,z4,z5]),(0,[z7,z3,z4,z841,z5,z12])],[(0,[z7,z2,z3,z4,z5,z1178]),(0,[z7,z2,z1179,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1180]),(0,[z7,z9,z2,z3,z99,z5]),(0,[z54,z7,z568,z2,z5,z6]),(0,[z7,z8,z9,z339,z3,z5]),(0,[z189,z44,z7,z70,z3,z5]),(0,[z7,z476,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z1181,z5])]],
   [[(0,[z151,z31,z3,z4,z5,z380]),(0,[z7,z2,z3,z4,z5,z33]),(0,[z7,z2,z4,z5,z1182,z6]),(0,[z7,z2,z3,z4,z5,z1183]),(0,[z7,z2,z3,z1041,z5,z12])],[(0,[z67,z2,z126,z3,z127,z5]),(0,[z7,z9,z2,z3,z5,z454]),(0,[z7,z2,z1184,z3,z4,z5]),(0,[z7,z330,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z5,z1185]),(0,[z9,z2,z3,z34,z4,z5])],[(0,[z7,z1186,z2,z3,z4,z6]),(0,[z7,z30,z423,z2,z3,z5]),(0,[z1,z2,z27,z3,z4,z29]),(0,[z7,z423,z2,z3,z5,z217]),(0,[z177,z7,z3,z4,z13,z5]),(0,[z7,z9,z2,z166,z4,z5]),(0,[z7,z2,z178,z3,z35,z5]),(0,[z7,z3,z4,z13,z5,z12]),(1,[z7,z3,z4,z841,z5]),(0,[z7,z9,z2,z3,z146,z4]),(0,[z7,z2,z3,z4,z5,z1187])],[(0,[z7,z2,z3,z772,z5,z6]),(0,[z7,z2,z3,z4,z5,z1188]),(0,[z7,z9,z423,z2,z3,z5]),(0,[z665,z7,z481,z2,z3,z4])],[(0,[z7,z2,z3,z4,z5,z1189]),(0,[z7,z3,z4,z1190,z5,z6]),(0,[z7,z3,z4,z262,z13,z5]),(0,[z7,z2,z3,z4,z5,z1191]),(0,[z7,z18,z226,z4,z13,z5]),(0,[z7,z2,z1192,z3,z4,z5]),(0,[z7,z2,z3,z4,z783,z6]),(0,[z92,z2,z3,z4,z5,z644]),(0,[z7,z1193,z2,z3,z4,z5]),(0,[z63,z2,z3,z146,z4,z6])],[(0,[z7,z2,z3,z4,z1194,z6]),(0,[z7,z2,z3,z4,z5,z1195]),(0,[z7,z1196,z2,z3,z4,z5]),(0,[z7,z1197,z3,z4,z5,z6]),(0,[z1,z59,z3,z4,z29,z6]),(0,[z194,z2,z3,z4,z5,z68]),(0,[z7,z423,z2,z677,z3,z5]),(0,[z26,z7,z2,z339,z3,z5])],[(0,[z7,z3,z4,z262,z5,z6]),(0,[z347,z30,z9,z3,z4,z5]),(0,[z75,z7,z9,z2,z3,z5]),(0,[z7,z2,z1198,z4,z5,z6]),(0,[z7,z2,z1199,z3,z4,z5]),(0,[z7,z2,z1200,z3,z4,z5]),(0,[z7,z1186,z2,z3,z4,z12]),(0,[z7,z423,z2,z123,z3,z5]),(0,[z7,z2,z3,z1201,z5,z6]),(0,[z7,z2,z3,z4,z5,z220])],[(0,[z7,z2,z3,z4,z1202,z6]),(0,[z7,z2,z1203,z3,z4,z5])]],
   [[(0,[z7,z2,z1204,z3,z4,z5]),(0,[z7,z2,z1205,z4,z5,z6]),(0,[z7,z2,z27,z3,z5,z643]),(0,[z7,z155,z4,z181,z5,z6]),(0,[z7,z423,z2,z2,z3,z5]),(0,[z7,z775,z2,z3,z4,z116])],[(0,[z7,z2,z3,z4,z5,z1206]),(0,[z347,z30,z3,z4,z13,z5]),(0,[z7,z2,z1207,z4,z5,z6]),(0,[z7,z2,z1208,z4,z5,z6]),(0,[z26,z7,z2,z178,z3,z5]),(0,[z7,z339,z3,z4,z13,z5])],[(0,[z7,z3,z4,z262,z5,z12]),(0,[z7,z2,z27,z3,z633,z5]),(0,[z7,z2,z3,z1209,z5,z6]),(0,[z1210,z2,z3,z4,z5,z6])],[(0,[z7,z2,z150,z3,z5,z94]),(0,[z63,z2,z3,z4,z13,z5]),(0,[z2,z88,z34,z35,z5,z6]),(0,[z7,z9,z2,z305,z3,z5])],[(0,[z347,z2,z3,z4,z209,z6]),(0,[z151,z9,z31,z3,z4,z5]),(0,[z16,z2,z3,z83,z13,z5]),(0,[z7,z1211,z2,z3,z4,z5]),(0,[z0,z7,z423,z2,z3,z5]),(0,[z7,z2,z1212,z3,z4,z5]),(0,[z7,z2,z3,z132,z185,z475])],[(0,[z7,z2,z1213,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1214]),(0,[z7,z2,z3,z4,z1215,z5]),(0,[z7,z2,z3,z4,z5,z107]),(1,[z7,z2,z4,z5,z812])],[(0,[z7,z2,z3,z4,z5,z1216]),(0,[z7,z2,z3,z4,z5,z1217]),(0,[z7,z2,z3,z4,z1218,z6]),(0,[z16,z2,z3,z83,z5,z6])],[(0,[z7,z2,z3,z4,z1219,z6]),(0,[z7,z2,z3,z4,z5,z1220]),(0,[z1221,z2,z3,z4,z5,z6]),(0,[z7,z1222,z2,z3,z4,z5]),(0,[z7,z19,z2,z4,z5,z306]),(0,[z7,z2,z3,z4,z1223,z5]),(0,[z2,z3,z34,z146,z4,z6]),(0,[z79,z7,z2,z109,z4,z6])]],
   [[(0,[z7,z2,z3,z4,z5,z1224]),(0,[z7,z1225,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z443]),(0,[z7,z3,z4,z128,z783,z6]),(0,[z7,z9,z2,z3,z5,z115])],[(0,[z288,z9,z2,z58,z4,z5]),(0,[z110,z7,z3,z262,z5,z6]),(0,[z7,z2,z3,z4,z1226,z5])],[(0,[z7,z2,z3,z1227,z5,z6]),(0,[z16,z2,z3,z83,z5,z12]),(0,[z7,z2,z3,z4,z5,z1228]),(0,[z44,z7,z9,z70,z3,z5]),(0,[z189,z7,z2,z3,z35,z5]),(0,[z1229,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z13,z5,z51]),(0,[z48,z7,z481,z2,z3,z4])],[(0,[z1,z2,z3,z4,z792,z6]),(0,[z7,z2,z278,z3,z146,z4]),(0,[z189,z327,z7,z3,z4,z5])],[(0,[z7,z135,z3,z4,z128,z6]),(0,[z7,z2,z3,z4,z5,z10]),(0,[z7,z8,z2,z339,z3,z5]),(0,[z1230,z2,z3,z4,z5,z6]),(0,[z66,z7,z2,z3,z382,z6])],[(0,[z7,z2,z321,z4,z5,z6]),(0,[z7,z2,z3,z1231,z5,z6]),(0,[z7,z2,z3,z1232,z5,z6]),(0,[z7,z2,z27,z3,z5,z184]),(0,[z7,z2,z27,z865,z4,z5])],[(0,[z7,z2,z3,z4,z1233,z6]),(0,[z347,z30,z27,z3,z4,z5]),(0,[z7,z2,z3,z1234,z5,z6]),(0,[z7,z50,z873,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1235]),(0,[z7,z2,z1236,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z1237]),(0,[z7,z423,z2,z3,z207,z5]),(0,[z2,z3,z34,z4,z13,z5]),(0,[z7,z2,z3,z4,z5,z1238]),(0,[z7,z2,z4,z6,z800,z80])],[(0,[z401,z7,z2,z3,z4,z13]),(0,[z54,z26,z7,z2,z27,z5]),(0,[z7,z2,z27,z3,z5,z970])]],
   [[(0,[z7,z2,z3,z4,z5,z1239]),(0,[z7,z2,z3,z4,z5,z1240]),(0,[z59,z7,z9,z3,z4,z5]),(0,[z1241,z7,z2,z3,z4,z5]),(0,[z7,z1004,z2,z3,z5,z454]),(0,[z7,z3,z4,z188,z5,z12]),(0,[z7,z226,z873,z4,z5,z6]),(0,[z7,z8,z2,z178,z3,z5]),(0,[z401,z7,z329,z3,z4,z6]),(0,[z7,z2,z3,z185,z6,z728]),(0,[z48,z7,z170,z2,z3,z4])],[(0,[z7,z2,z1242,z3,z4,z5]),(0,[z104,z2,z3,z4,z5,z217]),(0,[z7,z2,z321,z4,z5,z12]),(0,[z358,z2,z3,z4,z5,z61]),(0,[z7,z2,z3,z4,z5,z1243]),(0,[z7,z2,z3,z1231,z5,z12]),(0,[z7,z1244,z2,z3,z4,z5]),(0,[z66,z7,z2,z64,z3,z14]),(0,[z7,z2,z3,z4,z5,z1245])],[(0,[z7,z2,z3,z4,z5,z1246]),(0,[z7,z9,z2,z3,z701,z5]),(1,[z7,z2,z3,z6,z728])],[(0,[z7,z2,z3,z4,z5,z49]),(0,[z59,z7,z3,z4,z13,z5]),(0,[z7,z2,z3,z4,z5,z1247]),(0,[z7,z21,z2,z4,z566,z5]),(0,[z7,z2,z3,z4,z5,z1248]),(0,[z7,z2,z3,z1249,z4,z5]),(0,[z7,z2,z123,z243,z5,z22])],[(0,[z1241,z110,z7,z2,z3,z5]),(0,[z44,z7,z70,z3,z13,z5]),(0,[z7,z9,z2,z3,z243,z5])],[(0,[z7,z2,z3,z4,z5,z1250]),(0,[z7,z423,z2,z3,z153,z5]),(0,[z7,z2,z3,z4,z5,z61]),(0,[z7,z423,z2,z3,z5,z154])],[(0,[z7,z8,z3,z153,z5,z6]),(0,[z44,z7,z70,z3,z5,z6]),(0,[z7,z645,z3,z4,z5,z12]),(0,[z1251,z7,z423,z2,z3,z5]),(0,[z78,z7,z423,z2,z3,z5])],[(0,[z7,z2,z3,z4,z360,z93])]],
   [[(0,[z7,z2,z3,z4,z5,z1252]),(0,[z7,z1253,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z1254,z5]),(0,[z1,z2,z4,z313,z29,z6]),(0,[z189,z7,z2,z3,z158,z5]),(0,[z7,z2,z3,z4,z5,z85]),(0,[z7,z247,z3,z4,z128,z13]),(0,[z92,z7,z423,z2,z3,z5]),(0,[z7,z2,z1255,z3,z4,z5])],[(0,[z422,z2,z3,z4,z5,z6]),(0,[z37,z2,z200,z4,z5,z6]),(0,[z7,z2,z1256,z3,z4,z5]),(0,[z7,z1257,z2,z3,z5,z6]),(0,[z1258,z2,z3,z4,z5,z6]),(0,[z1259,z2,z3,z4,z5,z6]),(0,[z7,z155,z9,z3,z35,z5]),(0,[z1260,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z1261,z5]),(0,[z7,z2,z3,z4,z1262,z5])],[(0,[z7,z2,z3,z4,z5,z1263]),(0,[z2,z84,z3,z4,z29,z6]),(0,[z7,z2,z3,z4,z5,z756]),(0,[z0,z9,z2,z3,z4,z112]),(0,[z7,z2,z3,z4,z5,z1264]),(0,[z7,z8,z3,z153,z5,z12]),(0,[z44,z7,z27,z70,z3,z5]),(0,[z7,z9,z2,z88,z35,z5]),(0,[z1265,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z970])],[(0,[z7,z2,z1266,z3,z4,z5]),(0,[z7,z9,z2,z3,z146,z35]),(0,[z7,z2,z3,z132,z160,z6])],[(0,[z7,z2,z3,z4,z5,z1267]),(0,[z7,z2,z3,z4,z5,z1268]),(0,[z1,z2,z3,z4,z356,z29]),(0,[z7,z745,z2,z3,z4,z5]),(0,[z7,z18,z226,z4,z5,z275]),(0,[z7,z2,z3,z5,z175,z246]),(0,[z63,z9,z2,z3,z4,z5]),(0,[z7,z2,z787,z3,z35,z5])],[(0,[z7,z2,z3,z1269,z5,z6]),(0,[z422,z2,z3,z4,z5,z12]),(0,[z7,z3,z4,z241,z5,z12])],[(0,[z152,z1,z2,z3,z4,z29]),(0,[z104,z2,z3,z4,z5,z255]),(0,[z1270,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z4,z859,z6]),(0,[z7,z2,z27,z3,z460,z5]),(0,[z7,z752,z2,z4,z5,z6]),(0,[z7,z2,z27,z3,z132,z185])],[(0,[z7,z18,z423,z2,z3,z5]),(0,[z7,z226,z70,z35,z5,z6]),(0,[z7,z423,z2,z3,z11,z5]),(0,[z7,z423,z2,z3,z105,z5]),(0,[z7,z2,z3,z4,z11,z116]),(0,[z54,z26,z7,z2,z5,z6]),(0,[z7,z2,z3,z4,z5,z1271]),(0,[z7,z2,z3,z4,z105,z116])]],
   [[(0,[z7,z2,z3,z4,z5,z1272]),(0,[z7,z2,z3,z4,z1273,z5]),(0,[z7,z423,z2,z3,z83,z5]),(0,[z59,z7,z27,z3,z4,z5]),(0,[z7,z1274,z2,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1275]),(0,[z7,z155,z321,z4,z5,z6]),(0,[z7,z2,z4,z5,z6,z800]),(0,[z7,z448,z2,z3,z105,z5])],[(0,[z7,z2,z3,z4,z5,z1276]),(0,[z59,z7,z3,z4,z154,z6]),(0,[z7,z3,z4,z5,z12,z390]),(0,[z7,z155,z3,z4,z5,z1238]),(0,[z7,z2,z3,z4,z1277,z5])],[(0,[z1278,z7,z3,z4,z262,z5]),(0,[z7,z2,z70,z321,z5,z6]),(0,[z7,z423,z2,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z1279]),(0,[z7,z1280,z2,z3,z4,z5])],[(0,[z54,z26,z7,z2,z5,z12]),(0,[z7,z448,z2,z3,z5,z6]),(0,[z7,z3,z4,z5,z6,z1281]),(0,[z7,z2,z3,z4,z1282,z6]),(0,[z7,z2,z3,z5,z970,z115])],[(0,[z7,z1283,z3,z4,z5,z6]),(0,[z1278,z7,z2,z3,z4,z5]),(0,[z7,z9,z2,z226,z35,z5]),(0,[z422,z2,z27,z3,z4,z5]),(0,[z7,z1284,z2,z3,z4,z5]),(0,[z7,z423,z2,z3,z5,z116]),(0,[z7,z2,z3,z4,z105,z341]),(0,[z7,z1285,z3,z4,z5,z6])],[(0,[z7,z2,z1286,z4,z5,z6]),(0,[z7,z2,z3,z4,z5,z1287]),(0,[z7,z3,z4,z783,z154,z6]),(0,[z7,z2,z278,z3,z243,z5])],[(0,[z7,z2,z3,z4,z5,z1288]),(0,[z7,z2,z150,z3,z13,z5]),(0,[z1065,z7,z2,z150,z3,z5]),(0,[z7,z2,z27,z150,z3,z5]),(0,[z7,z423,z2,z3,z5,z12]),(0,[z7,z3,z4,z5,z12,z404]),(0,[z189,z7,z423,z2,z3,z5]),(0,[z7,z2,z3,z4,z5,z1289]),(0,[z7,z9,z2,z3,z100,z5])],[(0,[z7,z2,z3,z5,z454,z356]),(0,[z7,z2,z3,z1290,z5,z6]),(0,[z7,z1291,z2,z3,z4,z5]),(0,[z7,z50,z4,z181,z5,z94]),(1,[z7,z8,z339,z3,z5]),(0,[z7,z155,z70,z3,z5,z6]),(0,[z7,z423,z2,z3,z5,z51]),(0,[z7,z448,z2,z3,z5,z12]),(0,[z7,z2,z3,z4,z5,z587]),(0,[z401,z63,z2,z3,z4,z6]),(0,[z7,z1292,z2,z3,z4,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 513) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 513).take 507) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1020).take 337) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1357)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [513, 507, 337] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 72).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 72).take 62).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 134).take 68).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 202).take 54).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [72, 62, 68, 54] = true :=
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

end PEqualNP.Outside.L_meta_85307

theorem PEqualNP.Outside.L_meta_85307 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007716992 * 2 ^ 32 + 4007690368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007716992 * 2 ^ 32 + 4007690368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85307.solve