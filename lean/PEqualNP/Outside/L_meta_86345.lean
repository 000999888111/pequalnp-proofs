import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86345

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
  Nat.testBit (4008372904 * 2 ^ 32 + 4007714816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x200160b5b30f0f0c#64 ++ 0x0800582d6cc3c3c3#64 ++ 0xf447e3fff71f1f1d#64 ++ 0xbd11f8fffdc7c7c7#64 : BitVec 256),
   (0x419b0d8c53636360#64 ++ 0x1066c36314d8d8d8#64 ++ 0xfbbb1d8c7be3e3e2#64 ++ 0xfeeec7631ef8f8f8#64 : BitVec 256),
   (0x0c2c160e8c01b5b4#64 ++ 0x430b0583a3006d6d#64 ++ 0x7c3c1e0f8c03ffff#64 ++ 0xdf0f0783e300ffff#64 : BitVec 256),
   (0x8ec01bd00db402d8#64 ++ 0x23b006f4036d00b6#64 ++ 0xefc01ff00ffc03ff#64 ++ 0xfbf007fc03ff00ff#64 : BitVec 256),
   (0x1f77a0000edad800#64 ++ 0x87dde80003b6b600#64 ++ 0xbfffe0000ffffc00#64 ++ 0xeffff80003ffff00#64 : BitVec 256),
   (0x1ffedf6b60000001#64 ++ 0x07ffb7dad8000000#64 ++ 0xdffffffff0000000#64 ++ 0xf7fffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0c0012000c000090 0x0300048003000024 0x6c001e000c0003ff 0xdb000780030000ff

def z1 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z2 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0xbfffe0000ffffc00 0xeffff80003ffff00

def z3 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0xdffffffff0000000 0xf7fffffffc000000

def z4 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0xf447e3fff71f1f1d 0xbd11f8fffdc7c7c7

def z5 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z6 : W := mkw 0x8eec1fde8db5b7fc 0x63bb07f7a36d6dff 0xfffc1fff8fffffff 0xffff07ffe3ffffff

def z7 : W := mkw 0x0113000002424000 0x0044c00000909000 0xbbbb00000be3e000 0xeeeec00002f8f800

def z8 : W := mkw 0x1e64a0000c989800 0x8799280003262600 0x0444e000041c1c00 0x0111380001070700

def z9 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z10 : W := mkw 0x0000402120000000 0x0000100848000000 0xd447e3fff0000000 0xb511f8fffc000000

def z11 : W := mkw 0x419b4dad73636360 0x1066d36b5cd8d8d8 0xfffffffffbe3e3e2 0xfffffffffef8f8f8

def z12 : W := mkw 0x0e4120000edad800 0x8390480003b6b600 0xafc000000ffffc00 0xebf0000003ffff00

def z13 : W := mkw 0x2c2d762fbe0bbdb4 0x4b0b5d8bef82ef6d 0x7c3ffe0ffc03ffff 0xdf0fff83ff00ffff

def z14 : W := mkw 0x1f7fa40e8edbfd24 0xc7dfe903a3b6ff49 0xbfffe00f8ffffc00 0xeffff803e3ffff00

def z15 : W := mkw 0x20006031a00c0c0c 0x0800180c68030303 0x0444e273841c1c1d 0x0111389ce1070707

def z16 : W := mkw 0x93d2c9f161b40249 0x24f4b27c586d0092 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z17 : W := mkw 0x200040b5b105070c 0x0800102d6c4141c3 0x740403fff4031f1d 0x9d0100fffd00c7c7

def z18 : W := mkw 0x4d9b1f8c5f6363f0 0x1366c7e317d8d8fc 0xffbb1f8c7fe3e3ff 0xffeec7e31ff8f8ff

def z19 : W := mkw 0x5fffad8c5ffbfb60 0x97ffeb6317fefed8 0xfffffd8c7fffffe2 0xffffff631ffffff8

def z20 : W := mkw 0x1f7680000cd0d000 0x87dda00003343400 0x9fffe00008e0e000 0xe7fff80002383800

def z21 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0x20000000071f1f1d 0x0800000001c7c7c7

def z22 : W := mkw 0x1ffedffb61040209 0x07ffb7fed8410082 0xfffffffff71c031d 0xfffffffffdc700c7

def z23 : W := mkw 0x0c2c160a0c00b0b0 0x430b058283002c2c 0x08381c000800e0e2 0x420e070002003838

def z24 : W := mkw 0x200160b1330e0a08 0x0800582c4cc38282 0x8043e1f0731c0000 0x2010f87c1cc70000

def z25 : W := mkw 0x8ec85ffb6db402d9 0x23b217fedb6d00b6 0xefc01ffffffc03ff 0xfbf007ffffff00ff

def z26 : W := mkw 0x0c2c160e00012120 0x030b058380004848 0x7c3c1e0f8803e3e2 0xdf0f0783e200f8f8

def z27 : W := mkw 0x0c2c160a00000000 0x030b058280000000 0x5c3c1e0f80000000 0xd70f0783e0000000

def z28 : W := mkw 0x13dacd6960000001 0x04f6b35a58000000 0xdbfbfdfc70000000 0xf6feff7f1c000000

def z29 : W := mkw 0x00012000020a0800 0x0000480000828200 0xb447e000071f1c00 0xad11f80001c7c700

def z30 : W := mkw 0x3f77e0b5bfdfdf0c 0x8fddf82d6ff7f7c3 0xffffe3ffffffff1d 0xfffff8ffffffffc7

def z31 : W := mkw 0x1f7680000cd0d000 0x87dda00003343400 0x0bb8000008e0e000 0x42ee000002383800

def z32 : W := mkw 0x200040b5b105070c 0x0800102d6c4141c3 0x400003fff000031d 0x100000fffc0000c7

def z33 : W := mkw 0x0000000480010504 0x0000000120004141 0x2000000004031f1d 0x080000000100c7c7

def z34 : W := mkw 0x0000000480010504 0x0000000120004141 0x4000020f8000031d 0x10000083e00000c7

def z35 : W := mkw 0x419b0d8853626260 0x1066c36214d89898 0x8bbb1d807be0e0e2 0x62eec7601ef83838

def z36 : W := mkw 0x0008040c00012120 0x0002010300004848 0x78381c0c0803e3e2 0xde0e07030200f8f8

def z37 : W := mkw 0x4dbf1f8edf63f7f4 0x536fc7e3b7d8fdfd 0xffbf1f8fffe3ffff 0xffefc7e3fff8ffff

def z38 : W := mkw 0x002c040e8001b524 0x400b0103a0006d49 0x103c000f8003fc00 0x040f0003e000ff00

def z39 : W := mkw 0x1e64d26320000001 0x07993498c8000000 0x0444e27380000000 0x0111389ce0000000

def z40 : W := mkw 0x419a0d0840606060 0x1066834210181818 0x0bb81c0008e0e0e2 0x42ee070002383838

def z41 : W := mkw 0x1ffedf6bec009495 0x47ffb7dafb002525 0xdffffffff4001c1d 0xf7fffffffd000707

def z42 : W := mkw 0x0000009001040208 0x0000002400410082 0xe44003f0071c031d 0xb91000fc01c700c7

def z43 : W := mkw 0x8ec01b400cb000d0 0x23b006d0032c0034 0xcfc01ff008e000e2 0xf3f007fc02380038

def z44 : W := mkw 0x0c2c160a8c009494 0x430b0582a3002525 0x5c3c1e0f84001c1d 0xd70f0783e1000707

def z45 : W := mkw 0x1ff7bb400edad800 0x87fdeed003b6b600 0xfffffff00ffffc00 0xfffffffc03ffff00

def z46 : W := mkw 0x1f7fe42b6edad801 0x87dff90adbb6b600 0xbfffe00ffffffc00 0xeffff803ffffff00

def z47 : W := mkw 0x0c2400000c009000 0x0309000003002400 0x0404000004001c00 0x0101000001000700

def z48 : W := mkw 0x0008160e800125b4 0x40020583a000496d 0x40001e0f800003ff 0x10000783e00000ff

def z49 : W := mkw 0xa00120949fbf0fdc 0x2800482527efc3f7 0x200000000fff1fff 0x0800000003ffc7ff

def z50 : W := mkw 0x8eec1f4e8cb1b5f4 0x63bb07d3a32c6d7d 0x7fbc1e0f8ce3ffff 0xdfef0783e338ffff

def z51 : W := mkw 0x8ec81fde8db527fc 0x63b207f7a36d49ff 0xefc01fff8ffc03ff 0xfbf007ffe3ff00ff

def z52 : W := mkw 0x82c0094000b00040 0x20b00250002c0010 0x0380000000e00000 0x00e0000000380000

def z53 : W := mkw 0x1f76800000000000 0x07dda00000000000 0x9fffe00000000000 0xe7fff80000000000

def z54 : W := mkw 0x1fffff6b6edad801 0x87ffffdadbb6b600 0xfffffffffffffc00 0xffffffffffffff00

def z55 : W := mkw 0x33d3e9f1730e0a09 0x0cf4fa7c5cc38282 0x83c3e1f0731c0000 0x20f0f87c1cc70000

def z56 : W := mkw 0x419a0d0840606060 0x1066834210181818 0xdbbb1d8c78e0e0e2 0xf6eec7631e383838

def z57 : W := mkw 0x5fffdfef73636361 0x17fff7fbdcd8d8d8 0xfffffffffbe3e3e2 0xfffffffffef8f8f8

def z58 : W := mkw 0x0c2d168e9f03b7b4 0x430b45a3a7c0eded 0xfc3f1f8fff03ffff 0xff0fc7e3ffc0ffff

def z59 : W := mkw 0x0e4000000c900000 0x0390000003240000 0xafc000000ffc0000 0xebf0000003ff0000

def z60 : W := mkw 0x1ffedf6b6c900001 0x07ffb7dadb240000 0xfffffffffffc0000 0xffffffffffff0000

def z61 : W := mkw 0x11bedf6b60000001 0x046fb7dad8000000 0x503ffffff0000000 0x140ffffffc000000

def z62 : W := mkw 0x1ffe9f4a40000001 0x07ffa7d290000000 0x0bb81c0000000000 0x42ee070000000000

def z63 : W := mkw 0x8ec01b400cb000d0 0x23b006d0032c0034 0x0b801c0008e000e2 0x42e0070002380038

def z64 : W := mkw 0x1353a00002da4800 0x84d4e80000b69200 0x83c3e00003fc0000 0x20f0f80000ff0000

def z65 : W := mkw 0x13d2894040000001 0x04f4a25010000000 0x0380000000000000 0x00e0000000000000

def z66 : W := mkw 0x53dbcded73636361 0x14f6f37b5cd8d8d8 0xfbfbfdfc7be3e3e2 0xfefeff7f1ef8f8f8

def z67 : W := mkw 0x619b4dbdf367676c 0x1866d36f7cd9d9db 0xfbbb1ffffbe3e3ff 0xfeeec7fffef8f8ff

def z68 : W := mkw 0x0e6c160e8c91b5b4 0x439b0583a3246d6d 0xfffc1e0f8fffffff 0xffff0783e3ffffff

def z69 : W := mkw 0x9ffedffb6db402d9 0x27ffb7fedb6d00b6 0xfffffffffffc03ff 0xffffffffffff00ff

def z70 : W := mkw 0x20016025b20b0d04 0x080058096c82c341 0x1007e00ff0031c00 0x0401f803fc00c700

def z71 : W := mkw 0x200160b1b30e0e0c 0x0800582c6cc38383 0x8447e3f3f71c1c1d 0x2111f8fcfdc70707

def z72 : W := mkw 0x600160b5b36f6f6c 0x1800582d6cdbdbdb 0xf447e3ffffffffff 0xbd11f8ffffffffff

def z73 : W := mkw 0x019a0d8841200240 0x0066836210480090 0xfbbb1d8c7be003e2 0xfeeec7631ef800f8

def z74 : W := mkw 0xcfdb1fcc5ff363f0 0x33f6c7f317fcd8fc 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z75 : W := mkw 0x0c2c160a00000000 0x030b058280000000 0x08381c0000000000 0x420e070000000000

def z76 : W := mkw 0x3fffffffff0fbfbd 0x4fffffffffc3efef 0xffffffffff1fffff 0xffffffffffc7ffff

def z77 : W := mkw 0x4193098453634340 0x1064c26114d8d0d0 0xf383018c73e30300 0xbce0c0631cf8c0c0

def z78 : W := mkw 0x5ffe9f4a40606061 0x17ffa7d290181818 0x0bb81c0008e0e0e2 0x42ee070002383838

def z79 : W := mkw 0x8e4012500c940098 0x2390049403250026 0x04400270041c001d 0x0110009c01070007

def z80 : W := mkw 0xcfdb1fdc5ff763f8 0x33f6c7f717fdd8fe 0xfffb1ffc7fffe3ff 0xfffec7ff1ffff8ff

def z81 : W := mkw 0x0c24120200000000 0x0309048080000000 0x0404020380000000 0x01010080e0000000

def z82 : W := mkw 0x00885f6b60000001 0x002217dad8000000 0x40001ffff0000000 0x100007fffc000000

def z83 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0x44401ff0041c03ff 0x111007fc010700ff

def z84 : W := mkw 0x0c2412068c01b5b4 0x43090481a3006d6d 0x240402038c03ffff 0x09010080e300ffff

def z85 : W := mkw 0x0001008413030300 0x0000402104c0c0c0 0xf003018c73030300 0xbc00c0631cc0c0c0

def z86 : W := mkw 0x619b6dbdf36f6f6c 0x1866db6f7cdbdbdb 0xffffffffffffffff 0xffffffffffffffff

def z87 : W := mkw 0x0000000480010504 0x0000000120004141 0x7404020f84031f1d 0x9d010083e100c7c7

def z88 : W := mkw 0x0c2412028c009494 0x43090480a3002525 0x0404020384001c1d 0x01010080e1000707

def z89 : W := mkw 0x200040b5b105070c 0x0800102d6c4141c3 0xd447e3fff000031d 0xb511f8fffc0000c7

def z90 : W := mkw 0x1f7ec42b60000001 0x07dfb10ad8000000 0x9fffe00ff0000000 0xe7fff803fc000000

def z91 : W := mkw 0x200060b1a10c0e0c 0x0800182c68430383 0xe444e3f3871c1f1d 0xb91138fce1c707c7

def z92 : W := mkw 0x419b1f8ed36367f4 0x5066c7e3b4d8d9fd 0xfbbb1f8ffbe3e3ff 0xfeeec7e3fef8f8ff

def z93 : W := mkw 0x5fffdfefff63f7f5 0x57fff7fbffd8fdfd 0xffffffffffe3ffff 0xfffffffffff8ffff

def z94 : W := mkw 0x0000526320000001 0x00001498c8000000 0x0000027380000000 0x0000009ce0000000

def z95 : W := mkw 0x0ec01bc001200240 0x03b006f000480090 0xefc01ff00be003e2 0xfbf007fc02f800f8

def z96 : W := mkw 0x113ec42b60000001 0x044fb10ad8000000 0xd47fe3fff0000000 0xb51ff8fffc000000

def z97 : W := mkw 0x1f7fb60e8edbfdb4 0xc7dfed83a3b6ff6d 0xfffffe0f8fffffff 0xffffff83e3ffffff

def z98 : W := mkw 0x3353e0b5b3df4f0c 0x8cd4f82d6cf7d3c3 0xf7c7e3fff7ff1f1d 0xbdf1f8fffdffc7c7

def z99 : W := mkw 0x8c801bd00d2402d8 0x232006f4034900b6 0x6c001ff00c0003ff 0xdb0007fc030000ff

def z100 : W := mkw 0x9ff7bbd00ffedad8 0xa7fdeef403ffb6b6 0xfffffff00fffffff 0xfffffffc03ffffff

def z101 : W := mkw 0x1f77a000020a0800 0x07dde80000828200 0xbfffe000071f1c00 0xeffff80001c7c700

def z102 : W := mkw 0x019b0d8c53030300 0x0066c36314c0c0c0 0xfbbb1d8c73030300 0xfeeec7631cc0c0c0

def z103 : W := mkw 0x1ffedf6fec01b5b5 0x47ffb7dbfb006d6d 0xfffffffffc03ffff 0xffffffffff00ffff

def z104 : W := mkw 0x1137a000024ad800 0x844de8000092b600 0x103fe0000003fc00 0x040ff8000000ff00

def z105 : W := mkw 0x80801bd0012402d8 0x202006f4004900b6 0x40001ff0000003ff 0x100007fc000000ff

def z106 : W := mkw 0x113ec42b60000001 0x044fb10ad8000000 0x103fe00ff0000000 0x040ff803fc000000

def z107 : W := mkw 0x800000900db402d8 0x20000024036d00b6 0x200000000ffc03ff 0x0800000003ff00ff

def z108 : W := mkw 0x200040b131040208 0x0800102c4c410082 0x000001f070000000 0x0000007c1c000000

def z109 : W := mkw 0x4193098053624240 0x1064c26014d89090 0x8383018073e00000 0x20e0c0601cf80000

def z110 : W := mkw 0x1f7fa40c0edbf920 0x87dfe90303b6fe48 0xfffffc0c0fffffe2 0xffffff0303fffff8

def z111 : W := mkw 0x0001008413030300 0x0000402104c0c0c0 0x2000000003030300 0x0800000000c0c0c0

def z112 : W := mkw 0x1024c02320000001 0x04093008c8000000 0x0004e00380000000 0x00013800e0000000

def z113 : W := mkw 0x9ffedf7b6c940099 0x27ffb7dedb250026 0xdffffffff41c001d 0xf7fffffffd070007

def z114 : W := mkw 0x1e64b2028c989c94 0xc7992c80a3262725 0x0444e203841c1c1d 0x01113880e1070707

def z115 : W := mkw 0x8ec01bd48db507dc 0x23b006f5236d41f7 0xffc41fff8fff1fff 0xfff107ffe3ffc7ff

def z116 : W := mkw 0x0c0012000c000090 0x0300048003000024 0x08001c00080000e2 0x4200070002000038

def z117 : W := mkw 0x4193098053624240 0x1064c26014d89090 0xeb831d807be003e2 0xfae0c7601ef800f8

def z118 : W := mkw 0x00012090030e0a08 0x0000482400c38282 0xf447e3f0071f1f1d 0xbd11f8fc01c7c7c7

def z119 : W := mkw 0x808009900db402d8 0x20200264036d00b6 0xeb801d800ffc03ff 0xfae0076003ff00ff

def z120 : W := mkw 0x2c2560b5bf0f9f0c 0x0b09582d6fc3e7c3 0xfc7fe3ffff1fff1d 0xff1ff8ffffc7ffc7

def z121 : W := mkw 0x0c2c160e800125b4 0x430b0583a000496d 0x5c3c1e0f800003ff 0xd70f0783e00000ff

def z122 : W := mkw 0x40880d8c51212360 0x10220363144848d8 0x40001d8c700003e2 0x100007631c0000f8

def z123 : W := mkw 0x1fffff6b624ad801 0x87ffffdad892b600 0xdffffffff003fc00 0xf7fffffffc00ff00

def z124 : W := mkw 0x1f7780000ed2d000 0x87dde00003b4b400 0xbbbb00000be3e000 0xeeeec00002f8f800

def z125 : W := mkw 0x5fffdfeb73624241 0x17fff7fadcd89090 0xdffffffff3e00000 0xf7fffffffcf80000

def z126 : W := mkw 0x0e6400000c909000 0x0399000003242400 0xbffc00000ffffc00 0xefff000003ffff00

def z127 : W := mkw 0x1e6cd66fac01b5b5 0x479b359beb006d6d 0x7c7cfe7f8c03ffff 0xdf1f3f9fe300ffff

def z128 : W := mkw 0x4193098453636360 0x1064c26114d8d8d8 0xa38301807be3e3e2 0x28e0c0601ef8f8f8

def z129 : W := mkw 0x1f76c02120000000 0x07ddb00848000000 0xdfffe3fff0000000 0xf7fff8fffc000000

def z130 : W := mkw 0x2ec17bf5b30f0f0c 0x0bb05efd6cc3c3c3 0xffc7fffff71f1f1d 0xfff1fffffdc7c7c7

def z131 : W := mkw 0x5fff8d8c53636360 0x17ffe36314d8d8d8 0xfffffd8c7be3e3e2 0xffffff631ef8f8f8

def z132 : W := mkw 0x0c2c040e8c01b524 0x430b0103a3006d49 0x3c3c000f8c03fc00 0xcf0f0003e300ff00

def z133 : W := mkw 0x3ffffffff30f0f0d 0x0ffffffffcc3c3c3 0xfffffffff71f1f1d 0xfffffffffdc7c7c7

def z134 : W := mkw 0x60884dbdf125276c 0x1822136f7c4949db 0x40001ffff00003ff 0x100007fffc0000ff

def z135 : W := mkw 0x0c2c562fac01b5b4 0x430b158beb006d6d 0xfc7ffffffc03ffff 0xff1fffffff00ffff

def z136 : W := mkw 0x019a0d0840000000 0x0066834210000000 0xdbbb1d8c70000000 0xf6eec7631c000000

def z137 : W := mkw 0x1e64a0000c989800 0x8799280003262600 0xafc4e0000ffc1c00 0xebf1380003ff0700

def z138 : W := mkw 0x1ffedf6b6c000091 0x07ffb7dadb000024 0xfffffffffc0003ff 0xffffffffff0000ff

def z139 : W := mkw 0x8e4000900db402d8 0x23900024036d00b6 0xafc000000ffc03ff 0xebf0000003ff00ff

def z140 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x48381e0f8800e3ff 0x520e0783e20038ff

def z141 : W := mkw 0x5fff8d8c5ff3f360 0x97ffe36317fcfcd8 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z142 : W := mkw 0x8ee41bd00db492d8 0x23b906f4036d24b6 0xfffc1ff00fffffff 0xffff07fc03ffffff

def z143 : W := mkw 0x0008160a000020b0 0x400205828000082c 0x00001c00000000e2 0x0000070000000038

def z144 : W := mkw 0x8e4012500c940098 0x2390049403250026 0x6c401e700c1c03ff 0xdb10079c030700ff

def z145 : W := mkw 0x313fe42ff20b0d05 0x0c4ff90bfc82c341 0x103fe00ff0031c00 0x040ff803fc00c700

def z146 : W := mkw 0x1f76d26320000001 0x07ddb498c8000000 0x9fffe27380000000 0xe7fff89ce0000000

def z147 : W := mkw 0x93d3a9d003fe4a48 0xa4f4ea7400ff9292 0x83c3e1f003fc0000 0x20f0f87c00ff0000

def z148 : W := mkw 0x1f77800002424000 0x07dde00000909000 0xbfffe0000be3e000 0xeffff80002f8f800

def z149 : W := mkw 0x000000000cd0d000 0x8000000003343400 0x0000000008e0e000 0x0000000002383800

def z150 : W := mkw 0x3f77a0949fdfdf0c 0x8fdde82527f7f7c3 0xbfffe0000fffff1d 0xeffff80003ffffc7

def z151 : W := mkw 0x1e65a0000e9a9800 0x8799680003a6a600 0xb447e000071f1c00 0xad11f80001c7c700

def z152 : W := mkw 0x1ff7a9800ffada40 0x87fdea6003feb690 0xfffffd800fffffe2 0xffffff6003fffff8

def z153 : W := mkw 0x13d2c96160000001 0x04f4b25858000000 0x83c3e1f070000000 0x20f0f87c1c000000

def z154 : W := mkw 0x200120949f0fbfbc 0x4800482527c3efef 0x200000000f1fffff 0x0800000003c7ffff

def z155 : W := mkw 0x1e6cd66b20000001 0x079b359ac8000000 0x5c7cfe7f80000000 0xd71f3f9fe0000000

def z156 : W := mkw 0x4080098051200240 0x1020026014480090 0x0000018070000000 0x000000601c000000

def z157 : W := mkw 0x3ffeff7be00c0c0d 0x0fffbfdef8030303 0xdffffffff41c1c1d 0xf7fffffffd070707

def z158 : W := mkw 0x208169b5b32f0f4c 0x08205a6d6ccbc3d3 0xffc7ffffffff1fff 0xfff1ffffffffc7ff

def z159 : W := mkw 0x1eecdf6b60000001 0x07bb37dad8000000 0x4444fffff0000000 0x11113ffffc000000

def z160 : W := mkw 0x419b0d9c53676368 0x1066c36714d9d8da 0xfffb1ffc7fffe3ff 0xfffec7ff1ffff8ff

def z161 : W := mkw 0x20002010800c0c0c 0x0800080420030303 0x00000000041c1c1d 0x0000000001070707

def z162 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x143c020f8403fc1d 0x050f0083e100ff07

def z163 : W := mkw 0x5fffffef7ffbfb61 0x97fffffbdffefed8 0xffffffffffffffe2 0xfffffffffffffff8

def z164 : W := mkw 0x0ec01b4000000000 0x03b006d000000000 0xcfc01ff000000000 0xf3f007fc00000000

def z165 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0x0ffcfe7380000000 0x43ff3f9ce0000000

def z166 : W := mkw 0x53dbad8c53fb6b60 0x94f6eb6314fedad8 0xfbfbfd8c7bffe3e2 0xfefeff631efff8f8

def z167 : W := mkw 0x000000048c01b5b4 0x4000000123006d6d 0x200000000c03ffff 0x080000000300ffff

def z168 : W := mkw 0x0d3700000e42d000 0x034dc0000390b400 0xbfbf00000fe3fc00 0xefefc00003f8ff00

def z169 : W := mkw 0x619b2d9cd36f6f6c 0x1866cb6734dbdbdb 0xfbbb1d8c7fffffff 0xfeeec7631fffffff

def z170 : W := mkw 0x313fe4bff30f0f0d 0x0c4ff92ffcc3c3c3 0xf47fe3fff71f1f1d 0xbd1ff8fffdc7c7c7

def z171 : W := mkw 0x0080098001200240 0x0020026000480090 0xeb801d800be003e2 0xfae0076002f800f8

def z172 : W := mkw 0x002c040e8001b524 0x400b0103a0006d49 0x783c1c0f8803ffe2 0xde0f0703e200fff8

def z173 : W := mkw 0xc19b1fdc536763f8 0x3066c7f714d9d8fe 0xfbbb1ffc7be3e3ff 0xfeeec7ff1ef8f8ff

def z174 : W := mkw 0x4c2d168e9f63f7f4 0x530b45a3a7d8fdfd 0x7c3c1e0f8fe3ffff 0xdf0f0783e3f8ffff

def z175 : W := mkw 0x419b0d0842626060 0x1066c34210989818 0xbbbb1c000be3e0e2 0xeeeec70002f8f838

def z176 : W := mkw 0x1f77a0048edbdd04 0x87dde80123b6f741 0xffffe20f8fffff1d 0xfffff883e3ffffc7

def z177 : W := mkw 0x8eec1fda0db402d8 0x23bb07f6836d00b6 0xfffc1fff8ffc03ff 0xffff07ffe3ff00ff

def z178 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0x8bfbfdf070000000 0x62feff7c1c000000

def z179 : W := mkw 0x5ffe8d084cf0f060 0x97ffa342133c3c18 0x0bb81c0008e0e0e2 0x42ee070002383838

def z180 : W := mkw 0x419b0d0c52636160 0x1066c3431498d858 0x1bbb1c0c78e3e0e2 0x46eec7031e38f838

def z181 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0x600003fff71f1f1d 0x180000fffdc7c7c7

def z182 : W := mkw 0x411b040c52436120 0x1046c1031490d848 0x103b000c7003e000 0x040ec0031c00f800

def z183 : W := mkw 0x0008160a00000000 0x0002058280000000 0x40001e0f80000000 0x10000783e0000000

def z184 : W := mkw 0x0113000002424000 0x0044c00000909000 0x103b00000003e000 0x040ec0000000f800

def z185 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0x87c003f007fc001d 0x21f000fc01ff0007

def z186 : W := mkw 0x5ff7a9805ffada40 0x97fdea6017feb690 0xbfffe1807ffffc00 0xeffff8601fffff00

def z187 : W := mkw 0x0008160e8c01b5b4 0x40020583a3006d6d 0x60001e0f8c03ffff 0x18000783e300ffff

def z188 : W := mkw 0x0e4000000c900000 0x0390000003240000 0x0b80000008e00000 0x42e0000002380000

def z189 : W := mkw 0x20885ffff105070d 0x082217fffc4141c3 0x40001ffff000031d 0x100007fffc0000c7

def z190 : W := mkw 0x000120000edad800 0x8000480003b6b600 0x200000000ffffc00 0x0800000003ffff00

def z191 : W := mkw 0x1ffedf6b6cd0d001 0x87ffb7dadb343400 0xdffffffff8e0e000 0xf7fffffffe383800

def z192 : W := mkw 0x1e65a0000edad800 0x8799680003b6b600 0x2444e0000ffffc00 0x0911380003ffff00

def z193 : W := mkw 0x9fd3bbd00ffe4ad8 0xa7f4eef403ff92b6 0xefc3fff00ffc03ff 0xfbf0fffc03ff00ff

def z194 : W := mkw 0x2c2572b7bf0f9f9c 0x4b095cadefc3e7e7 0xf447e3fff71f1f1d 0xbd11f8fffdc7c7c7

def z195 : W := mkw 0x0024000280009404 0x40090000a0002501 0x0004000380001c00 0x00010000e0000700

def z196 : W := mkw 0x20006035a00d0d0c 0x0800180d68034343 0x7444e27f841f1f1d 0x9d11389fe107c7c7

def z197 : W := mkw 0x82c009d001b40248 0x20b00274006d0092 0x83c001f003fc0000 0x20f0007c00ff0000

def z198 : W := mkw 0x8eec1f4a0cb0b0f0 0x63bb07d2832c2c3c 0x0bb81c0008e0e0e2 0x42ee070002383838

def z199 : W := mkw 0x002c160e8001b5b4 0x400b0583a0006d6d 0x503c1e0f8003ffff 0x140f0783e000ffff

def z200 : W := mkw 0x8cac1fde8d25b7fc 0x632b07f7a3496dff 0x7c3c1fff8c03ffff 0xdf0f07ffe300ffff

def z201 : W := mkw 0x1f77e0212edad800 0x87ddf8084bb6b600 0xffffe3fffffffc00 0xfffff8ffffffff00

def z202 : W := mkw 0x4001008413636360 0x1000402104d8d8d8 0x200000000be3e3e2 0x0800000002f8f8f8

def z203 : W := mkw 0xcfda1fd84df462f8 0x33f687f6137d18be 0xeff81ff00ffce3ff 0xfbfe07fc03ff38ff

def z204 : W := mkw 0x1f7680000cd0d000 0x87dda00003343400 0xaff800000ffce000 0xebfe000003ff3800

def z205 : W := mkw 0x0ec05b6120000000 0x03b016d848000000 0xdfc7fffff0000000 0xf7f1fffffc000000

def z206 : W := mkw 0xaec17bf5bfbf0fdc 0x2bb05efd6fefc3f7 0xffc7ffffffff1fff 0xfff1ffffffffc7ff

def z207 : W := mkw 0x0c2400000c009000 0x0309000003002400 0x3c3c00000c03fc00 0xcf0f00000300ff00

def z208 : W := mkw 0x1ffedf6b6c009001 0x07ffb7dadb002400 0xfffffffffc03fc00 0xffffffffff00ff00

def z209 : W := mkw 0x4193098053624240 0x1064c26014d89090 0xbbbb01807be3e000 0xeeeec0601ef8f800

def z210 : W := mkw 0x1352800000000000 0x04d4a00000000000 0x83c3e00000000000 0x20f0f80000000000

def z211 : W := mkw 0x1353a00002da4800 0x84d4e80000b69200 0xb7c7e00007ff1c00 0xadf1f80001ffc700

def z212 : W := mkw 0x00885f6b60000001 0x002217dad8000000 0xd447fffff0000000 0xb511fffffc000000

def z213 : W := mkw 0x0008040c00012120 0x0002010300004848 0x40001c0c000003e2 0x10000703000000f8

def z214 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0x7404020f871f1f1d 0x9d010083e1c7c7c7

def z215 : W := mkw 0x0dbe1f0a40000000 0x036f87c290000000 0xdfbf1f8ff0000000 0xf7efc7e3fc000000

def z216 : W := mkw 0x000000948105070c 0x00000025204141c3 0xf44403ff871f1f1d 0xbd1100ffe1c7c7c7

def z217 : W := mkw 0x3353e0b133de4a08 0x8cd4f82c4cf79282 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z218 : W := mkw 0x0c2c160a0c00b0b0 0x430b058283002c2c 0x5c3c1e0f8800e0e2 0xd70f0783e2003838

def z219 : W := mkw 0x00012000020a0800 0x0000480000828200 0x20000000071f1c00 0x0800000001c7c700

def z220 : W := mkw 0x4009048c13636360 0x1002412304d8d8d8 0x78381c0c0be3e3e2 0xde0e070302f8f8f8

def z221 : W := mkw 0x800000000cb000d0 0x20000000032c0034 0x0000000008e000e2 0x0000000002380038

def z222 : W := mkw 0x9ff69bd00db402d8 0x27fda6f4036d00b6 0xfffffff00ffc03ff 0xfffffffc03ff00ff

def z223 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0x2bb800000ffffc00 0x4aee000003ffff00

def z224 : W := mkw 0x8e6c165e8c95b5bc 0x639b0597a3256d6f 0x7c7c1e7f8c1fffff 0xdf1f079fe307ffff

def z225 : W := mkw 0x3f7ff6bfbfdfffbc 0xcfdffdafeff7ffef 0xffffffffffffffff 0xffffffffffffffff

def z226 : W := mkw 0x20016025b20b0d04 0x080058096c82c341 0x7407e20ff4031f1d 0x9d01f883fd00c7c7

def z227 : W := mkw 0x419b2d8c536b6b60 0x1066cb6314dadad8 0xfffffd8c7fffffe2 0xffffff631ffffff8

def z228 : W := mkw 0x8e4012500c940098 0x2390049403250026 0xafc002700ffc001d 0xebf0009c03ff0007

def z229 : W := mkw 0x513fc42f72436121 0x144ff10bdc90d848 0x103fe00ff003e000 0x040ff803fc00f800

def z230 : W := mkw 0x3137e025b24bdd04 0x8c4df8096c92f741 0x103fe00ff003fc00 0x040ff803fc00ff00

def z231 : W := mkw 0x3e65e0b5bf9f9f0c 0x8f99782d6fe7e7c3 0xf447e3fff71f1f1d 0xbd11f8fffdc7c7c7

def z232 : W := mkw 0x419b0d0c52436120 0x1066c3431490d848 0xdbbb1d8c7003e000 0xf6eec7631c00f800

def z233 : W := mkw 0x419b0d8853624240 0x1066c36214d89090 0xdbbb1d8c73e00000 0xf6eec7631cf80000

def z234 : W := mkw 0x419b0d8cd3636764 0x1066c36334d8d9d9 0xffbf1f8fffe3ffff 0xffefc7e3fff8ffff

def z235 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0x2444e273871f1f1d 0x0911389ce1c7c7c7

def z236 : W := mkw 0x5ffedf6b60606061 0x17ffb7dad8181818 0xdffffffff8e0e0e2 0xf7fffffffe383838

def z237 : W := mkw 0x619b6dadf36b6f64 0x1866db6b7cdadbd9 0xfbbffd8ffbe3ffe2 0xfeefff63fef8fff8

def z238 : W := mkw 0x011b040c02436120 0x0046c1030090d848 0xfbbb1c0c0be3e3e2 0xfeeec70302f8f8f8

def z239 : W := mkw 0x1ffedf6fe0010505 0x07ffb7dbf8004141 0xfffffffff4031f1d 0xfffffffffd00c7c7

def z240 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0x4b801ff008e003ff 0x52e007fc023800ff

def z241 : W := mkw 0x8000125000040098 0x2000049400010026 0x000002700000001d 0x0000009c00000007

def z242 : W := mkw 0x0240000000900000 0x0090000000240000 0x83c0000003fc0000 0x20f0000000ff0000

def z243 : W := mkw 0x0000200000080800 0x0000080000020200 0x0444e000041c1c00 0x0111380001070700

def z244 : W := mkw 0x8ec05bf12db402d8 0x23b016fc4b6d00b6 0xffc7fffffffc03ff 0xfff1ffffffff00ff

def z245 : W := mkw 0x20012004920b0d04 0x080048012482c341 0x0000000000031c00 0x000000000000c700

def z246 : W := mkw 0x20006031a00c0c0c 0x0800180c68030303 0xd447e3fff41c1c1d 0xb511f8fffd070707

def z247 : W := mkw 0x3fffff6ff20b0d05 0x0fffffdbfc82c341 0xdffffffff0031c00 0xf7fffffffc00c700

def z248 : W := mkw 0x1112c02160000001 0x0444b00858000000 0x0003e00070000000 0x0000f8001c000000

def z249 : W := mkw 0xcec81fdc5db523f8 0x33b207f7176d48fe 0xefc01ffc7ffc03ff 0xfbf007ff1fff00ff

def z250 : W := mkw 0x1d3fb60e8e4bfdb4 0xc74fed83a392ff6d 0x7c3ffe0f8c03ffff 0xdf0fff83e300ffff

def z251 : W := mkw 0xaec13bd49fbf0fdc 0x2bb04ef527efc3f7 0xefc01ff00fff1fff 0xfbf007fc03ffc7ff

def z252 : W := mkw 0x60012094936f6f6c 0x1800482524dbdbdb 0x200000000fffffff 0x0800000003ffffff

def z253 : W := mkw 0x200964bdb30f2f2c 0x0802592f6cc3cbcb 0xfc7fffffff1fffff 0xff1fffffffc7ffff

def z254 : W := mkw 0x0c2c160e0c01b1b0 0x430b058383006c6c 0x78381c0c0803e3e2 0xde0e07030200f8f8

def z255 : W := mkw 0x619369b5f36f4f4c 0x1864da6d7cdbd3d3 0xf7c7e3fff7ff1f1d 0xbdf1f8fffdffc7c7

def z256 : W := mkw 0x3137e0b5b34fdf0c 0x8c4df82d6cd3f7c3 0xf47fe3fff71fff1d 0xbd1ff8fffdc7ffc7

def z257 : W := mkw 0x0008040c80012524 0x0002010320004949 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z258 : W := mkw 0x1fd2db6160000001 0x07f4b6d858000000 0xcfc3fff070000000 0xf3f0fffc1c000000

def z259 : W := mkw 0x20012090130e0a08 0x0800482404c38282 0x00000000031c0000 0x0000000000c70000

def z260 : W := mkw 0x3f77e0b5b30f0f0c 0x0fddf82d6cc3c3c3 0xffffe3fff71f1f1d 0xfffff8fffdc7c7c7

def z261 : W := mkw 0x0113000002424000 0x0044c00000909000 0x8383000003e00000 0x20e0c00000f80000

def z262 : W := mkw 0x619369b1736e4a48 0x1864da6c5cdb9292 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z263 : W := mkw 0x0c2c160a0c00b0b0 0x430b058283002c2c 0x6c381e000c00e3ff 0xdb0e0780030038ff

def z264 : W := mkw 0x0c00120000000000 0x0300048000000000 0x4c001e0000000000 0xd300078000000000

def z265 : W := mkw 0x01132000024a4800 0x0044c80000929200 0xbfffe0000ffffc00 0xeffff80003ffff00

def z266 : W := mkw 0x1ffedfeb61200241 0x07ffb7fad8480090 0xfffffffffbe003e2 0xfffffffffef800f8

def z267 : W := mkw 0x1ff6db6360000001 0x07fdb6d8d8000000 0x87c7e3f3f0000000 0x21f1f8fcfc000000

def z268 : W := mkw 0x0e4000000c900000 0x0390000003240000 0x04400000041c0000 0x0110000001070000

def z269 : W := mkw 0x000000000c00b0b0 0x4000000003002c2c 0x000000000800e0e2 0x0000000002003838

def z270 : W := mkw 0x2c2d76bfbf0fbfbc 0x4b0b5dafefc3efef 0xfc7fffffff1fffff 0xff1fffffffc7ffff

def z271 : W := mkw 0x20016021320a0800 0x080058084c828200 0x0003e00070000000 0x0000f8001c000000

def z272 : W := mkw 0x0001008493030704 0x0000402124c0c1c1 0xf407038ff7031f1d 0xbd01c0e3fdc0c7c7

def z273 : W := mkw 0x419b5fef73636361 0x1066d7fbdcd8d8d8 0xfbbb1ffffbe3e3e2 0xfeeec7fffef8f8f8

def z274 : W := mkw 0x5fffad084efaf860 0x97ffeb4213bebe18 0xbffffc000ffffce2 0xefffff0003ffff38

def z275 : W := mkw 0x0c2412020c009090 0x4309048083002424 0x0000000000000000 0x0000000000000000

def z276 : W := mkw 0x8c0012900db402d8 0x230004a4036d00b6 0x6c001e000ffc03ff 0xdb00078003ff00ff

def z277 : W := mkw 0x0008040800002020 0x0002010200000808 0x08381c000800e0e2 0x420e070002003838

def z278 : W := mkw 0x200160b5330f0b08 0x0800582d4cc3c2c2 0xf043e1fc731f0300 0xbc10f87f1cc7c0c0

def z279 : W := mkw 0x9ff7a9d00ffeda48 0xa7fdea7403ffb692 0xbfffe1f00ffffc00 0xeffff87c03ffff00

def z280 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x28381c000c03ffff 0x4a0e07000300ffff

def z281 : W := mkw 0xc3d309d053f64248 0x30f4c27414fd9092 0x83c301f073fc0000 0x20f0c07c1cff0000

def z282 : W := mkw 0x0008040e80012524 0x40020103a0004949 0x0000000f80000000 0x00000003e0000000

def z283 : W := mkw 0x1fffff6b620a0801 0x07ffffdad8828200 0xfffffffff71f1c00 0xfffffffffdc7c700

def z284 : W := mkw 0x82c01bd001b402d8 0x20b006f4006d00b6 0xc3c01ff003fc03ff 0x30f007fc00ff00ff

def z285 : W := mkw 0x1e64924200000001 0x0799249080000000 0x0000000000000000 0x0000000000000000

def z286 : W := mkw 0x9fd2dbf16db402d9 0x27f4b6fc5b6d00b6 0xefc3fff07ffc03ff 0xfbf0fffc1fff00ff

def z287 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0x8bc01df00bfc00e2 0x62f0077c02ff0038

def z288 : W := mkw 0xaeed7fffbfbfbffc 0x6bbb5fffefefefff 0xffffffffffffffff 0xffffffffffffffff

def z289 : W := mkw 0x1ffedf6b6c00b0b1 0x47ffb7dadb002c2c 0xdffffffff800e0e2 0xf7fffffffe003838

def z290 : W := mkw 0x1f77b2028edadc94 0xc7ddec80a3b6b725 0xbfffe2038ffffc1d 0xeffff880e3ffff07

def z291 : W := mkw 0x53d3a98053fa4a40 0x94f4ea6014fe9290 0x83c3e18073fc0000 0x20f0f8601cff0000

def z292 : W := mkw 0x0c2412000c009090 0x0309048003002424 0x7c3c1e000c03ffff 0xdf0f07800300ffff

def z293 : W := mkw 0x419b2d8c5ffbfb60 0x9066cb6317fefed8 0xfbbb1d8c7fffffe2 0xfeeec7631ffffff8

def z294 : W := mkw 0x0c08160e8c0125b4 0x43020583a300496d 0x6c001e0f8c0003ff 0xdb000783e30000ff

def z295 : W := mkw 0x80881fde812527fc 0x602207f7a04949ff 0x40001fff800003ff 0x100007ffe00000ff

def z296 : W := mkw 0x41bf0d8ed363f764 0x506fc363b4d8fdd9 0xfbbf1d8ffbe3ffe2 0xfeefc763fef8fff8

def z297 : W := mkw 0x3ffedffff105070d 0x0fffb7fffc4141c3 0xdffffffff000031d 0xf7fffffffc0000c7

def z298 : W := mkw 0x0080496160000001 0x0020125858000000 0x000001f070000000 0x0000007c1c000000

def z299 : W := mkw 0x0000000000000000 0x0000000000000000 0x9447e00000000000 0xa511f80000000000

def z300 : W := mkw 0x200976bfb30f2fbc 0x48025dafecc3cbef 0xf447fffff71f1fff 0xbd11fffffdc7c7ff

def z301 : W := mkw 0x2c247233ac0c9c9c 0x4b091c8ceb032727 0x0444e273841c1c1d 0x0111389ce1070707

def z302 : W := mkw 0x419a0d8c51616360 0x10668363145858d8 0x4bb81d8c78e0e3e2 0x52ee07631e3838f8

def z303 : W := mkw 0x4dbf1f8e53636360 0x136fc7e394d8d8d8 0xffbf1f8ffbe3e3e2 0xffefc7e3fef8f8f8

def z304 : W := mkw 0x411b040c52436120 0x1046c1031490d848 0x783b1c0c7803e3e2 0xde0ec7031e00f8f8

def z305 : W := mkw 0x80801bd0012402d8 0x202006f4004900b6 0xe4401ff0071c03ff 0xb91007fc01c700ff

def z306 : W := mkw 0x002c040a00000000 0x000b010280000000 0x103c000f80000000 0x040f0003e0000000

def z307 : W := mkw 0x0000402120000000 0x0000100848000000 0x1007e00ff0000000 0x0401f803fc000000

def z308 : W := mkw 0x019a4d2960000000 0x0066934a58000000 0xdffffffff0000000 0xf7fffffffc000000

def z309 : W := mkw 0x1024a00000089800 0x8409280000022600 0x0004e00000001c00 0x0001380000000700

def z310 : W := mkw 0x20016025b20b0d04 0x080058096c82c341 0xd447e3fff0031c00 0xb511f8fffc00c700

def z311 : W := mkw 0x1353a00002da4800 0x84d4e80000b69200 0xbbfbe0000bffe000 0xeefef80002fff800

def z312 : W := mkw 0xaec05bf5bdb507dc 0x2bb016fd6f6d41f7 0xefc01ffffffc03ff 0xfbf007ffffff00ff

def z313 : W := mkw 0x411b048c53636360 0x1046c12314d8d8d8 0x303b000c7be3e3e2 0x0c0ec0031ef8f8f8

def z314 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x44041e0f84001fff 0x11010783e10007ff

def z315 : W := mkw 0x2c2d369e9f0fbfbc 0x4b0b4da7a7c3efef 0x7c3c1e0f8f1fffff 0xdf0f0783e3c7ffff

def z316 : W := mkw 0xcfd31bd05ff642d8 0x33f4c6f417fd90b6 0xefc31ff07ffc03ff 0xfbf0c7fc1fff00ff

def z317 : W := mkw 0x0c2c160a0c000090 0x030b058283000024 0x7c3c1e0f8c0003ff 0xdf0f0783e30000ff

def z318 : W := mkw 0x4dbe1f0ecc61f5f4 0x536f87c3b3187d7d 0x7fbc1e0f8ce3ffff 0xdfef0783e338ffff

def z319 : W := mkw 0x000040b121040208 0x0000102c48410082 0xf447e3fff71c031d 0xbd11f8fffdc700c7

def z320 : W := mkw 0x0000000080000404 0x0000000020000101 0x0404020384001c1d 0x01010080e1000707

def z321 : W := mkw 0x9ff69bd00df4d2d8 0xa7fda6f4037d34b6 0xeff81ff00ffce3ff 0xfbfe07fc03ff38ff

def z322 : W := mkw 0x0000009001040208 0x0000002400410082 0x400003f00000031d 0x100000fc000000c7

def z323 : W := mkw 0x4cac1f8edd21b7f4 0x532b07e3b7486dfd 0x7c3c1f8ffc03ffff 0xdf0f07e3ff00ffff

def z324 : W := mkw 0x1fffdfef73030301 0x07fff7fbdcc0c0c0 0xfffffffff3030300 0xfffffffffcc0c0c0

def z325 : W := mkw 0x0c0012048c010594 0x0300048123004165 0x7c041e0f8c031fff 0xdf010783e300c7ff

def z326 : W := mkw 0x1ee4db6320000001 0x07b936d8c8000000 0xcfc4fff380000000 0xf3f13ffce0000000

def z327 : W := mkw 0x4000008411212360 0x10000021044848d8 0x00000000000003e2 0x00000000000000f8

def z328 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0x1bbfe00008e3fc00 0x46eff8000238ff00

def z329 : W := mkw 0x11becd2b60000001 0x046fb34ad8000000 0xdbbffd8ff0000000 0xf6efff63fc000000

def z330 : W := mkw 0x1fffff6feedbfdb5 0xc7ffffdbfbb6ff6d 0xffffffffffffffff 0xffffffffffffffff

def z331 : W := mkw 0x200160b1330e0a08 0x0800582c4cc38282 0xd447e3fff31c0000 0xb511f8fffcc70000

def z332 : W := mkw 0x9f77b2500eded898 0xa7ddec9403b7b626 0xbfffe2700ffffc1d 0xeffff89c03ffff07

def z333 : W := mkw 0x1ffe8d0840000000 0x07ffa34210000000 0xdffffd8c70000000 0xf7ffff631c000000

def z334 : W := mkw 0x60896dbdf32f2f6c 0x18225b6f7ccbcbdb 0xf447fffff71f1fff 0xbd11fffffdc7c7ff

def z335 : W := mkw 0x0000402120000000 0x0000100848000000 0x0444e27380000000 0x0111389ce0000000

def z336 : W := mkw 0x9ffedf6b6cb000d1 0x27ffb7dadb2c0034 0xdffffffff8e000e2 0xf7fffffffe380038

def z337 : W := mkw 0x019a0d0c40012120 0x0066834310004848 0xfbbb1d8c7803e3e2 0xfeeec7631e00f8f8

def z338 : W := mkw 0x1f77b2000edad890 0x87ddec8003b6b624 0xfffffe000fffffff 0xffffff8003ffffff

def z339 : W := mkw 0x00012000020a0800 0x0000480000828200 0x8043e000031c0000 0x2010f80000c70000

def z340 : W := mkw 0x8e6412528c94949c 0x63990494a3252527 0x04440273841c1c1d 0x0111009ce1070707

def z341 : W := mkw 0x0008160e800125b4 0x40020583a000496d 0x74041e0f84031fff 0x9d010783e100c7ff

def z342 : W := mkw 0x0000000000000000 0x0000000000000000 0x5404020f80000000 0x95010083e0000000

def z343 : W := mkw 0x8ec01b500c940098 0x23b006d403250026 0xcfc01ff0041c001d 0xf3f007fc01070007

def z344 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z345 : W := mkw 0x8c2c169e8db5b7fc 0x630b05a7a36d6dff 0x7c3c1e0f8fffffff 0xdf0f0783e3ffffff

def z346 : W := mkw 0x019a0d0840000000 0x0066834210000000 0x0bb81c0000000000 0x42ee070000000000

def z347 : W := mkw 0x1f77f2632edad801 0x87ddfc98cbb6b600 0xbfffe2738ffffc00 0xeffff89ce3ffff00

def z348 : W := mkw 0x1ffe9f4a40000001 0x07ffa7d290000000 0x9ffffc0000000000 0xe7ffff0000000000

def z349 : W := mkw 0x0cac1f8e8d21b7f4 0x432b07e3a3486dfd 0xffbc1f8f8fe3ffff 0xffef07e3e3f8ffff

def z350 : W := mkw 0x00004025a0010504 0x0000100968004141 0xf447e3fff4031f1d 0xbd11f8fffd00c7c7

def z351 : W := mkw 0x20016035b20f0d0c 0x0800580d6c83c343 0x1447e27ff41f1c1d 0x0511f89ffd07c707

def z352 : W := mkw 0x13fecd6b60000001 0x04ffb35ad8000000 0x93ffe1fff0000000 0x24fff87ffc000000

def z353 : W := mkw 0x9ee4bbd00dbc9ad8 0xa7b92ef4036f26b6 0xefc4fff00ffc1fff 0xfbf13ffc03ff07ff

def z354 : W := mkw 0x800120900ffedad8 0xa000482403ffb6b6 0x200000000fffffff 0x0800000003ffffff

def z355 : W := mkw 0x1f77a0841fdbdb00 0x87dde82107f6f6c0 0xffffe18c7fffff00 0xfffff8631fffffc0

def z356 : W := mkw 0x0000000400010100 0x0000000100004040 0x7000000c00030300 0x9c0000030000c0c0

def z357 : W := mkw 0x1e64f2632c989801 0x87993c98cb262600 0x0444e273841c1c00 0x0111389ce1070700

def z358 : W := mkw 0x0dbe1f0ecc01b5b4 0x436f87c3b3006d6d 0xffbf1f8ffc03ffff 0xffefc7e3ff00ffff

def z359 : W := mkw 0x1f76a0000c989800 0x87dda80003262600 0x9fffe000041c1c00 0xe7fff80001070700

def z360 : W := mkw 0x0000008001000200 0x0000002000400080 0xe000018003000300 0xb800006000c000c0

def z361 : W := mkw 0x0c2412028c009494 0x43090480a3002525 0x3c3c02038c03fc1d 0xcf0f0080e300ff07

def z362 : W := mkw 0x0000009001040208 0x0000002400410082 0x20000000071c031d 0x0800000001c700c7

def z363 : W := mkw 0x411b048c53436320 0x1046c12314d0d8c8 0xf03b018c7303e300 0xbc0ec0631cc0f8c0

def z364 : W := mkw 0x0192090040000000 0x0064824010000000 0x8383018070000000 0x20e0c0601c000000

def z365 : W := mkw 0xc00100941ff763f8 0x3000402507fdd8fe 0x200000000fffe3ff 0x0800000003fff8ff

def z366 : W := mkw 0x00880d0840000000 0x0022034210000000 0x40001d8c70000000 0x100007631c000000

def z367 : W := mkw 0x8ec11bd41fb703d8 0x23b046f507edc0f6 0xffc31ffc7fff03ff 0xfff0c7ff1fffc0ff

def z368 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x183c1c0f8803fce2 0x460f0703e200ff38

def z369 : W := mkw 0x1f7e960a0cd0f0b0 0xc7dfa58283343c2c 0x0bb81c0008e0e0e2 0x42ee070002383838

def z370 : W := mkw 0x113ec42fe001b525 0x444fb10bf8006d49 0x103fe00ff003fc00 0x040ff803fc00ff00

def z371 : W := mkw 0x0000000000000000 0x0000000000000000 0x640002000400031d 0x99000080010000c7

def z372 : W := mkw 0x113680000040d000 0x844da00000103400 0x003800000000e000 0x000e000000003800

def z373 : W := mkw 0x200120949fdfdf0c 0x8800482527f7f7c3 0x200000000fffff1d 0x0800000003ffffc7

def z374 : W := mkw 0x1e6cb60e8c99bdb4 0xc79b2d83a3266f6d 0x7c7cfe0f8c1fffff 0xdf1f3f83e307ffff

def z375 : W := mkw 0x0000008411010300 0x00000021044040c0 0x4000018c70000300 0x100000631c0000c0

def z376 : W := mkw 0x513fa40c524bf920 0x944fe9031492fe48 0x103fe00c7003fc00 0x040ff8031c00ff00

def z377 : W := mkw 0xbfffffffffbf0fdd 0x2fffffffffefc3f7 0xffffffffffff1fff 0xffffffffffffc7ff

def z378 : W := mkw 0x6dbf7fbfff6ffffc 0x5b6fdfefffdbffff 0xffffffffffffffff 0xffffffffffffffff

def z379 : W := mkw 0x1ffedf6fe001b525 0x47ffb7dbf8006d49 0xdffffffff003fc00 0xf7fffffffc00ff00

def z380 : W := mkw 0x4113008413636360 0x1044c02104d8d8d8 0xbbbb00000be3e3e2 0xeeeec00002f8f8f8

def z381 : W := mkw 0x1f77a0048edbfdb4 0xc7dde80123b6ff6d 0xbfffe0000fffffff 0xeffff80003ffffff

def z382 : W := mkw 0x8ec01bd001b40248 0x23b006f4006d0092 0xcfc01ff003fc0000 0xf3f007fc00ff0000

def z383 : W := mkw 0x0000000000000000 0x0000000000000000 0xc44003f000000000 0xb11000fc00000000

def z384 : W := mkw 0x011a040840000000 0x0046810210000000 0x103b000c70000000 0x040ec0031c000000

def z385 : W := mkw 0x0c2c160a8c00b4b4 0x430b0582a3002d2d 0x0c3c1e038c00fcff 0x430f0780e3003f3f

def z386 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0xc043e3fff31c031d 0x3010f8fffcc700c7

def z387 : W := mkw 0x13d3e96162da4801 0x84f4fa5858b69200 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z388 : W := mkw 0x4192090040604040 0x1064824010181010 0x0380000000e00000 0x00e0000000380000

def z389 : W := mkw 0x4008040c50012120 0x1002010314004848 0x0000000c70000000 0x000000031c000000

def z390 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0xe44003f0071f1f1d 0xb91000fc01c7c7c7

def z391 : W := mkw 0x0c801b800d2002d0 0x032006e0034800b4 0xef801f800fe003ff 0xfbe007e003f800ff

def z392 : W := mkw 0x0000402120000000 0x0000100848000000 0x400003fff0000000 0x100000fffc000000

def z393 : W := mkw 0x019b0d0842424000 0x0066c34210909000 0xfbbb1d8c7be3e000 0xfeeec7631ef8f800

def z394 : W := mkw 0x53d3c9e173624241 0x14f4f2785cd89090 0x83c3e1f073e00000 0x20f0f87c1cf80000

def z395 : W := mkw 0x8ec01b400cb000d0 0x23b006d0032c0034 0x6f801e000ce003ff 0xdbe00780033800ff

def z396 : W := mkw 0x8ec01bd0012402d8 0x23b006f4004900b6 0xcfc01ff0000003ff 0xf3f007fc000000ff

def z397 : W := mkw 0x20016025b20b0d04 0x080058096c82c341 0xb447e00ff71f1c00 0xad11f803fdc7c700

def z398 : W := mkw 0x0ec01bd001040208 0x03b006f400410082 0xefc01ff0071c031d 0xfbf007fc01c700c7

def z399 : W := mkw 0x113e840a40000001 0x044fa10290000000 0x0038000000000000 0x000e000000000000

def z400 : W := mkw 0x200000949105070c 0x08000025244141c3 0x000000000000031d 0x00000000000000c7

def z401 : W := mkw 0x000140a533030300 0x000050294cc0c0c0 0xf447e3fff3030300 0xbd11f8fffcc0c0c0

def z402 : W := mkw 0x0c2400000c009000 0x0309000003002400 0x083800000800e000 0x420e000002003800

def z403 : W := mkw 0xa2c169f5b3bf0f4c 0x28b05a7d6cefc3d3 0xf7c7e3fff7ff1f1d 0xbdf1f8fffdffc7c7

def z404 : W := mkw 0x1f76a0000cd8d800 0x87dda80003363600 0x0ffce0000cfcfc00 0x43ff3800033f3f00

def z405 : W := mkw 0x0113008413434300 0x0044c02104d0d0c0 0xfbbb018c7be3e300 0xfeeec0631ef8f8c0

def z406 : W := mkw 0x0e4120000e9a0800 0x0390480003a68200 0xbfc7e0000fff1c00 0xeff1f80003ffc700

def z407 : W := mkw 0x00012000020a0800 0x0000480000828200 0x1007e00000031c00 0x0401f8000000c700

def z408 : W := mkw 0xc3db0ddc53f76368 0x30f6c37714fdd8da 0xfbfb1dfc7bffe3e2 0xfefec77f1efff8f8

def z409 : W := mkw 0x4d3f160ede43f5b4 0x534fc583b790fd6d 0x7c3f1e0ffc03ffff 0xdf0fc783ff00ffff

def z410 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0x147fe000041ffc00 0x051ff8000107ff00

def z411 : W := mkw 0x13dadf6b60000001 0x04f6b7dad8000000 0xc3c3fffff0000000 0x30f0fffffc000000

def z412 : W := mkw 0x20006031200c0808 0x0800180c48030202 0x0040e070001c0000 0x0010381c00070000

def z413 : W := mkw 0x8ec81fdc0db523f8 0x23b207f7036d48fe 0xfff81ffc0fffe3ff 0xfffe07ff03fff8ff

def z414 : W := mkw 0x0e40124000000000 0x0390049000000000 0x0440027000000000 0x0110009c00000000

def z415 : W := mkw 0x002c040a0000b020 0x400b010280002c08 0x003800000000e000 0x000e000000003800

def z416 : W := mkw 0x0000008001200240 0x0000002000480090 0x200000000be003e2 0x0800000002f800f8

def z417 : W := mkw 0x51bfcdaf73636361 0x146ff36bdcd8d8d8 0xfbbffd8ffbe3e3e2 0xfeefff63fef8f8f8

def z418 : W := mkw 0xc0881fdc512523f8 0x302207f7144948fe 0x40001ffc700003ff 0x100007ff1c0000ff

def z419 : W := mkw 0x200160b1330e0a08 0x0800582c4cc38282 0xe443e3f0771c031d 0xb910f8fc1dc700c7

def z420 : W := mkw 0x8e4012400c900090 0x2390049003240024 0x0000000000000000 0x0000000000000000

def z421 : W := mkw 0x9fffbfde8ffffffc 0xe7ffeff7a3ffffff 0xffffffff8fffffff 0xffffffffe3ffffff

def z422 : W := mkw 0x000000048001b524 0x4000000120006d49 0x000000000003fc00 0x000000000000ff00

def z423 : W := mkw 0x0000000000000000 0x0000000000000000 0x383800000803e000 0xce0e00000200f800

def z424 : W := mkw 0x1377a00002dad800 0x84dde80000b6b600 0x93ffe00003fffc00 0x24fff80000ffff00

def z425 : W := mkw 0x80801bd0012402d8 0x202006f4004900b6 0xeb801ff00be003ff 0xfae007fc02f800ff

def z426 : W := mkw 0x8e4012d00d940298 0x239004b4036500a6 0xe44003f0071c031d 0xb91000fc01c700c7

def z427 : W := mkw 0x4dbf0d8c5f63f360 0x136fc36317d8fcd8 0xffbf1d8c7fe3ffe2 0xffefc7631ff8fff8

def z428 : W := mkw 0x1fffff6b62da4801 0x87ffffdad8b69200 0xdffffffff3fc0000 0xf7fffffffcff0000

def z429 : W := mkw 0x1ffedf6f60012121 0x07ffb7dbd8004848 0xfffffffff803e3e2 0xfffffffffe00f8f8

def z430 : W := mkw 0x0c0012048c01b5b4 0x4300048123006d6d 0x6c001e000c03ffff 0xdb0007800300ffff

def z431 : W := mkw 0x413f040ed243f524 0x504fc103b490fd49 0x103f000ff003fc00 0x040fc003fc00ff00

def z432 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0x5007e3fff0031f1d 0x1401f8fffc00c7c7

def z433 : W := mkw 0x411b040c52436120 0x1046c1031490d848 0xbbbb000c7be3e000 0xeeeec0031ef8f800

def z434 : W := mkw 0x000000000c009000 0x0000000003002400 0x200000000c03fc00 0x080000000300ff00

def z435 : W := mkw 0x1353a0000edad800 0x84d4e80003b6b600 0xa3c3e0000ffffc00 0x28f0f80003ffff00

def z436 : W := mkw 0x200856bfb10527bc 0x480215afec4149ef 0x40001ffff00003ff 0x100007fffc0000ff

def z437 : W := mkw 0x200060b5b10d0f0c 0x0800182d6c4343c3 0x4444e3fff41c1f1d 0x111138fffd0707c7

def z438 : W := mkw 0x219b6dbdf30f0f0c 0x0866db6f7cc3c3c3 0xfffffffff71f1f1d 0xfffffffffdc7c7c7

def z439 : W := mkw 0x9ee4dbf32db402d9 0x27b936fccb6d00b6 0xefc4fff38ffc03ff 0xfbf13ffce3ff00ff

def z440 : W := mkw 0x1ffeff6b6c989801 0x87ffbfdadb262600 0xdffffffff41c1c00 0xf7fffffffd070700

def z441 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0x2bb81c000be3e3e2 0x4aee070002f8f8f8

def z442 : W := mkw 0x9f77a0900ffedad8 0xa7dde82403ffb6b6 0xbfffe0000fffffff 0xeffff80003ffffff

def z443 : W := mkw 0x0001009413070308 0x0000402504c1c0c2 0xf44303fc771f031d 0xbd10c0ff1dc7c0c7

def z444 : W := mkw 0x0024000000009000 0x0009000000002400 0x103c00000003fc00 0x040f00000000ff00

def z445 : W := mkw 0x0080098001200240 0x0020026000480090 0x8380018003e00000 0x20e0006000f80000

def z446 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0x2b801c000ffc03ff 0x4ae0070003ff00ff

def z447 : W := mkw 0x1137a0000edad800 0x844de80003b6b600 0x303fe0000ffffc00 0x0c0ff80003ffff00

def z448 : W := mkw 0x9ffe9f4a4cb000d1 0x27ffa7d2932c0034 0x0bb81c0008e000e2 0x42ee070002380038

def z449 : W := mkw 0x1ffe9f4a4c00b0b1 0x47ffa7d293002c2c 0x0bb81c000800e0e2 0x42ee070002003838

def z450 : W := mkw 0x1f77a00002da4800 0x87dde80000b69200 0x9fffe00003fc0000 0xe7fff80000ff0000

def z451 : W := mkw 0x8ec01b400cb000d0 0x23b006d0032c0034 0xafc01c000ffc00e2 0xebf0070003ff0038

def z452 : W := mkw 0x019a5f6b60000001 0x006697dad8000000 0xdbbb1ffff0000000 0xf6eec7fffc000000

def z453 : W := mkw 0xa0817bf5b32f0fdc 0x28205efd6ccbc3f7 0xf447fffff71f1fff 0xbd11fffffdc7c7ff

def z454 : W := mkw 0x00881f4a40000001 0x002207d290000000 0x00001c0000000000 0x0000070000000000

def z455 : W := mkw 0x0112000000404000 0x0044800000101000 0x0bb8000008e0e000 0x42ee000002383800

def z456 : W := mkw 0x80885ffb612402d9 0x202217fed84900b6 0x40001ffff00003ff 0x100007fffc0000ff

def z457 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0x1bbffc0ff0000000 0x46efff03fc000000

def z458 : W := mkw 0x3f77e025bedbdd04 0x8fddf8096fb6f741 0xbfffe00ffffffc00 0xeffff803ffffff00

def z459 : W := mkw 0x3f77e0b13fdeda08 0x8fddf82c4ff7b682 0xbfffe1f07ffffc00 0xeffff87c1fffff00

def z460 : W := mkw 0x1f53a0000eda4800 0x87d4e80003b69200 0xafc3e0000ffc0000 0xebf0f80003ff0000

def z461 : W := mkw 0x9ffedffb61b40249 0x27ffb7fed86d0092 0xdffffffff3fc0000 0xf7fffffffcff0000

def z462 : W := mkw 0x80801b40002000d0 0x202006d000080034 0x00001c00000000e2 0x0000070000000038

def z463 : W := mkw 0x0c2412068c019594 0x43090481a3006565 0x7404020f84031f1d 0x9d010083e100c7c7

def z464 : W := mkw 0x1f7ed66b60000001 0x07dfb59ad8000000 0x147fe27ff0000000 0x051ff89ffc000000

def z465 : W := mkw 0x808009d001240248 0x2020027400490092 0x000001f000000000 0x0000007c00000000

def z466 : W := mkw 0x2c2d76bfb30f0f0c 0x0b0b5dafecc3c3c3 0xfc7ffffff71f1f1d 0xff1ffffffdc7c7c7

def z467 : W := mkw 0x13d2c96160000001 0x04f4b25858000000 0xd7c7e3fff0000000 0xb5f1f8fffc000000

def z468 : W := mkw 0xaec07bf1adbc0edc 0x2bb01efc6b6f03b7 0xefc4fff38ffc1fff 0xfbf13ffce3ff07ff

def z469 : W := mkw 0x0c2c160e80010504 0x030b0583a0004141 0x7c3c1e0f84031f1d 0xdf0f0783e100c7c7

def z470 : W := mkw 0x1fffbf4a4edad801 0x87ffefd293b6b600 0xbffffc000ffffc00 0xefffff0003ffff00

def z471 : W := mkw 0xa00160b5bfbf0fdc 0x2800582d6fefc3f7 0xf447e3ffffff1fff 0xbd11f8ffffffc7ff

def z472 : W := mkw 0x411a040840406020 0x1046810210101808 0x003800000000e000 0x000e000000003800

def z473 : W := mkw 0x200160b5bfdfdf0c 0x8800582d6ff7f7c3 0xf447e3ffffffff1d 0xbd11f8ffffffffc7

def z474 : W := mkw 0x200160a5b30b0f04 0x080058296cc2c3c1 0xf007e18ff3031f00 0xbc01f863fcc0c7c0

def z475 : W := mkw 0x00016021220a0800 0x0000580848828200 0xf447e3fff71f1c00 0xbd11f8fffdc7c700

def z476 : W := mkw 0x0eec1f4e8c01b5b4 0x43bb07d3a3006d6d 0xfffc1fff8c03ffff 0xffff07ffe300ffff

def z477 : W := mkw 0x002c040e8c01b5b4 0x400b0103a3006d6d 0x303c000f8c03ffff 0x0c0f0003e300ffff

def z478 : W := mkw 0xc19b0d9c5ff763f8 0x3066c36717fdd8fe 0xfbbb1d8c7fffe3ff 0xfeeec7631ffff8ff

def z479 : W := mkw 0x33d3e9f5f30f0f0d 0x0cf4fa7d7cc3c3c3 0xf7c7e3fff71f1f1d 0xbdf1f8fffdc7c7c7

def z480 : W := mkw 0x0000000480010504 0x0000000120004141 0x1004000f80031c00 0x04010003e000c700

def z481 : W := mkw 0x0c2c160a0c00b0b0 0x430b058283002c2c 0x3c3c1c000c03fce2 0xcf0f07000300ff38

def z482 : W := mkw 0x1d37a0000e4ad800 0x874de8000392b600 0x3c3fe0000c03fc00 0xcf0ff8000300ff00

def z483 : W := mkw 0x000000008c009494 0x4000000023002525 0x0000000004001c1d 0x0000000001000707

def z484 : W := mkw 0x0c2d360e8edbfdb4 0xc30b4d83a3b6ff6d 0x7c3c1e0f8fffffff 0xdf0f0783e3ffffff

def z485 : W := mkw 0x1f7680000cd0d000 0x87dda00003343400 0x3fbc00000ce3fc00 0xcfef00000338ff00

def z486 : W := mkw 0x0e40000000000000 0x0390000000000000 0x8fc0000000000000 0xe3f0000000000000

def z487 : W := mkw 0x40890d8c53232360 0x1022436314c8c8d8 0xf0031d8c730303e2 0xbc00c7631cc0c0f8

def z488 : W := mkw 0x0080099001240248 0x0020026400490092 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z489 : W := mkw 0xa0805bf5b12507dc 0x282016fd6c4941f7 0x40001ffff00003ff 0x100007fffc0000ff

def z490 : W := mkw 0x82c009d00db402d8 0x20b00274036d00b6 0xa3c001f00ffc03ff 0x28f0007c03ff00ff

def z491 : W := mkw 0x8fd31bd00ff642d8 0x23f4c6f403fd90b6 0xfffb1ff00fffe3ff 0xfffec7fc03fff8ff

def z492 : W := mkw 0x40880d8c51212360 0x10220363144848d8 0x78381d8c7803e3e2 0xde0e07631e00f8f8

def z493 : W := mkw 0x8240005000940008 0x2090001400250002 0x00400070001c0000 0x0010001c00070000

def z494 : W := mkw 0x0000000000000000 0x0000000000000000 0xab8000000be00000 0xeae0000002f80000

def z495 : W := mkw 0xa2c169f133be0a48 0x28b05a7c4cef8292 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z496 : W := mkw 0x0eec1f4a00000000 0x03bb07d280000000 0xdffc1fff80000000 0xf7ff07ffe0000000

def z497 : W := mkw 0x0c0012900d040298 0x030004a4034100a6 0xec401ff00f1c03ff 0xfb1007fc03c700ff

def z498 : W := mkw 0x200140b5b307070c 0x0800502d6cc1c1c3 0xf00303fff303031d 0xbc00c0fffcc0c0c7

def z499 : W := mkw 0x3e64e031ac9c9c0c 0x8f99380c6b272703 0x0444e273841c1c1d 0x0111389ce1070707

def z500 : W := mkw 0x211360b5b34f4f0c 0x0844d82d6cd3d3c3 0xffffe3ffffffff1d 0xfffff8ffffffffc7

def z501 : W := mkw 0x20016031a20e0c0c 0x0800580c68838303 0xb447e273871f1c1d 0xad11f89ce1c7c707

def z502 : W := mkw 0x200040b5b105070c 0x0800102d6c4141c3 0xe44003fff71c031d 0xb91000fffdc700c7

def z503 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0xf003018c771f1f1d 0xbc00c0631dc7c7c7

def z504 : W := mkw 0x9ff7bb400efad8d0 0xa7fdeed003beb634 0xbffffc000ffffce2 0xefffff0003ffff38

def z505 : W := mkw 0x1137a000024ad800 0x844de8000092b600 0xbbbfe0000be3fc00 0xeeeff80002f8ff00

def z506 : W := mkw 0x0ec01b400c900000 0x03b006d003240000 0xefc01ff00ffc0000 0xfbf007fc03ff0000

def z507 : W := mkw 0xefdb7ffdffff6ffc 0x3bf6dfff7fffdbff 0xffffffffffffffff 0xffffffffffffffff

def z508 : W := mkw 0x8ee41bd28db496dc 0x63b906f4a36d25b7 0xefc41ff38ffc1fff 0xfbf107fce3ff07ff

def z509 : W := mkw 0x1d3ed62b60000001 0x074fb58ad8000000 0x5c3ffe0ff0000000 0xd70fff83fc000000

def z510 : W := mkw 0x419a0d8c51212360 0x10668363144848d8 0xdbbb1d8c700003e2 0xf6eec7631c0000f8

def z511 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0x4bb81ffff0000000 0x52ee07fffc000000

def z512 : W := mkw 0x4fdb0d8c5ff36360 0x13f6c36317fcd8d8 0xfffb1d8c7fffe3e2 0xfffec7631ffff8f8

def z513 : W := mkw 0x3e65f2f7b30f0f0d 0x0f997cbdecc3c3c3 0xf447e3fff71f1f1d 0xbd11f8fffdc7c7c7

def z514 : W := mkw 0x5f77a0841ffbfb60 0x97dde82107fefed8 0xbfffe0000fffffe2 0xeffff80003fffff8

def z515 : W := mkw 0x1fffdf6b62424001 0x07fff7dad8909000 0xfffffffffbe3e000 0xfffffffffef8f800

def z516 : W := mkw 0x0000402120000000 0x0000100848000000 0x8043e1f070000000 0x2010f87c1c000000

def z517 : W := mkw 0x611b642df24b6d24 0x1846d90b7c92db49 0x103fe00ff003fc00 0x040ff803fc00ff00

def z518 : W := mkw 0x0ec01b400c000090 0x03b006d003000024 0xefc01ff00c0003ff 0xfbf007fc030000ff

def z519 : W := mkw 0x9ffedfffedb5b7fd 0x67ffb7fffb6d6dff 0xffffffffffffffff 0xffffffffffffffff

def z520 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0x3007e00ff71f1f1d 0x0c01f803fdc7c7c7

def z521 : W := mkw 0xae407271ac9c0c9c 0x2b901c9c6b270327 0x0444e273841c1c1d 0x0111389ce1070707

def z522 : W := mkw 0x4001000412436120 0x100040010490d848 0x000000000003e000 0x000000000000f800

def z523 : W := mkw 0x4dbf1f8e5f63f3f0 0x536fc7e397d8fcfc 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z524 : W := mkw 0x2c0172b5bf0f0f9c 0x0b005cad6fc3c3e7 0xfc47ffffff1f1fff 0xff11ffffffc7c7ff

def z525 : W := mkw 0x00801b4000000000 0x002006d000000000 0x40001ff000000000 0x100007fc00000000

def z526 : W := mkw 0x8ec13bd00fbe0ad8 0x23b04ef403ef82b6 0xffc7fff00fff1fff 0xfff1fffc03ffc7ff

def z527 : W := mkw 0x1f7680000c900000 0x07dda00003240000 0xbfffe0000ffc0000 0xeffff80003ff0000

def z528 : W := mkw 0x20004025b0010504 0x080010096c004141 0x0000000ff0000000 0x00000003fc000000

def z529 : W := mkw 0x0000000000000000 0x0000000000000000 0xd003018c70000000 0xb400c0631c000000

def z530 : W := mkw 0x611b64bdf34f6f2c 0x1846d92f7cd3dbcb 0xf47fe3fff71fff1d 0xbd1ff8fffdc7ffc7

def z531 : W := mkw 0x1240c06120000001 0x0490301848000000 0x0040e07000000000 0x0010381c00000000

def z532 : W := mkw 0x0080098001200240 0x0020026000480090 0x40001d80000003e2 0x10000760000000f8

def z533 : W := mkw 0x619b6dbd736f6b68 0x1866db6f5cdbdada 0xfbfbfdfc7bffe3e2 0xfefeff7f1efff8f8

def z534 : W := mkw 0x5f7fa40c5edbf920 0x97dfe90317b6fe48 0xbfffe00c7ffffc00 0xeffff8031fffff00

def z535 : W := mkw 0x1e64d263ac009495 0x47993498eb002525 0x0444e27384001c1d 0x0111389ce1000707

def z536 : W := mkw 0x202d642fb20bbd24 0x480b590bec82ef49 0x103fe00ff003fc00 0x040ff803fc00ff00

def z537 : W := mkw 0x0000000000000000 0x0000000000000000 0xa4400000071c0000 0xa910000001c70000

def z538 : W := mkw 0x00012004820b0d04 0x000048012082c341 0xf447e20f871f1f1d 0xbd11f883e1c7c7c7

def z539 : W := mkw 0x0c2c169e8d05b7bc 0x430b05a7a3416def 0xfc7c1fff8f1fffff 0xff1f07ffe3c7ffff

def z540 : W := mkw 0x9ff69b400cf0d0d0 0xa7fda6d0033c3434 0x0bb81c0008e0e0e2 0x42ee070002383838

def z541 : W := mkw 0x0c0000000c000000 0x0300000003000000 0x2c0000000c000000 0xcb00000003000000

def z542 : W := mkw 0x0c08160c0c0121b0 0x030205830300486c 0x7c381e0c0c03e3ff 0xdf0e07830300f8ff

def z543 : W := mkw 0x0001008013020200 0x0000402004c08080 0x8003018073000000 0x2000c0601cc00000

def z544 : W := mkw 0xcfff1fdedff7f7fc 0x73ffc7f7b7fdfdff 0xffff1fffffffffff 0xffffc7ffffffffff

def z545 : W := mkw 0x40880d8c51212360 0x10220363144848d8 0xeb801d8c7be003e2 0xfae007631ef800f8

def z546 : W := mkw 0x0c24000000000000 0x0309000000000000 0x1c3c000000000000 0xc70f000000000000

def z547 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0xb447e000071f1f1d 0xad11f80001c7c7c7

def z548 : W := mkw 0x0193098003624240 0x0064c26000d89090 0xfbbb1d800be3e3e2 0xfeeec76002f8f8f8

def z549 : W := mkw 0x4001008413636360 0x1000402104d8d8d8 0xf003018c7be3e3e2 0xbc00c0631ef8f8f8

def z550 : W := mkw 0x8ec01b500cb400d8 0x23b006d4032d0036 0x0fc01e700cfc00ff 0x43f0079c033f003f

def z551 : W := mkw 0x419a0d0c40616160 0x1066834310185858 0x7bb81c0c08e3e3e2 0xdeee07030238f8f8

def z552 : W := mkw 0x1f76800000000000 0x07dda00000000000 0x0bb8000000000000 0x42ee000000000000

def z553 : W := mkw 0x0c2400048c01b5b4 0x4309000123006d6d 0x3c3c00000c03ffff 0xcf0f00000300ffff

def z554 : W := mkw 0x3f77e031aededc0c 0x8fddf80c6bb7b703 0xbfffe2738ffffc1d 0xeffff89ce3ffff07

def z555 : W := mkw 0x4dbe1f0a4c60f0f0 0x536f87c293183c3c 0x0bb81c0008e0e0e2 0x42ee070002383838

def z556 : W := mkw 0x202d64bfb30fbf2c 0x480b592fecc3efcb 0xf47fe3fff71fff1d 0xbd1ff8fffdc7ffc7

def z557 : W := mkw 0x40881f8ed12127f4 0x502207e3b44849fd 0x40001f8ff00003ff 0x100007e3fc0000ff

def z558 : W := mkw 0x400100849f63f7f4 0x5000402127d8fdfd 0x200000000fe3ffff 0x0800000003f8ffff

def z559 : W := mkw 0x02c0094000000000 0x00b0025000000000 0x83c001f000000000 0x20f0007c00000000

def z560 : W := mkw 0xdfffbfdc5ffffbf8 0xb7ffeff717fffefe 0xfffffffc7fffffff 0xffffffff1fffffff

def z561 : W := mkw 0x0c2520000edad800 0x8309480003b6b600 0x3c3c00000ffffc00 0xcf0f000003ffff00

def z562 : W := mkw 0x51bfad8c536bfb60 0x946feb6314dafed8 0xfbbffd8c7be3ffe2 0xfeefff631ef8fff8

def z563 : W := mkw 0x0c0012000c000090 0x0300048003000024 0x040002000400001d 0x0100008001000007

def z564 : W := mkw 0x0d3f160e8e43f5b4 0x434fc583a390fd6d 0xffbf1e0f8fe3ffff 0xffefc783e3f8ffff

def z565 : W := mkw 0x0e4012000c900090 0x0390048003240024 0xefc01e000ffc03ff 0xfbf0078003ff00ff

def z566 : W := mkw 0x8ec01bd48db5b7fc 0x63b006f5236d6dff 0xefc01ff00fffffff 0xfbf007fc03ffffff

def z567 : W := mkw 0x9e64b2500c9c9898 0xa7992c9403272626 0x0444e270041c1c1d 0x0111389c01070707

def z568 : W := mkw 0x7ffffffff36f6f6d 0x1ffffffffcdbdbdb 0xffffffffffffffff 0xffffffffffffffff

def z569 : W := mkw 0x1ffe9f4a40000001 0x07ffa7d290000000 0xcff81ff000000000 0xf3fe07fc00000000

def z570 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0x87c7e00007fc1c00 0x21f1f80001ff0700

def z571 : W := mkw 0x0000000000000000 0x0000000000000000 0x68001c00080003e2 0xda000700020000f8

def z572 : W := mkw 0x9ffffffb6ffedad9 0xa7fffffedbffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z573 : W := mkw 0x9ffedffb612402d9 0x27ffb7fed84900b6 0xdffffffff00003ff 0xf7fffffffc0000ff

def z574 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0x503b1d8c7003e3e2 0x140ec7631c00f8f8

def z575 : W := mkw 0xcfda1f484cf060f0 0x33f687d2133c183c 0x0bb81c0008e0e0e2 0x42ee070002383838

def z576 : W := mkw 0x82c009d001b40248 0x20b00274006d0092 0xe7c003f007fc031d 0xb9f000fc01ff00c7

def z577 : W := mkw 0x1ffe9f4ecc01b5b5 0x47ffa7d3b3006d6d 0x7fbc1e0f8c03ffff 0xdfef0783e300ffff

def z578 : W := mkw 0x800000100c940098 0x2000000403250026 0x00000000041c001d 0x0000000001070007

def z579 : W := mkw 0x1137a000024ad800 0x844de8000092b600 0xb47fe000071ffc00 0xad1ff80001c7ff00

def z580 : W := mkw 0x1e6480000c909000 0x8799200003242400 0x0000000000000000 0x0000000000000000

def z581 : W := mkw 0x1ff69b4000000000 0x07fda6d000000000 0xdffffff000000000 0xf7fffffc00000000

def z582 : W := mkw 0x00880d8c01212360 0x00220363004848d8 0xfbb81d8c0be3e3e2 0xfeee076302f8f8f8

def z583 : W := mkw 0x0c2400048c019504 0x0309000123006541 0x7c3c020f8c03ff1d 0xdf0f0083e300ffc7

def z584 : W := mkw 0x0000000000000000 0x0000000000000000 0x3404000004031c00 0x8d0100000100c700

def z585 : W := mkw 0x113fa40e824bfd24 0xc44fe903a092ff49 0x103fe00f8003fc00 0x040ff803e000ff00

def z586 : W := mkw 0x0000120000000090 0x0000048000000024 0x40001e00000003ff 0x10000780000000ff

def z587 : W := mkw 0x1240a00000980800 0x8490280000260200 0x0040e000001c0000 0x0010380000070000

def z588 : W := mkw 0x40880d0840202060 0x1022034210080818 0x00001c00000000e2 0x0000070000000038

def z589 : W := mkw 0x000120000edad800 0x8000480003b6b600 0xb447e0000ffffc00 0xad11f80003ffff00

def z590 : W := mkw 0x800000948db5b7fc 0x60000025236d6dff 0x200000000fffffff 0x0800000003ffffff

def z591 : W := mkw 0x1e64800000000000 0x0799200000000000 0x0444e00000000000 0x0111380000000000

def z592 : W := mkw 0x0e4000900d940208 0x0390002403650082 0xefc003f00ffc031d 0xfbf000fc03ff00c7

def z593 : W := mkw 0x0c2c562b20000000 0x030b158ac8000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z594 : W := mkw 0x1f7e960e8c01b5b4 0x47dfa583a3006d6d 0xfffffe0f8c03ffff 0xffffff83e300ffff

def z595 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0x9047e1fff31f1c00 0x2411f87ffcc7c700

def z596 : W := mkw 0x0008442b60000001 0x0002110ad8000000 0x0000000ff0000000 0x00000003fc000000

def z597 : W := mkw 0x8ec01bc00db002d0 0x23b006f0036c00b4 0xeb801d800be003e2 0xfae0076002f800f8

def z598 : W := mkw 0x0081098413230340 0x0020426104c8c0d0 0xfb831d8c7be303e2 0xfee0c7631ef8c0f8

def z599 : W := mkw 0x200160b5bf0fbfbc 0x4800582d6fc3efef 0xf447e3ffff1fffff 0xbd11f8ffffc7ffff

def z600 : W := mkw 0x0080090000000000 0x0020024000000000 0xcb801d8000000000 0xf2e0076000000000

def z601 : W := mkw 0x20006021a0080c04 0x0800180868020301 0x0004e00380001c00 0x00013800e0000700

def z602 : W := mkw 0x002c040e8001b524 0x400b0103a0006d49 0x743c020f8403ff1d 0x9d0f0083e100ffc7

def z603 : W := mkw 0x4113000052424000 0x1044c00014909000 0x0003000070000000 0x0000c0001c000000

def z604 : W := mkw 0x000020000c989800 0x8000080003262600 0x00000000041c1c00 0x0000000001070700

def z605 : W := mkw 0x5ffedfef71212361 0x17ffb7fbdc4848d8 0xdffffffff00003e2 0xf7fffffffc0000f8

def z606 : W := mkw 0x0fda1f4840000000 0x03f687d210000000 0xdffb1ffc70000000 0xf7fec7ff1c000000

def z607 : W := mkw 0x3fffffffffdfdf0d 0x8ffffffffff7f7c3 0xffffffffffffff1d 0xffffffffffffffc7

def z608 : W := mkw 0x0ec009800db00240 0x03b00260036c0090 0xefc01d800ffc03e2 0xfbf0076003ff00f8

def z609 : W := mkw 0x1e64a0000c989800 0x8799280003262600 0x3c7ce0000c1ffc00 0xcf1f38000307ff00

def z610 : W := mkw 0x40890d8c53636360 0x1022436314d8d8d8 0x60001d8c7be3e3e2 0x180007631ef8f8f8

def z611 : W := mkw 0x8000009001b40248 0x20000024006d0092 0x0000000003fc0000 0x0000000000ff0000

def z612 : W := mkw 0x80801bd00db402d8 0x202006f4036d00b6 0x60001ff00ffc03ff 0x180007fc03ff00ff

def z613 : W := mkw 0x3e64f273a00c0c0d 0x0f993c9ce8030303 0x0444e273841c1c1d 0x0111389ce1070707

def z614 : W := mkw 0x1ff7e9616edad801 0x87fdfa585bb6b600 0xbfffe1f07ffffc00 0xeffff87c1fffff00

def z615 : W := mkw 0x8eec1fda0db4b2f8 0x63bb07f6836d2cbe 0xeff81ff00ffce3ff 0xfbfe07fc03ff38ff

def z616 : W := mkw 0x0112000000000000 0x0044800000000000 0x9bbb000000000000 0xe6eec00000000000

def z617 : W := mkw 0x0ec01b4000000000 0x03b006d000000000 0x0b801c0000000000 0x42e0070000000000

def z618 : W := mkw 0x40885fef71212361 0x102217fbdc4848d8 0x40001ffff00003e2 0x100007fffc0000f8

def z619 : W := mkw 0x8ec009d00db40248 0x23b00274036d0092 0xafc001f00ffc0000 0xebf0007c03ff0000

def z620 : W := mkw 0x0f5300000ed24000 0x03d4c00003b49000 0xbffb00000fffe000 0xeffec00003fff800

def z621 : W := mkw 0x0008040800000000 0x0002010200000000 0x58381c0c00000000 0xd60e070300000000

def z622 : W := mkw 0x1ffe9f4a4cd0d001 0x87ffa7d293343400 0x0bb81c0008e0e000 0x42ee070002383800

def z623 : W := mkw 0x1f77a0900fdeda08 0x87dde82403f7b682 0xffffe3f00fffff1d 0xfffff8fc03ffffc7

def z624 : W := mkw 0x5fffdf6f72436121 0x17fff7dbdc90d848 0xdffffffff003e000 0xf7fffffffc00f800

def z625 : W := mkw 0x8ec13bd00ffedad8 0xa3b04ef403ffb6b6 0xefc01ff00fffffff 0xfbf007fc03ffffff

def z626 : W := mkw 0x0008040c8c01b5b4 0x4002010323006d6d 0x78381c0c0c03ffff 0xde0e07030300ffff

def z627 : W := mkw 0x1f77a000024ad800 0x87dde8000092b600 0x9fffe0000003fc00 0xe7fff8000000ff00

def z628 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xc3831d8c73e003e2 0x30e0c7631cf800f8

def z629 : W := mkw 0x113fe42b624ad801 0x844ff90ad892b600 0x103fe00ff003fc00 0x040ff803fc00ff00

def z630 : W := mkw 0x80000090012402d8 0x20000024004900b6 0x00000000000003ff 0x00000000000000ff

def z631 : W := mkw 0x000000048c01b5b4 0x4000000123006d6d 0x7404020f8c03ffff 0x9d010083e300ffff

def z632 : W := mkw 0x419a0d8841606260 0x1066836210581898 0xebb81d800be0e3e2 0xfaee076002f838f8

def z633 : W := mkw 0x1113a000024a4800 0x8444e80000929200 0x0003e00000000000 0x0000f80000000000

def z634 : W := mkw 0x20004031a004040c 0x0800100c68010103 0x000002738000001d 0x0000009ce0000007

def z635 : W := mkw 0x8e4012d00db402d8 0x239004b4036d00b6 0x244002700ffc03ff 0x0910009c03ff00ff

def z636 : W := mkw 0x011320000edad800 0x8044c80003b6b600 0xbbbb00000ffffc00 0xeeeec00003ffff00

def z637 : W := mkw 0xbff7fbf5bfffdfdc 0xaffdfefd6ffff7f7 0xffffffffffffffff 0xffffffffffffffff

def z638 : W := mkw 0x4fdb1fcc53636360 0x13f6c7f314d8d8d8 0xfffb1ffc7be3e3e2 0xfffec7ff1ef8f8f8

def z639 : W := mkw 0x1ffedf6fe00125b5 0x47ffb7dbf800496d 0xdffffffff00003ff 0xf7fffffffc0000ff

def z640 : W := mkw 0x200160b1330e0a08 0x0800582c4cc38282 0xb447e1f0771f1c00 0xad11f87c1dc7c700

def z641 : W := mkw 0x1352800000d04000 0x84d4a00000341000 0x0380000000e00000 0x00e0000000380000

def z642 : W := mkw 0x2c2c763fac0dbdbc 0x4b0b1d8feb036f6f 0x7c7cfe7f8c1fffff 0xdf1f3f9fe307ffff

def z643 : W := mkw 0x1ff6c96160000001 0x07fdb25858000000 0x9fffe1f070000000 0xe7fff87c1c000000

def z644 : W := mkw 0x7fffedbdffffff6c 0x9ffffb6f7fffffdb 0xffffffffffffffff 0xffffffffffffffff

def z645 : W := mkw 0x400120841ffbfb60 0x9000482107fefed8 0x200000000fffffe2 0x0800000003fffff8

def z646 : W := mkw 0x0008160e800125b4 0x40020583a000496d 0x78381e0f8803e3ff 0xde0e0783e200f8ff

def z647 : W := mkw 0x0000000400012120 0x0000000100004848 0x200000000803e3e2 0x080000000200f8f8

def z648 : W := mkw 0xdfffdfff7ff763f9 0x37fff7ffdffdd8fe 0xffffffffffffe3ff 0xfffffffffffff8ff

def z649 : W := mkw 0x000000000c900000 0x0000000003240000 0x200000000ffc0000 0x0800000003ff0000

def z650 : W := mkw 0x2e4160b5bf9f0f0c 0x0b90582d6fe7c3c3 0xffc7e3ffffff1f1d 0xfff1f8ffffffc7c7

def z651 : W := mkw 0x1e64d26320000001 0x07993498c8000000 0xd447e3fff0000000 0xb511f8fffc000000

def z652 : W := mkw 0x00012084130b0b00 0x0000482104c2c2c0 0xf447e18c771f1f00 0xbd11f8631dc7c7c0

def z653 : W := mkw 0x0000009001040208 0x0000002400410082 0x804001f0031c0000 0x2010007c00c70000

def z654 : W := mkw 0x9e64d2732c940099 0x2799349ccb250026 0x0444e273841c001d 0x0111389ce1070007

def z655 : W := mkw 0x1d3ed62fec01b5b5 0x474fb58bfb006d6d 0x7c3ffe0ffc03ffff 0xdf0fff83ff00ffff

def z656 : W := mkw 0x5fffbf8edffbfff4 0xd7ffefe3b7fefffd 0xffffff8fffffffff 0xffffffe3ffffffff

def z657 : W := mkw 0x00012000024ad800 0x800048000092b600 0x000000000003fc00 0x000000000000ff00

def z658 : W := mkw 0x4000000000606060 0x1000000000181818 0x0000000008e0e0e2 0x0000000002383838

def z659 : W := mkw 0x0080090000200040 0x0020024000080010 0x0b801c0008e000e2 0x42e0070002380038

def z660 : W := mkw 0x0c2c160e8001b524 0x430b0583a0006d49 0x5c3c1e0f8003fc00 0xd70f0783e000ff00

def z661 : W := mkw 0x0000120280000494 0x40000480a0000125 0x000002038000001d 0x00000080e0000007

def z662 : W := mkw 0x1f7e960e8cd1f5b4 0xc7dfa583a3347d6d 0x7fbc1e0f8ce3ffff 0xdfef0783e338ffff

def z663 : W := mkw 0x0000001000040008 0x0000000400010002 0x04400270041c001d 0x0110009c01070007

def z664 : W := mkw 0x8fda1fd84db402d8 0x23f687f6136d00b6 0xfffb1ffc7ffc03ff 0xfffec7ff1fff00ff

def z665 : W := mkw 0x0c2520000e0a9800 0x030948000382a600 0xbc7fe0000f1ffc00 0xef1ff80003c7ff00

def z666 : W := mkw 0x1f7fb60a0edad800 0x87dfed8283b6b600 0xfffffe0f8ffffc00 0xffffff83e3ffff00

def z667 : W := mkw 0x1ffe9f4a40000001 0x07ffa7d290000000 0x5fbc1e0f80000000 0xd7ef0783e0000000

def z668 : W := mkw 0x0cac5f6fec01b5b5 0x432b17dbfb006d6d 0x7c3c1ffffc03ffff 0xdf0f07ffff00ffff

def z669 : W := mkw 0x4081098413636360 0x1020426104d8d8d8 0xeb801d800be3e3e2 0xfae0076002f8f8f8

def z670 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0x8bfbe0000bfce000 0x62fef80002ff3800

def z671 : W := mkw 0x0c2412028c009494 0x43090480a3002525 0x6c041e038c001fff 0xdb010780e30007ff

def z672 : W := mkw 0x82c009d001b40248 0x20b00274006d0092 0xebc01df00bfc03e2 0xfaf0077c02ff00f8

def z673 : W := mkw 0xae4172f5bf9f0f9c 0x2b905cbd6fe7c3e7 0xf447e3fff71f1f1d 0xbd11f8fffdc7c7c7

def z674 : W := mkw 0x0c2c160a0c009000 0x030b058283002400 0x7c3c1e0f8c03fc00 0xdf0f0783e300ff00

def z675 : W := mkw 0x4001008013624240 0x1000402004d89090 0x0000000003e00000 0x0000000000f80000

def z676 : W := mkw 0x0009048c13032320 0x0002412304c0c8c8 0xf83b1d8c7b03e3e2 0xfe0ec7631ec0f8f8

def z677 : W := mkw 0x2c2c56bfbd05b7bc 0x4b0b15afef416def 0x7c3c1ffffc03ffff 0xdf0f07ffff00ffff

def z678 : W := mkw 0x0ec85f6b60000001 0x03b217dad8000000 0xcfc01ffff0000000 0xf3f007fffc000000

def z679 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0xa043e1f0771f1f1d 0x2810f87c1dc7c7c7

def z680 : W := mkw 0x00885f6fe00125b5 0x402217dbf800496d 0x40001ffff00003ff 0x100007fffc0000ff

def z681 : W := mkw 0x1136800000000000 0x044da00000000000 0x103fe00000000000 0x040ff80000000000

def z682 : W := mkw 0x1ffe9f4a40000001 0x07ffa7d290000000 0xdbbb1d8c70000000 0xf6eec7631c000000

def z683 : W := mkw 0x00000004800125b4 0x400000012000496d 0x00000000000003ff 0x00000000000000ff

def z684 : W := mkw 0x20897ffff30f0f0d 0x08225ffffcc3c3c3 0xf447fffff71f1f1d 0xbd11fffffdc7c7c7

def z685 : W := mkw 0x0c2d360e8e0bbdb4 0x430b4d83a382ef6d 0xfc7ffe0f8f1fffff 0xff1fff83e3c7ffff

def z686 : W := mkw 0x0001000002020000 0x0000400000808000 0xb003000003030000 0xac00c00000c0c000

def z687 : W := mkw 0x0cac5f6b60000001 0x032b17dad8000000 0x5c3c1ffff0000000 0xd70f07fffc000000

def z688 : W := mkw 0x1f7680000c009000 0x07dda00003002400 0xbfffe0000c03fc00 0xeffff8000300ff00

def z689 : W := mkw 0x0008040c00012120 0x0002010300004848 0x1038000c0003e000 0x040e00030000f800

def z690 : W := mkw 0x0001000002424000 0x0000400000909000 0x200000000be3e000 0x0800000002f8f800

def z691 : W := mkw 0x800000900db402d8 0x20000024036d00b6 0xe44003f00ffc03ff 0xb91000fc03ff00ff

def z692 : W := mkw 0x1f7e960a00000000 0x07dfa58280000000 0xdffffe0f80000000 0xf7ffff83e0000000

def z693 : W := mkw 0x1fffad084edad800 0x87ffeb4213b6b600 0xfffffd8c7ffffc00 0xffffff631fffff00

def z694 : W := mkw 0xcec11bd41ff763f8 0x33b046f507fdd8fe 0xefc01ff00fffe3ff 0xfbf007fc03fff8ff

def z695 : W := mkw 0x0001200002da4800 0x8000480000b69200 0x0000000003fc0000 0x0000000000ff0000

def z696 : W := mkw 0x000120048edbfdb4 0xc000480123b6ff6d 0x200000000fffffff 0x0800000003ffffff

def z697 : W := mkw 0xaec17bf13fbe0ad8 0x2bb05efc4fef82b6 0xefc3fff07ffc03ff 0xfbf0fffc1fff00ff

def z698 : W := mkw 0x9ffe9fda4db402d9 0x27ffa7f6936d00b6 0xeff81ff00ffc03ff 0xfbfe07fc03ff00ff

def z699 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0x93bb018c73e3e000 0x24eec0631cf8f800

def z700 : W := mkw 0x3ffffffb730e0a09 0x0ffffffedcc38282 0xdffffffff31c0000 0xf7fffffffcc70000

def z701 : W := mkw 0x0c2c040c0c01b120 0x030b010303006c48 0x7c3c1c0c0c03ffe2 0xdf0f07030300fff8

def z702 : W := mkw 0x000000000c000090 0x0000000003000024 0x200000000c0003ff 0x08000000030000ff

def z703 : W := mkw 0x1f7fb60a0edaf8b0 0xc7dfed8283b6be2c 0xbffffc000ffffce2 0xefffff0003ffff38

def z704 : W := mkw 0x5fff9fce53636361 0x17ffe7f394d8d8d8 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z705 : W := mkw 0x0001000412030100 0x000040010480c040 0x1003000c70030000 0x0400c0031c00c000

def z706 : W := mkw 0x419b0d8cdf63f7f4 0x5066c36337d8fdfd 0xfbbb1d8c7fe3ffff 0xfeeec7631ff8ffff

def z707 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0xfc7fe3ffff1fff1d 0xff1ff8ffffc7ffc7

def z708 : W := mkw 0x3f77a0949fdfdf0c 0x8fdde82527f7f7c3 0x2bb800000fffff1d 0x4aee000003ffffc7

def z709 : W := mkw 0x1ffedf6b60009001 0x07ffb7dad8002400 0xdffffffff003fc00 0xf7fffffffc00ff00

def z710 : W := mkw 0x8ee41bd20db492d8 0x63b906f4836d24b6 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z711 : W := mkw 0x0008442920000000 0x0002110a48000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z712 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0xa4400000071f1f1d 0xa910000001c7c7c7

def z713 : W := mkw 0x1112c02160000001 0x0444b00858000000 0xd447e3fff0000000 0xb511f8fffc000000

def z714 : W := mkw 0x93d3e9f163fe4a49 0xa4f4fa7c58ff9292 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z715 : W := mkw 0x619b2d8cd36b6f64 0x1866cb6334dadbd9 0xfbbb1d8c7be3ffe2 0xfeeec7631ef8fff8

def z716 : W := mkw 0x913ec4bb6db402d9 0x244fb12edb6d00b6 0x303fe00ffffc03ff 0x0c0ff803ffff00ff

def z717 : W := mkw 0x1ffecd6b60000001 0x07ffb35ad8000000 0x9fffe1fff0000000 0xe7fff87ffc000000

def z718 : W := mkw 0x1f77b2000edad890 0x87ddec8003b6b624 0xbffffc000ffffce2 0xefffff0003ffff38

def z719 : W := mkw 0x00897f6b6edad801 0x80225fdadbb6b600 0x60001ffffffffc00 0x180007ffffffff00

def z720 : W := mkw 0x5eecad8c5db9bb60 0x97bb2b63176e6ed8 0x4444fd8c741c1fe2 0x11113f631d0707f8

def z721 : W := mkw 0x4db71b82df62d6d4 0x536dc6e0b7d8b5b5 0x87870383f7e01c1d 0x21e1c0e0fdf80707

def z722 : W := mkw 0x13fecd6b60000001 0x04ffb35ad8000000 0xdbfffdfff0000000 0xf6ffff7ffc000000

def z723 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0xc7c01ff007fc03ff 0x31f007fc01ff00ff

def z724 : W := mkw 0x0c801b900d2402d8 0x032006e4034900b6 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z725 : W := mkw 0xa00120949fffdfdc 0xa800482527fff7f7 0x200000000fffffff 0x0800000003ffffff

def z726 : W := mkw 0x9ffedf6b6cb000d1 0x27ffb7dadb2c0034 0xfffffffffffc00e2 0xffffffffffff0038

def z727 : W := mkw 0x8e6c164e8c91b5b4 0x639b0593a3246d6d 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z728 : W := mkw 0xa00120949f9f0f9c 0x2800482527e7c3e7 0x20000000071f1f1d 0x0800000001c7c7c7

def z729 : W := mkw 0x13dadf6b60000001 0x04f6b7dad8000000 0xd7c7fffff0000000 0xb5f1fffffc000000

def z730 : W := mkw 0x419b0d0842626060 0x1066c34210989818 0xfbbb1d8c7be3e0e2 0xfeeec7631ef8f838

def z731 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0x5bbffffff0000000 0x56effffffc000000

def z732 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0xfc7ffe0f8c03ffff 0xff1fff83e300ffff

def z733 : W := mkw 0x5ffedf6b60406021 0x17ffb7dad8101808 0xdffffffff000e000 0xf7fffffffc003800

def z734 : W := mkw 0x135bb60e82db6db4 0xc4d6ed83a0b6db6d 0xc3c3fe0f83fc03ff 0x30f0ff83e0ff00ff

def z735 : W := mkw 0x1f7ed62b20000000 0x07dfb58ac8000000 0xdffffffff0000000 0xf7fffffffc000000

def z736 : W := mkw 0x619b2d9cd36f6f6c 0x1866cb6734dbdbdb 0x2bb81c000fffffff 0x4aee070003ffffff

def z737 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0x00000000031c031d 0x0000000000c700c7

def z738 : W := mkw 0x2c2d76bb3f0ebab8 0x4b0b5daecfc3aeae 0x887bfdf07b1ce0e2 0x621eff7c1ec73838

def z739 : W := mkw 0x9ee49bd00db402d8 0x27b926f4036d00b6 0xefc4fff00ffc03ff 0xfbf13ffc03ff00ff

def z740 : W := mkw 0x80801bd00db402d8 0x202006f4036d00b6 0xeb801ff00ffc03ff 0xfae007fc03ff00ff

def z741 : W := mkw 0x0000526320000001 0x00001498c8000000 0xd447e3fff0000000 0xb511f8fffc000000

def z742 : W := mkw 0x1137a000024ad800 0x844de8000092b600 0xbfffe0000ffffc00 0xeffff80003ffff00

def z743 : W := mkw 0x1ffedf6b6cd0d001 0x87ffb7dadb343400 0xfffffffffffce000 0xffffffffffff3800

def z744 : W := mkw 0x60012094934f6f2c 0x1800482524d3dbcb 0x20000000071fff1d 0x0800000001c7ffc7

def z745 : W := mkw 0x8ee41bd00db402d8 0x23b906f4036d00b6 0xfffc1ff00ffc03ff 0xffff07fc03ff00ff

def z746 : W := mkw 0x0000402120000000 0x0000100848000000 0xf447e3fff400031d 0xbd11f8fffd0000c7

def z747 : W := mkw 0x13d2c965ec01b5b5 0x44f4b2597b006d6d 0xa3c3e1f07c03ffff 0x28f0f87c1f00ffff

def z748 : W := mkw 0x1136c02120000000 0x044db00848000000 0xd47fe3fff0000000 0xb51ff8fffc000000

def z749 : W := mkw 0x519bad8c536b6b60 0x9466eb6314dadad8 0xfbbbfd8c7be3e3e2 0xfeeeff631ef8f8f8

def z750 : W := mkw 0x419a0d0c40616160 0x1066834310185858 0xfbbb1d8c78e3e3e2 0xfeeec7631e38f8f8

def z751 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0x2fc01e700ffc03ff 0x4bf0079c03ff00ff

def z752 : W := mkw 0x3fffbfded30f0f0d 0x0fffeff7b4c3c3c3 0x2bb81c00071f1f1d 0x4aee070001c7c7c7

def z753 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0xffffe18c7ffffc00 0xfffff8631fffff00

def z754 : W := mkw 0x002c040e8c01b5b4 0x400b0103a3006d6d 0x783c1c0f8c03ffff 0xde0f0703e300ffff

def z755 : W := mkw 0x1f7ed66b60000001 0x07dfb59ad8000000 0xd47fe3fff0000000 0xb51ff8fffc000000

def z756 : W := mkw 0x11becd6b60000001 0x046fb35ad8000000 0x103fe1fff0000000 0x040ff87ffc000000

def z757 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xfffffd8c7be3e3e2 0xffffff631ef8f8f8

def z758 : W := mkw 0x5ffedf6b6cf0f061 0x97ffb7dadb3c3c18 0xdffffffff8e0e0e2 0xf7fffffffe383838

def z759 : W := mkw 0x419b0d0c52636160 0x1066c3431498d858 0xdbbb1d8c78e3e0e2 0xf6eec7631e38f838

def z760 : W := mkw 0x9ffedf6b602000d1 0x27ffb7dad8080034 0xdffffffff00000e2 0xf7fffffffc000038

def z761 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x543c1e0f8403ffff 0x150f0783e100ffff

def z762 : W := mkw 0x8ec05b612cb000d0 0x23b016d84b2c0034 0xdfc7fffff8e000e2 0xf7f1fffffe380038

def z763 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0xfffffc000fffffe2 0xffffff0003fffff8

def z764 : W := mkw 0x0c2c160e8c91b5b4 0x430b0583a3246d6d 0x7c3c1e0f8fffffff 0xdf0f0783e3ffffff

def z765 : W := mkw 0x73d3e9b173fe4a48 0x9cf4fa6c5cff9292 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z766 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xffbf1f8ffbe3e3e2 0xffefc7e3fef8f8f8

def z767 : W := mkw 0x1f77b2420edad801 0x87ddec9083b6b600 0xbfffe0000ffffc00 0xeffff80003ffff00

def z768 : W := mkw 0x0080492120000000 0x0020124848000000 0xdfc7fffff0000000 0xf7f1fffffc000000

def z769 : W := mkw 0x1353a0000edad800 0x84d4e80003b6b600 0xbbfbe0000ffffc00 0xeefef80003ffff00

def z770 : W := mkw 0x1e6c960e8c01b5b4 0x479b2583a3006d6d 0x7c7cfe0f8c03ffff 0xdf1f3f83e300ffff

def z771 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0xfc7c1e0f8f1fffff 0xff1f0783e3c7ffff

def z772 : W := mkw 0x600120949fffff6c 0x9800482527ffffdb 0x200000000fffffff 0x0800000003ffffff

def z773 : W := mkw 0x0000402120000000 0x0000100848000000 0x9047e1fff0000000 0x2411f87ffc000000

def z774 : W := mkw 0x91b7bbd0036edad8 0xa46deef400dbb6b6 0x503ffff00003ffff 0x140ffffc0000ffff

def z775 : W := mkw 0x1ffedf6b60200041 0x07ffb7dad8080010 0xdffffffff8e000e2 0xf7fffffffe380038

def z776 : W := mkw 0x00885f6b60000001 0x002217dad8000000 0x5007fffff0000000 0x1401fffffc000000

def z777 : W := mkw 0xcf5b165c5ed761b8 0x33d6c59717b5d86e 0x147b027c741fe01d 0x051ec09f1d07f807

def z778 : W := mkw 0x1ffedf6b6040d001 0x87ffb7dad8103400 0xdffffffff000e000 0xf7fffffffc003800

def z779 : W := mkw 0x619b2d9c536f6b68 0x1866cb6714dbdada 0xfbbb1d8c7bffe3e2 0xfeeec7631efff8f8

def z780 : W := mkw 0x419b0d0c52636160 0x1066c3431498d858 0x7bbb1c0c78e3e3e2 0xdeeec7031e38f8f8

def z781 : W := mkw 0x11bedf6b60000001 0x046fb7dad8000000 0xd47ffffff0000000 0xb51ffffffc000000

def z782 : W := mkw 0x0dbe5f2b60000000 0x036f97cad8000000 0xdffffffff0000000 0xf7fffffffc000000

def z783 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0xabfbe0000ffffc00 0x6afef80003ffff00

def z784 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0x6b801ff00ffc03ff 0x5ae007fc03ff00ff

def z785 : W := mkw 0x5e65d2e733636361 0x179974b9ccd8d8d8 0x2444e2738be3e3e2 0x0911389ce2f8f8f8

def z786 : W := mkw 0x9f77b2400edad890 0xa7ddec9003b6b624 0xbfffe0000ffffc00 0xeffff80003ffff00

def z787 : W := mkw 0x5ffedf6b60604041 0x17ffb7dad8181010 0xdffffffff0e00000 0xf7fffffffc380000

def z788 : W := mkw 0x1ff6db6120000000 0x07fdb6d848000000 0xdffffffff0000000 0xf7fffffffc000000

def z789 : W := mkw 0x1f77b2400edad800 0x87ddec9003b6b600 0xbfffe2700ffffc00 0xeffff89c03ffff00

def z790 : W := mkw 0x60012094936f4f4c 0x1800482524dbd3d3 0x2000000007ff1f1d 0x0800000001ffc7c7

def z791 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0x5bbb1d8c78e3e3e2 0x56eec7631e38f8f8

def z792 : W := mkw 0x0000402120000000 0x0000100848000000 0x5007e3fff0000000 0x1401f8fffc000000

def z793 : W := mkw 0x1dbedf6b60000001 0x076fb7dad8000000 0x5c3ffffff0000000 0xd70ffffffc000000

def z794 : W := mkw 0x613f642ff24bfd24 0x584fd90bfc92ff49 0x103fe00ff003fc00 0x040ff803fc00ff00

def z795 : W := mkw 0x1f76d26320000001 0x07ddb498c8000000 0xdfffe3fff0000000 0xf7fff8fffc000000

def z796 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0xffc31ffc7ffc03ff 0xfff0c7ff1fff00ff

def z797 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xfffb1ffc7be3e3e2 0xfffec7ff1ef8f8f8

def z798 : W := mkw 0x0c2440212c009000 0x030910084b002400 0xfc7fe3fffc03fc00 0xff1ff8ffff00ff00

def z799 : W := mkw 0x0c2412048c019594 0x0309048123006565 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z800 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0xffbc1e0f8fe3ffff 0xffef0783e3f8ffff

def z801 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x583c1e0f8803ffff 0x560f0783e200ffff

def z802 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0x3bbb1c0c7be3e3e2 0x4eeec7031ef8f8f8

def z803 : W := mkw 0x60885ffff125276d 0x182217fffc4949db 0x40001ffff00003ff 0x100007fffc0000ff

def z804 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0x2ffce0000ffffc00 0x4bff380003ffff00

def z805 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0xffc7e3ffffff1f1d 0xfff1f8ffffffc7c7

def z806 : W := mkw 0x1ffedf6b6c909001 0x87ffb7dadb242400 0xdffffffff0000000 0xf7fffffffc000000

def z807 : W := mkw 0x00016025a20b0d04 0x000058096882c341 0xf447e3fff71f1f1d 0xbd11f8fffdc7c7c7

def z808 : W := mkw 0x1f77b2020edad890 0xc7ddec8083b6b624 0xbfffe0000ffffc00 0xeffff80003ffff00

def z809 : W := mkw 0x1f7ec42b60000001 0x07dfb10ad8000000 0xdfffe3fff0000000 0xf7fff8fffc000000

def z810 : W := mkw 0x82c009d00db402d8 0x20b00274036d00b6 0xebc01df00ffc03ff 0xfaf0077c03ff00ff

def z811 : W := mkw 0x419a0d8841606260 0x1066836210581898 0xfbbb1d8c7be0e3e2 0xfeeec7631ef838f8

def z812 : W := mkw 0x1ffedf6b60d04001 0x87ffb7dad8341000 0xdffffffff0e00000 0xf7fffffffc380000

def z813 : W := mkw 0x419b0d8cd3636764 0x1066c36334d8d9d9 0xfbbf1d8ffbe3ffe2 0xfeefc763fef8fff8

def z814 : W := mkw 0x82ec0dde81b5b76c 0x60bb0377a06d6ddb 0x93fc01ff83fffc00 0x24ff007fe0ffff00

def z815 : W := mkw 0x00890d8c13232360 0x0022436304c8c8d8 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z816 : W := mkw 0x13dacd6960000001 0x04f6b35a58000000 0xdffffffff0000000 0xf7fffffffc000000

def z817 : W := mkw 0x13dadf6b60000001 0x04f6b7dad8000000 0xdbfbfffff0000000 0xf6fefffffc000000

def z818 : W := mkw 0x419b0d8853626260 0x1066c36214d89898 0xdbbb1d8c7be0e0e2 0xf6eec7631ef83838

def z819 : W := mkw 0x3e64f233ac9c9c9c 0xcf993c8ceb272727 0x0444e273841c1c1d 0x0111389ce1070707

def z820 : W := mkw 0x419b0d8cd3636764 0x1066c36334d8d9d9 0xfbbb1d8c7fe3ffff 0xfeeec7631ff8ffff

def z821 : W := mkw 0x11becd2b60000001 0x046fb34ad8000000 0xdffffffff0000000 0xf7fffffffc000000

def z822 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0xfffffffff4031c00 0xfffffffffd00c700

def z823 : W := mkw 0x0f5320000eda4800 0x03d4c80003b69200 0xbfffe0000ffffc00 0xeffff80003ffff00

def z824 : W := mkw 0x1fd2db6160000001 0x07f4b6d858000000 0xdfc7fffff0000000 0xf7f1fffffc000000

def z825 : W := mkw 0x619b0d9cd367676c 0x1866c36734d9d9db 0xfbbb1d8c7be3e3ff 0xfeeec7631ef8f8ff

def z826 : W := mkw 0x419b0d0852626060 0x1066c34214989818 0x0bbb1c0078e0e0e2 0x42eec7001e383838

def z827 : W := mkw 0x002c442b20000000 0x000b110ac8000000 0xd47fe3fff0000000 0xb51ff8fffc000000

def z828 : W := mkw 0x200120949f0f9f0c 0x0800482527c3e7c3 0x200000000f1fff1d 0x0800000003c7ffc7

def z829 : W := mkw 0x419b2d8c536b6b60 0x1066cb6314dadad8 0xfbfbfd8c7bffe3e2 0xfefeff631efff8f8

def z830 : W := mkw 0xae647273ac9c9c9c 0x6b991c9ceb272727 0x0444e273841c1c1d 0x0111389ce1070707

def z831 : W := mkw 0x40880d8c51212360 0x10220363144848d8 0xfbb81d8c7be3e3e2 0xfeee07631ef8f8f8

def z832 : W := mkw 0x2c2d369e9f0fbfbc 0x4b0b4da7a7c3efef 0x28381c000f1fffff 0x4a0e070003c7ffff

def z833 : W := mkw 0x20012094934f4f0c 0x0800482524d3d3c3 0x200000000fffff1d 0x0800000003ffffc7

def z834 : W := mkw 0x419a0d8c51616360 0x10668363145858d8 0xdbbb1d8c78e0e3e2 0xf6eec7631e3838f8

def z835 : W := mkw 0x0e6c160e8c91b5b4 0x439b0583a3246d6d 0x7c7c1e0f8c1fffff 0xdf1f0783e307ffff

def z836 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0xffc41ff00fff1fff 0xfff107fc03ffc7ff

def z837 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x2c3c1e038c03ffff 0x4b0f0780e300ffff

def z838 : W := mkw 0x619a6d39e06c6c6c 0x18669b4e781b1b1b 0x0ffcfe738cfcfcff 0x43ff3f9ce33f3f3f

def z839 : W := mkw 0xa0885fffb12527fc 0x682217ffec4949ff 0x40001ffff00003ff 0x100007fffc0000ff

def z840 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0xfc3f1f8ffc03ffff 0xff0fc7e3ff00ffff

def z841 : W := mkw 0x0c0052212c000090 0x030014884b000024 0xfc47fffffc0003ff 0xff11ffffff0000ff

def z842 : W := mkw 0x3f76c0b5bdd5d70c 0x8fddb02d6f7575c3 0x4bb803fff8e0e31d 0x52ee00fffe3838c7

def z843 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x383c1c0f8c03ffff 0x4e0f0703e300ffff

def z844 : W := mkw 0x82c01bd00db402d8 0x20b006f4036d00b6 0xe3c01ff00ffc03ff 0x38f007fc03ff00ff

def z845 : W := mkw 0x419b0d8853626260 0x1066c36214d89898 0xebbb1d807be0e3e2 0xfaeec7601ef838f8

def z846 : W := mkw 0x419b0d9c53676368 0x1066c36714d9d8da 0xfbbb1d8c7fffe3ff 0xfeeec7631ffff8ff

def z847 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0x9447e3fff71f1c1d 0x2511f8fffdc7c707

def z848 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0xffffe3f00ffffc00 0xfffff8fc03ffff00

def z849 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0x97ffe3fff0000000 0x25fff8fffc000000

def z850 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0xffc41fff8ffc03ff 0xfff107ffe3ff00ff

def z851 : W := mkw 0x1ffedf6b6cd0f0b1 0xc7ffb7dadb343c2c 0xdffffffff8e0e0e2 0xf7fffffffe383838

def z852 : W := mkw 0x82c009d001b40248 0x20b00274006d0092 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z853 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0xffffe20f8ffffc00 0xfffff883e3ffff00

def z854 : W := mkw 0x1f77a000024a4800 0x07dde80000929200 0xbfffe0000ffffc00 0xeffff80003ffff00

def z855 : W := mkw 0x20012094930f2f2c 0x0800482524c3cbcb 0x200000000f1fffff 0x0800000003c7ffff

def z856 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0xffc7fff00ffc03ff 0xfff1fffc03ff00ff

def z857 : W := mkw 0x419b2d8c536b6b60 0x1066cb6314dadad8 0xfbbb1d8c7fffffe2 0xfeeec7631ffffff8

def z858 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0x9bbb1d8c7be3e0e2 0x66eec7631ef8f838

def z859 : W := mkw 0x419a0d0c50616160 0x1066834314185858 0x0bb81c0c78e0e0e2 0x42ee07031e383838

def z860 : W := mkw 0x1e64a0000c989800 0x8799280003262600 0xbffce0000ffffc00 0xefff380003ffff00

def z861 : W := mkw 0x1ffedf6b6c900091 0x07ffb7dadb240024 0xfffffffffffc03ff 0xffffffffffff00ff

def z862 : W := mkw 0x200120949f0f9f9c 0x4800482527c3e7e7 0x20000000071f1f1d 0x0800000001c7c7c7

def z863 : W := mkw 0x0c2c040c8c01b524 0x030b010323006d49 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z864 : W := mkw 0xaec13bd49fbf0fdc 0x2bb04ef527efc3f7 0x2b801c000fff1fff 0x4ae0070003ffc7ff

def z865 : W := mkw 0x1ffedf6b6c00b0b1 0x47ffb7dadb002c2c 0xfffffffffc03fce2 0xffffffffff00ff38

def z866 : W := mkw 0x002c160e8c01b5b4 0x400b0583a3006d6d 0x703c1e0f8c03ffff 0x1c0f0783e300ffff

def z867 : W := mkw 0x0e6c160e8c91b5b4 0x439b0583a3246d6d 0x7fbc1e0f8ce3ffff 0xdfef0783e338ffff

def z868 : W := mkw 0x0000402120000000 0x0000100848000000 0xf447e3fff71c0000 0xbd11f8fffdc70000

def z869 : W := mkw 0x200120949f9f0f0c 0x0800482527e7c3c3 0x200000000fff1f1d 0x0800000003ffc7c7

def z870 : W := mkw 0xaec17b65bebb0dd4 0x2bb05ed96faec375 0x1b87fc0ff8e31ce2 0x46e1ff03fe38c738

def z871 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0x9bfffdfff0000000 0x66ffff7ffc000000

def z872 : W := mkw 0x1240c06120000001 0x0490301848000000 0xd447e3fff0000000 0xb511f8fffc000000

def z873 : W := mkw 0x0e6c160e8c01b5b4 0x439b0583a3006d6d 0xfffc1e0f8c03ffff 0xffff0783e300ffff

def z874 : W := mkw 0x5ffedf6b60202061 0x17ffb7dad8080818 0xdffffffff00000e2 0xf7fffffffc000038

def z875 : W := mkw 0x1024c02320000001 0x04093008c8000000 0xd447e3fff0000000 0xb511f8fffc000000

def z876 : W := mkw 0x00885f6b60000001 0x002217dad8000000 0xc043fffff0000000 0x3010fffffc000000

def z877 : W := mkw 0x0e4040212c900000 0x039010084b240000 0xffc7e3fffffc0000 0xfff1f8ffffff0000

def z878 : W := mkw 0x8ec01bd001b402d8 0x23b006f4006d00b6 0xcfc01ff003fc03ff 0xf3f007fc00ff00ff

def z879 : W := mkw 0x0008562b20000000 0x0002158ac8000000 0xd447fffff0000000 0xb511fffffc000000

def z880 : W := mkw 0x0c2c160e8001b5b4 0x430b0583a0006d6d 0x5c3c1e0f8003ffff 0xd70f0783e000ffff

def z881 : W := mkw 0x019b0d0c42436120 0x0066c3431090d848 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z882 : W := mkw 0x419a0d8c51616360 0x10668363145858d8 0xebb81d8c7be0e3e2 0xfaee07631ef838f8

def z883 : W := mkw 0x60012094932f2f6c 0x1800482524cbcbdb 0x20000000071f1fff 0x0800000001c7c7ff

def z884 : W := mkw 0x0fda5f6960000000 0x03f697da58000000 0xdffffffff0000000 0xf7fffffffc000000

def z885 : W := mkw 0x82c01bd001b402d8 0x20b006f4006d00b6 0xebc01ff00bfc03ff 0xfaf007fc02ff00ff

def z886 : W := mkw 0x411b040c52436120 0x1046c1031490d848 0xfbbb1c0c7be3e3e2 0xfeeec7031ef8f8f8

def z887 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0xfc7c1fff8c03ffff 0xff1f07ffe300ffff

def z888 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xabbb1d807be3e3e2 0x6aeec7601ef8f8f8

def z889 : W := mkw 0x1f7680000c909000 0x07dda00003242400 0xbfffe0000ffffc00 0xeffff80003ffff00

def z890 : W := mkw 0x200160b5b34f4f0c 0x0800582d6cd3d3c3 0xf447e3ffffffff1d 0xbd11f8ffffffffc7

def z891 : W := mkw 0x20012094930f2fbc 0x4800482524c3cbef 0x20000000071f1fff 0x0800000001c7c7ff

def z892 : W := mkw 0x0000402120000000 0x0000100848000000 0xc043e3fff0000000 0x3010f8fffc000000

def z893 : W := mkw 0x1ffedf6b60000091 0x07ffb7dad8000024 0xdffffffff00003ff 0xf7fffffffc0000ff

def z894 : W := mkw 0x419a0d0840606060 0x1066834210181818 0x8bbb1d8078e0e0e2 0x62eec7601e383838

def z895 : W := mkw 0x0c2412028c009494 0x43090480a3002525 0x7c3c1e038c03ffff 0xdf0f0780e300ffff

def z896 : W := mkw 0xb3d3e9f133fe4a48 0xacf4fa7c4cff9292 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z897 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xffbf1d8c7fe3ffe2 0xffefc7631ff8fff8

def z898 : W := mkw 0x011a442960000000 0x0046910a58000000 0xd47fe3fff0000000 0xb51ff8fffc000000

def z899 : W := mkw 0x0ec01b400c900090 0x03b006d003240024 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z900 : W := mkw 0x20012094930fbf2c 0x4800482524c3efcb 0x20000000071fff1d 0x0800000001c7ffc7

def z901 : W := mkw 0x13fecd6b60000001 0x04ffb35ad8000000 0xd7ffe3fff0000000 0xb5fff8fffc000000

def z902 : W := mkw 0x0c24402120000000 0x0309100848000000 0xdc7fe3fff0000000 0xf71ff8fffc000000

def z903 : W := mkw 0x8ee41bd20db402d8 0x23b906f4836d00b6 0xefc41ff38ffc03ff 0xfbf107fce3ff00ff

def z904 : W := mkw 0x80801bd0012402d8 0x202006f4004900b6 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z905 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0xabc01df00ffc03ff 0x6af0077c03ff00ff

def z906 : W := mkw 0x419b0d8853626260 0x1066c36214d89898 0xbbbb1d807be3e0e2 0xeeeec7601ef8f838

def z907 : W := mkw 0x9e64d273ac94949d 0x6799349ceb252527 0x0444e273841c1c1d 0x0111389ce1070707

def z908 : W := mkw 0x419a0d8851606260 0x1066836214581898 0x0bb81d8078e0e0e2 0x42ee07601e383838

def z909 : W := mkw 0x1ee4db6320000001 0x07b936d8c8000000 0xdfc7fffff0000000 0xf7f1fffffc000000

def z910 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0xc7c7fffff0000000 0x31f1fffffc000000

def z911 : W := mkw 0x0080496160000001 0x0020125858000000 0xd447e3fff0000000 0xb511f8fffc000000

def z912 : W := mkw 0x1ffedf6b60900001 0x07ffb7dad8240000 0xdffffffff3fc0000 0xf7fffffffcff0000

def z913 : W := mkw 0x1f77b2020edad800 0x87ddec8083b6b600 0xbfffe2038ffffc00 0xeffff880e3ffff00

def z914 : W := mkw 0x0c2c160e8c01b5b4 0x430b0583a3006d6d 0x68381e0f8c03ffff 0x5a0e0783e300ffff

def z915 : W := mkw 0x119adf6b60000001 0x0466b7dad8000000 0x4003fffff0000000 0x1000fffffc000000

def z916 : W := mkw 0x1e64f263ac989c95 0xc7993c98eb262725 0x0444e273841c1c1d 0x0111389ce1070707

def z917 : W := mkw 0x1f77b2000edad890 0x87ddec8003b6b624 0xbfffe2000ffffc1d 0xeffff88003ffff07

def z918 : W := mkw 0xa0012094932f0fdc 0x2800482524cbc3f7 0x20000000071f1fff 0x0800000001c7c7ff

def z919 : W := mkw 0xe0885ffdf12527fc 0x382217ff7c4949ff 0x40001ffff00003ff 0x100007fffc0000ff

def z920 : W := mkw 0x419b2d8cd36b6f64 0x1066cb6334dadbd9 0xffffff8fffffffff 0xffffffe3ffffffff

def z921 : W := mkw 0xc19b0ddc53676368 0x3066c37714d9d8da 0xfbbb1dfc7be3e3e2 0xfeeec77f1ef8f8f8

def z922 : W := mkw 0x200120949f0f0f9c 0x0800482527c3c3e7 0x200000000f1f1fff 0x0800000003c7c7ff

def z923 : W := mkw 0x2e4120949f9f0f0c 0x0b90482527e7c3c3 0xafc000000fff1f1d 0xebf0000003ffc7c7

def z924 : W := mkw 0x002c040e8001b524 0x400b0103a0006d49 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z925 : W := mkw 0x0e40526120000000 0x0390149848000000 0xd447e3fff0000000 0xb511f8fffc000000

def z926 : W := mkw 0x0008040c8c01b5b4 0x4002010323006d6d 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z927 : W := mkw 0x0c2c160e80012524 0x030b0583a0004949 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z928 : W := mkw 0x0192492160000000 0x0064924858000000 0xd7c7e3fff0000000 0xb5f1f8fffc000000

def z929 : W := mkw 0x313fe42fb24bfd24 0xcc4ff90bec92ff49 0x103fe00ff003fc00 0x040ff803fc00ff00

def z930 : W := mkw 0x02c0496120000000 0x00b0125848000000 0xd7c7e3fff0000000 0xb5f1f8fffc000000

def z931 : W := mkw 0x0193098413634340 0x0064c26104d8d0d0 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z932 : W := mkw 0x0c08160c8c0125b4 0x030205832300496d 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z933 : W := mkw 0xdffedf6b6cf060f1 0x37ffb7dadb3c183c 0xdffffffff8e0e0e2 0xf7fffffffe383838

def z934 : W := mkw 0x1ff6db6360000001 0x07fdb6d8d8000000 0xd7c7e3fff0000000 0xb5f1f8fffc000000

def z935 : W := mkw 0x002c160e8001b5b4 0x400b0583a0006d6d 0x743c1e0f8403ffff 0x9d0f0783e100ffff

def z936 : W := mkw 0x1ffedf6b6c900001 0x07ffb7dadb240000 0xdffffffff41c0000 0xf7fffffffd070000

def z937 : W := mkw 0x1ff6c96160000001 0x07fdb25858000000 0xdfffe3fff0000000 0xf7fff8fffc000000

def z938 : W := mkw 0x8ec01bd00db492d8 0x23b006f4036d24b6 0xefc01ff00fffffff 0xfbf007fc03ffffff

def z939 : W := mkw 0x0c00522120000000 0x0300148848000000 0xdc47fffff0000000 0xf711fffffc000000

def z940 : W := mkw 0x419b0d0c52636160 0x1066c3431498d858 0xbbbb1c0c7be3e0e2 0xeeeec7031ef8f838

def z941 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0xffffe2000fffff1d 0xfffff88003ffffc7

def z942 : W := mkw 0x1e6cd66b20000001 0x079b359ac8000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z943 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0xcbfbfffff0000000 0x72fefffffc000000

def z944 : W := mkw 0x011b048c13436320 0x0046c12304d0d8c8 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z945 : W := mkw 0x1353a00002da4800 0x84d4e80000b69200 0xbfffe0000ffffc00 0xeffff80003ffff00

def z946 : W := mkw 0x8ee41bd00db492d8 0x23b906f4036d24b6 0xeff81ff00ffce3ff 0xfbfe07fc03ff38ff

def z947 : W := mkw 0x419b0d8cd3636764 0x1066c36334d8d9d9 0xfbbb1f8ffbe3e3ff 0xfeeec7e3fef8f8ff

def z948 : W := mkw 0x9ffedf6b6cb0b0f1 0x67ffb7dadb2c2c3c 0xdffffffff8e0e0e2 0xf7fffffffe383838

def z949 : W := mkw 0x419a0d8c51616360 0x10668363145858d8 0x7bb81d8c78e3e3e2 0xdeee07631e38f8f8

def z950 : W := mkw 0x1ffecd2960000000 0x07ffb34a58000000 0xdffffffff0000000 0xf7fffffffc000000

def z951 : W := mkw 0x2c0132949f0f0f9c 0x0b004ca527c3c3e7 0x6c001e000f1f1fff 0xdb00078003c7c7ff

def z952 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0x6bb81d8c7be3e3e2 0x5aee07631ef8f8f8

def z953 : W := mkw 0x600160b5b34f6f2c 0x1800582d6cd3dbcb 0xf447e3fff71fff1d 0xbd11f8fffdc7ffc7

def z954 : W := mkw 0x1f77a0000edad890 0x87dde80003b6b624 0xbfffe0000fffffff 0xeffff80003ffffff

def z955 : W := mkw 0x1377a00002dad800 0x84dde80000b6b600 0xb7ffe00007fffc00 0xadfff80001ffff00

def z956 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0xfffffffff71c0000 0xfffffffffdc70000

def z957 : W := mkw 0x9ffe9f4a4cb0b0f1 0x67ffa7d2932c2c3c 0x0bb81c0008e0e0e2 0x42ee070002383838

def z958 : W := mkw 0x0e40402120000000 0x0390100848000000 0xdfc7e3fff0000000 0xf7f1f8fffc000000

def z959 : W := mkw 0x619b2d9cd36f6f6c 0x1866cb6734dbdbdb 0xfffffd8c7fffffff 0xffffff631fffffff

def z960 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0x00000000031f1c00 0x0000000000c7c700

def z961 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0xfffffffffbe00000 0xfffffffffef80000

def z962 : W := mkw 0x002c160e8001b5b4 0x400b0583a0006d6d 0x783c1e0f8803ffff 0xde0f0783e200ffff

def z963 : W := mkw 0x8ee41bd00db492d8 0x23b906f4036d24b6 0xefc41ff00ffc1fff 0xfbf107fc03ff07ff

def z964 : W := mkw 0x0e6520000e9a9800 0x0399480003a6a600 0xbfffe0000ffffc00 0xeffff80003ffff00

def z965 : W := mkw 0x5ffedf6b6c60f0f1 0x57ffb7dadb183c3c 0xdffffffff8e0e0e2 0xf7fffffffe383838

def z966 : W := mkw 0x419a0d0840606060 0x1066834210181818 0x1bbb1c0c78e0e0e2 0x46eec7031e383838

def z967 : W := mkw 0x9ee49bd00db492d8 0xa7b926f4036d24b6 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z968 : W := mkw 0x000040b5a105070c 0x0000102d684141c3 0xf447e3fff71f1f1d 0xbd11f8fffdc7c7c7

def z969 : W := mkw 0x600120949f6ffffc 0x5800482527dbffff 0x200000000fffffff 0x0800000003ffffff

def z970 : W := mkw 0x20012094932f0f4c 0x0800482524cbc3d3 0x200000000fff1fff 0x0800000003ffc7ff

def z971 : W := mkw 0x1f77a00002dad800 0x87dde80000b6b600 0x9fffe00003fffc00 0xe7fff80000ffff00

def z972 : W := mkw 0x1e64c02120000000 0x0799300848000000 0xd447e3fff0000000 0xb511f8fffc000000

def z973 : W := mkw 0x419b0d8ed3636764 0x5066c363b4d8d9d9 0xfbbb1d8ffbe3e3e2 0xfeeec763fef8f8f8

def z974 : W := mkw 0x419a4d2960606060 0x1066934a58181818 0xdffffffff8e0e0e2 0xf7fffffffe383838

def z975 : W := mkw 0x200160b1b30e0e0c 0x0800582c6cc38383 0xd447e3fff71c1c1d 0xb511f8fffdc70707

def z976 : W := mkw 0xe00120949fff6ffc 0x3800482527ffdbff 0x200000000fffffff 0x0800000003ffffff

def z977 : W := mkw 0x0e4012900d940298 0x039004a4036500a6 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z978 : W := mkw 0x1ffedf6b6c000091 0x07ffb7dadb000024 0xdffffffff400001d 0xf7fffffffd000007

def z979 : W := mkw 0x600160b5b32f2f6c 0x1800582d6ccbcbdb 0xf447e3fff71f1fff 0xbd11f8fffdc7c7ff

def z980 : W := mkw 0x9ee49bd20db402d9 0x27b926f4836d00b6 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z981 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0xfffffffff400031d 0xfffffffffd0000c7

def z982 : W := mkw 0x1ffedf6b6c909001 0x07ffb7dadb242400 0xfffffffffffffc00 0xffffffffffffff00

def z983 : W := mkw 0x9ffe9f4a4cf0d0d1 0xa7ffa7d2933c3434 0x0bb81c0008e0e0e2 0x42ee070002383838

def z984 : W := mkw 0x419b2d9c536f6b68 0x1066cb6714dbdada 0xfffffffc7fffffff 0xffffffff1fffffff

def z985 : W := mkw 0x1fdadf6b60000001 0x07f6b7dad8000000 0xcfc3fffff0000000 0xf3f0fffffc000000

def z986 : W := mkw 0x1ffedf6b6cd0d001 0x87ffb7dadb343400 0xfffffffffce3fc00 0xffffffffff38ff00

def z987 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0x64000200071f1f1d 0x9900008001c7c7c7

def z988 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0x0000000000031f1d 0x000000000000c7c7

def z989 : W := mkw 0x0c2c562b2c00b0b0 0x430b158acb002c2c 0xdc7ffffff800e0e2 0xf71ffffffe003838

def z990 : W := mkw 0x419b0d9c53676368 0x1066c36714d9d8da 0xfbfb1dfc7bffe3e2 0xfefec77f1efff8f8

def z991 : W := mkw 0x0ec85f6b60000001 0x03b217dad8000000 0xdfc7fffff0000000 0xf7f1fffffc000000

def z992 : W := mkw 0x20016035b20f0d0c 0x0800580d6c83c343 0xd447e3fff41f1c1d 0xb511f8fffd07c707

def z993 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0xcbc01ff00bfc03ff 0x72f007fc02ff00ff

def z994 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0xc447e3fff71c1f1d 0x3111f8fffdc707c7

def z995 : W := mkw 0x113fe42fe24bfd25 0xc44ff90bf892ff49 0x103fe00ff003fc00 0x040ff803fc00ff00

def z996 : W := mkw 0x0ec01bd001240248 0x03b006f400490092 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z997 : W := mkw 0x80885fffe12527fd 0x602217fff84949ff 0x40001ffff00003ff 0x100007fffc0000ff

def z998 : W := mkw 0x600160b5b36f4f4c 0x1800582d6cdbd3d3 0xf447e3fff7ff1f1d 0xbd11f8fffdffc7c7

def z999 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xfffb1d8c7fffe3e2 0xfffec7631ffff8f8

def z1000 : W := mkw 0x0008160e800125b4 0x40020583a000496d 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z1001 : W := mkw 0x019a5f6b60000001 0x006697dad8000000 0xdffffffff0000000 0xf7fffffffc000000

def z1002 : W := mkw 0x113ec42b60000001 0x044fb10ad8000000 0x503fe3fff0000000 0x140ff8fffc000000

def z1003 : W := mkw 0x13dacd6b60000001 0x04f6b35ad8000000 0x83c3e1fff0000000 0x20f0f87ffc000000

def z1004 : W := mkw 0x1ffedf6b6c000091 0x07ffb7dadb000024 0xdffffffff80000e2 0xf7fffffffe000038

def z1005 : W := mkw 0x419b2d8c536b6b60 0x1066cb6314dadad8 0xfbbffd8c7be3ffe2 0xfeefff631ef8fff8

def z1006 : W := mkw 0x619b2d9cd36f6f6c 0x1866cb6734dbdbdb 0xfffb1ffc7fffffff 0xfffec7ff1fffffff

def z1007 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0xfffffffff80003e2 0xfffffffffe0000f8

def z1008 : W := mkw 0x20012094930f0f0c 0x0800482524c3c3c3 0x34040000071f1f1d 0x8d01000001c7c7c7

def z1009 : W := mkw 0x0d3720000e4ad800 0x034dc8000392b600 0xbfffe0000ffffc00 0xeffff80003ffff00

def z1010 : W := mkw 0x1eecdf6b60000001 0x07bb37dad8000000 0xd447fffff0000000 0xb511fffffc000000

def z1011 : W := mkw 0xcec01bd05db402d8 0x33b006f4176d00b6 0xefc01ff07ffc03ff 0xfbf007fc1fff00ff

def z1012 : W := mkw 0x200120949f9f9f0c 0x8800482527e7e7c3 0x20000000071f1f1d 0x0800000001c7c7c7

def z1013 : W := mkw 0x1ffedf6b6c009001 0x07ffb7dadb002400 0xdffffffff800e000 0xf7fffffffe003800

def z1014 : W := mkw 0x82c01bd001b402d8 0x20b006f4006d00b6 0xe7c01ff007fc03ff 0xb9f007fc01ff00ff

def z1015 : W := mkw 0x9ffedf6b60b00041 0x27ffb7dad82c0010 0xdffffffff0e00000 0xf7fffffffc380000

def z1016 : W := mkw 0x0112402120000000 0x0044900848000000 0xdfffe3fff0000000 0xf7fff8fffc000000

def z1017 : W := mkw 0x2001209493df4f0c 0x8800482524f7d3c3 0x2000000007ff1f1d 0x0800000001ffc7c7

def z1018 : W := mkw 0x0eec5f6b20000000 0x03bb17dac8000000 0xdffffffff0000000 0xf7fffffffc000000

def z1019 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0xfc47ffffff1f1fff 0xff11ffffffc7c7ff

def z1020 : W := mkw 0x1ffedf6b60404001 0x07ffb7dad8101000 0xdffffffff8e0e000 0xf7fffffffe383800

def z1021 : W := mkw 0x60885fbff12527fc 0x582217effc4949ff 0x40001ffff00003ff 0x100007fffc0000ff

def z1022 : W := mkw 0x1377a00002dad800 0x84dde80000b6b600 0xbbffe0000bfffc00 0xeefff80002ffff00

def z1023 : W := mkw 0x0ec009900db40248 0x03b00264036d0092 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z1024 : W := mkw 0x4c2c160edc01b5b4 0x530b0583b7006d6d 0x7c3c1e0ffc03ffff 0xdf0f0783ff00ffff

def z1025 : W := mkw 0x13d2c96160000001 0x04f4b25858000000 0x93c7e1fff0000000 0x24f1f87ffc000000

def z1026 : W := mkw 0x13fedf6b60000001 0x04ffb7dad8000000 0xd3fffffff0000000 0x34fffffffc000000

def z1027 : W := mkw 0x1ffedf6b6c00b0b1 0x47ffb7dadb002c2c 0xfffffffffc00e3ff 0xffffffffff0038ff

def z1028 : W := mkw 0x419b0d9c53676368 0x1066c36714d9d8da 0xfbbb1ffc7be3e3ff 0xfeeec7ff1ef8f8ff

def z1029 : W := mkw 0x1137a0000edad800 0x844de80003b6b600 0xbbbfe0000ffffc00 0xeeeff80003ffff00

def z1030 : W := mkw 0x0cac5f6b60000001 0x032b17dad8000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z1031 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xffbb1f8c7fe3e3ff 0xffeec7e31ff8f8ff

def z1032 : W := mkw 0x0000402120000000 0x0000100848000000 0xf447e3fff4031c00 0xbd11f8fffd00c700

def z1033 : W := mkw 0x713fe42df24bfd24 0x9c4ff90b7c92ff49 0x103fe00ff003fc00 0x040ff803fc00ff00

def z1034 : W := mkw 0x00884d2960000000 0x0022134a58000000 0xd447fffff0000000 0xb511fffffc000000

def z1035 : W := mkw 0x1ffedf6b60002021 0x07ffb7dad8000808 0xdffffffff800e0e2 0xf7fffffffe003838

def z1036 : W := mkw 0x419a0d0840606060 0x1066834210181818 0x4bb81d8c78e0e0e2 0x52ee07631e383838

def z1037 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0x97ffe00007fffc00 0x25fff80001ffff00

def z1038 : W := mkw 0x011320000edad800 0x8044c80003b6b600 0xbfffe0000ffffc00 0xeffff80003ffff00

def z1039 : W := mkw 0x73d3e9f1736e4a49 0x1cf4fa7c5cdb9292 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z1040 : W := mkw 0x0c24522320000000 0x03091488c8000000 0xd447e3fff0000000 0xb511f8fffc000000

def z1041 : W := mkw 0x1ffedf6b6c009091 0x47ffb7dadb002424 0xdffffffff0000000 0xf7fffffffc000000

def z1042 : W := mkw 0x200160b5b30f0f0c 0x0800582d6cc3c3c3 0x5447e3fff41f1f1d 0x1511f8fffd07c7c7

def z1043 : W := mkw 0x000160b1230e0a08 0x0000582c48c38282 0xf447e3fff71f1f1d 0xbd11f8fffdc7c7c7

def z1044 : W := mkw 0x13d2c96160000001 0x04f4b25858000000 0xc3c3e3fff0000000 0x30f0f8fffc000000

def z1045 : W := mkw 0x1ffedf6b6c900001 0x07ffb7dadb240000 0xdffffffff8e00000 0xf7fffffffe380000

def z1046 : W := mkw 0x713fe42ff24b6d25 0x1c4ff90bfc92db49 0x103fe00ff003fc00 0x040ff803fc00ff00

def z1047 : W := mkw 0x1ffedf6b6c009001 0x07ffb7dadb002400 0xdffffffff4001c00 0xf7fffffffd000700

def z1048 : W := mkw 0x1ffe9f4a4cd0f0b1 0xc7ffa7d293343c2c 0x0bb81c0008e0e0e2 0x42ee070002383838

def z1049 : W := mkw 0x619b2d9cd36f6f6c 0x1866cb6734dbdbdb 0xffbf1f8fffffffff 0xffefc7e3ffffffff

def z1050 : W := mkw 0x9ffedf6b6cb000d1 0x27ffb7dadb2c0034 0xfffffffffce003ff 0xffffffffff3800ff

def z1051 : W := mkw 0x9e64f2732c9c9899 0xa7993c9ccb272626 0x0444e273841c1c1d 0x0111389ce1070707

def z1052 : W := mkw 0x200120949fdfffbc 0xc800482527f7ffef 0x200000000fffffff 0x0800000003ffffff

def z1053 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0x3bbfe0000ffffc00 0x4eeff80003ffff00

def z1054 : W := mkw 0x200060b1a10c0e0c 0x0800182c68430383 0xf447e3fff71c1f1d 0xbd11f8fffdc707c7

def z1055 : W := mkw 0x200160b5b30f2f2c 0x0800582d6cc3cbcb 0xf447e3ffff1fffff 0xbd11f8ffffc7ffff

def z1056 : W := mkw 0x8e4012500c940098 0x2390049403250026 0xefc01e700ffc03ff 0xfbf0079c03ff00ff

def z1057 : W := mkw 0x4193098053624240 0x1064c26014d89090 0xfbbb1d807be3e3e2 0xfeeec7601ef8f8f8

def z1058 : W := mkw 0xa001209493bf0f4c 0x2800482524efc3d3 0x2000000007ff1f1d 0x0800000001ffc7c7

def z1059 : W := mkw 0x1e6c960e8c91b5b4 0xc79b2583a3246d6d 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z1060 : W := mkw 0x019a0d8c41212360 0x00668363104848d8 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z1061 : W := mkw 0x20006035a00d0d0c 0x0800180d68034343 0xf447e3fff41f1f1d 0xbd11f8fffd07c7c7

def z1062 : W := mkw 0x1ffedf6b6c009091 0x07ffb7dadb002424 0xfffffffffc03ffff 0xffffffffff00ffff

def z1063 : W := mkw 0x1ffedf6b600020b1 0x47ffb7dad800082c 0xdffffffff00000e2 0xf7fffffffc000038

def z1064 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0x547ffffff0000000 0x151ffffffc000000

def z1065 : W := mkw 0x200160b5b32f0f4c 0x0800582d6ccbc3d3 0xf447e3ffffff1fff 0xbd11f8ffffffc7ff

def z1066 : W := mkw 0x1ffedf6b60000001 0x07ffb7dad8000000 0xfffffffff803e000 0xfffffffffe00f800

def z1067 : W := mkw 0x20016031a20e0c0c 0x0800580c68838303 0xf447e3fff71f1c1d 0xbd11f8fffdc7c707

def z1068 : W := mkw 0x113ec42b60000001 0x044fb10ad8000000 0x907fe1fff0000000 0x241ff87ffc000000

def z1069 : W := mkw 0x0c2c160a0c009090 0x030b058283002424 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z1070 : W := mkw 0xbe64f271ac9c9c9c 0xaf993c9c6b272727 0x0444e273841c1c1d 0x0111389ce1070707

def z1071 : W := mkw 0x1ffedf6b6000b021 0x47ffb7dad8002c08 0xdffffffff000e000 0xf7fffffffc003800

def z1072 : W := mkw 0x11bedf6b60000001 0x046fb7dad8000000 0xdbbffffff0000000 0xf6effffffc000000

def z1073 : W := mkw 0x9ffedf6b6cf0d0d1 0xa7ffb7dadb3c3434 0xdffffffff8e0e0e2 0xf7fffffffe383838

def z1074 : W := mkw 0x808009900db402d8 0x20200264036d00b6 0xefc01ff00ffc03ff 0xfbf007fc03ff00ff

def z1075 : W := mkw 0x9ffedf6b6c900091 0x27ffb7dadb240024 0xdffffffff0000000 0xf7fffffffc000000

def z1076 : W := mkw 0x1377a0000edad800 0x84dde80003b6b600 0xb3ffe0000ffffc00 0x2cfff80003ffff00

def z1077 : W := mkw 0x200060b5b10d0f0c 0x0800182d6c4343c3 0xd447e3fff41c1f1d 0xb511f8fffd0707c7

def z1078 : W := mkw 0x0008442b60000001 0x0002110ad8000000 0xd447e3fff0000000 0xb511f8fffc000000

def z1079 : W := mkw 0x20012094934fdf0c 0x8800482524d3f7c3 0x20000000071fff1d 0x0800000001c7ffc7

def z1080 : W := mkw 0x2c2520949f0f9f0c 0x0b09482527c3e7c3 0x3c3c00000f1fff1d 0xcf0f000003c7ffc7

def z1081 : W := mkw 0x419b0d9cd367676c 0x1066c36734d9d9db 0xffff1fffffffffff 0xffffc7ffffffffff

def z1082 : W := mkw 0x019b0d8843624240 0x0066c36210d89090 0xfbbb1d8c7be3e3e2 0xfeeec7631ef8f8f8

def z1083 : W := mkw 0x0008160e8c01b5b4 0x40020583a3006d6d 0x78381e0f8c03ffff 0xde0e0783e300ffff

def z1084 : W := mkw 0x1f76c0212cd0d000 0x87ddb0084b343400 0xdfffe3fff8e0e000 0xf7fff8fffe383800

def z1085 : W := mkw 0x00805b6120000000 0x002016d848000000 0xd447fffff0000000 0xb511fffffc000000

def z1086 : W := mkw 0x419b0d8c53636360 0x1066c36314d8d8d8 0xcbbb1d8c7be0e3e2 0x72eec7631ef838f8

def z1087 : W := mkw 0x1e6c964e8c01b5b5 0x479b2593a3006d6d 0x7c3c1e0f8c03ffff 0xdf0f0783e300ffff

def z1088 : W := mkw 0x1f77a0000edad800 0x87dde80003b6b600 0x9bffe0000bfffc00 0x66fff80002ffff00

def z1089 : W := mkw 0x1352c02120000000 0x04d4b00848000000 0xd7c7e3fff0000000 0xb5f1f8fffc000000

def z1090 : W := mkw 0x1d3ed62b60000001 0x074fb58ad8000000 0xdc7ffffff0000000 0xf71ffffffc000000

def z1091 : W := mkw 0x0e6c164e8c01b5b4 0x439b0593a3006d6d 0x7c7c1e7f8c03ffff 0xdf1f079fe300ffff

def z1092 : W := mkw 0x1ffedf6b6c000001 0x07ffb7dadb000000 0xfffffffffc000000 0xffffffffff000000

def z1093 : W := mkw 0xe3d369f173fe4a48 0x38f4da7c5cff9292 0x83c3e1f073fc0000 0x20f0f87c1cff0000

def z1094 : W := mkw 0xa00120949fbfbffc 0x6800482527efefff 0x200000000fffffff 0x0800000003ffffff

def z1095 : W := mkw 0x5f77a0005edad800 0x97dde80017b6b600 0xbfffe0007ffffc00 0xeffff8001fffff00

def z1096 : W := mkw 0x1f77b2000edad800 0x87ddec8003b6b600 0xfffffe000ffffc00 0xffffff8003ffff00

def z1097 : W := mkw 0x8ec01bd00db402d8 0x23b006f4036d00b6 0xfff81ff00fffe3ff 0xfffe07fc03fff8ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z8,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z11,z9]),(0,[z1,z12,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z13,z5,z9])],[(0,[z1,z2,z14,z3,z4,z5,z9]),(0,[z10,z1,z2,z3,z15,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z16])],[(0,[z1,z2,z3,z17,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z18,z9]),(0,[z1,z2,z3,z4,z5,z19,z9]),(0,[z1,z20,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z22,z4,z5,z9])],[(1,[z23,z2,z3,z24,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z25]),(0,[z26,z1,z2,z3,z4,z5,z9])],[(0,[z27,z1,z2,z3,z4,z5,z9]),(0,[z1,z28,z2,z3,z4,z5,z9]),(0,[z29,z1,z3,z4,z30,z5,z9]),(0,[z1,z2,z3,z4,z30,z5,z9]),(0,[z1,z31,z3,z32,z4,z5,z9]),(0,[z33,z1,z2,z21,z4,z5,z9])],[(0,[z1,z1,z2,z3,z4,z5,z9]),(0,[z34,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z35,z5,z9]),(0,[z36,z2,z3,z4,z5,z37,z9]),(0,[z10,z38,z1,z2,z4,z5,z9]),(0,[z1,z39,z2,z3,z4,z40,z9])],[(0,[z1,z2,z3,z41,z4,z5,z9]),(0,[z42,z10,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z21,z4,z5,z9]),(0,[z1,z2,z21,z4,z5,z43,z9]),(0,[z44,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z45,z3,z4,z5,z9]),(0,[z1,z2,z46,z3,z4,z5,z9])],[(0,[z47,z1,z2,z3,z4,z5,z9]),(0,[z48,z1,z2,z21,z4,z5,z9]),(0,[z1,z8,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z49]),(0,[z1,z2,z3,z4,z5,z9,z50])]],
   [[(0,[z1,z2,z3,z4,z5,z9,z51]),(0,[z1,z2,z3,z4,z5,z52,z9]),(1,[z1,z53,z54,z4,z5,z9]),(0,[z1,z2,z3,z4,z55,z5,z9]),(0,[z1,z2,z3,z21,z4,z56,z9]),(0,[z1,z39,z2,z3,z4,z57,z9]),(0,[z1,z58,z2,z3,z4,z5,z9])],[(0,[z1,z59,z2,z60,z4,z5,z9]),(1,[z1,z61,z2,z4,z5,z9]),(0,[z1,z2,z62,z3,z15,z5,z9]),(0,[z1,z2,z3,z4,z5,z63,z9])],[(0,[z48,z64,z2,z3,z4,z5,z9]),(0,[z1,z65,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z66,z9]),(0,[z1,z2,z3,z4,z5,z67,z9]),(0,[z59,z68,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z9,z69]),(0,[z1,z2,z15,z21,z4,z5,z9]),(0,[z1,z2,z21,z4,z40,z5,z9]),(1,[z1,z2,z3,z70,z5,z63])],[(0,[z36,z2,z3,z24,z4,z5,z9]),(0,[z1,z2,z3,z71,z4,z5,z9]),(1,[z1,z2,z3,z5,z72,z9]),(0,[z73,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z74])],[(0,[z75,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z76,z5,z9]),(0,[z1,z2,z3,z4,z77,z5,z9]),(0,[z1,z2,z3,z4,z5,z78,z9]),(0,[z1,z2,z3,z4,z79,z9,z80])],[(0,[z81,z1,z2,z3,z4,z5,z9])],[(0,[z48,z38,z2,z3,z4,z5,z9]),(0,[z82,z1,z3,z54,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z83,z9]),(0,[z84,z1,z2,z3,z4,z5,z9]),(0,[z85,z1,z2,z3,z4,z86,z9])],[(0,[z87,z1,z2,z3,z4,z35,z9]),(0,[z88,z1,z2,z3,z4,z5,z9]),(0,[z38,z0,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z89,z4,z5,z9]),(0,[z1,z2,z90,z3,z4,z5,z9]),(0,[z1,z2,z3,z91,z4,z5,z9])]],
   [[(0,[z1,z2,z3,z4,z5,z92,z9]),(0,[z1,z2,z3,z4,z5,z93,z9]),(0,[z94,z1,z2,z3,z4,z5,z9]),(0,[z1,z95,z2,z3,z4,z5,z9]),(0,[z1,z96,z2,z3,z4,z5,z9])],[(0,[z38,z2,z97,z3,z4,z5,z9]),(0,[z87,z23,z2,z3,z4,z5,z9]),(0,[z85,z1,z2,z21,z4,z5,z9])],[(0,[z1,z2,z3,z4,z98,z5,z9]),(0,[z1,z2,z3,z4,z5,z99,z9]),(0,[z1,z59,z3,z4,z5,z9,z100]),(0,[z1,z101,z2,z3,z4,z5,z9]),(0,[z102,z1,z2,z3,z4,z5,z9])],[(0,[z27,z2,z3,z103,z4,z5,z9]),(0,[z10,z23,z1,z2,z4,z5,z9]),(0,[z1,z104,z3,z4,z5,z105,z9]),(1,[z1,z106,z2,z4,z5,z107])],[(0,[z1,z2,z3,z108,z4,z5,z9]),(0,[z1,z2,z3,z103,z4,z5,z9]),(0,[z87,z2,z3,z4,z109,z5,z9]),(0,[z1,z2,z110,z3,z4,z5,z9]),(0,[z111,z1,z2,z21,z4,z5,z9]),(0,[z1,z112,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z113])],[(0,[z1,z114,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z115]),(0,[z116,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z117,z5,z9]),(0,[z118,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z119,z9])],[(0,[z1,z2,z3,z4,z120,z5,z9]),(0,[z10,z88,z1,z2,z4,z5,z9]),(0,[z121,z1,z2,z3,z4,z5,z9]),(0,[z29,z1,z3,z4,z122,z5,z9]),(0,[z1,z2,z3,z4,z122,z5,z9]),(0,[z1,z2,z3,z123,z4,z5,z9]),(0,[z1,z124,z2,z3,z4,z5,z9])],[(0,[z1,z104,z97,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z125,z9]),(0,[z1,z126,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z54,z4,z5,z9]),(0,[z1,z127,z2,z3,z4,z5,z9])]],
   [[(0,[z1,z2,z3,z4,z128,z5,z9]),(0,[z1,z129,z2,z4,z30,z5,z9]),(0,[z1,z2,z3,z4,z130,z5,z9]),(0,[z1,z2,z4,z5,z107,z9,z69])],[(0,[z1,z2,z3,z4,z5,z131,z9]),(0,[z132,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z133,z5,z9]),(0,[z1,z3,z4,z5,z134,z86,z9])],[(0,[z1,z135,z2,z3,z4,z5,z9]),(1,[z136,z1,z2,z4,z57,z9]),(0,[z1,z137,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z138,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z139,z9]),(0,[z140,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z141,z9])],[(1,[z1,z2,z3,z4,z5,z142]),(0,[z143,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z144,z9]),(0,[z1,z2,z3,z4,z145,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z80])],[(0,[z29,z1,z2,z21,z4,z5,z9]),(0,[z10,z7,z1,z2,z4,z5,z9]),(0,[z1,z146,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z147]),(0,[z1,z148,z2,z3,z4,z5,z9])],[(0,[z149,z1,z2,z3,z4,z5,z9]),(0,[z10,z1,z8,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z150,z5,z9]),(0,[z1,z151,z2,z3,z4,z5,z9]),(0,[z1,z2,z152,z3,z4,z5,z9])],[(0,[z1,z153,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z154,z4,z5,z9]),(0,[z1,z155,z2,z3,z4,z5,z9]),(0,[z1,z104,z2,z3,z4,z5,z105])]],
   [[(0,[z1,z2,z3,z4,z156,z5,z9]),(0,[z1,z2,z3,z4,z157,z5,z9]),(0,[z1,z2,z3,z4,z158,z5,z9])],[(0,[z10,z82,z1,z2,z4,z5,z9]),(0,[z1,z159,z2,z3,z4,z5,z9]),(0,[z10,z136,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z160,z9])],[(0,[z1,z31,z2,z3,z30,z5,z9]),(0,[z1,z2,z3,z161,z4,z5,z9])],[(0,[z10,z1,z64,z2,z4,z5,z9]),(0,[z162,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z163,z9]),(0,[z1,z2,z3,z4,z122,z40,z9]),(1,[z1,z164,z2,z4,z5,z69]),(0,[z1,z2,z165,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z166,z9]),(1,[z167,z153,z2,z4,z5,z9]),(0,[z1,z168,z2,z3,z4,z5,z9]),(0,[z10,z29,z1,z2,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z105,z9]),(0,[z1,z2,z21,z4,z5,z169,z9]),(0,[z1,z2,z21,z4,z5,z9,z69]),(0,[z1,z2,z3,z4,z170,z5,z9]),(0,[z171,z1,z2,z3,z4,z9,z80]),(0,[z172,z1,z2,z3,z4,z5,z9])],[(1,[z0,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z122,z9]),(0,[z1,z2,z3,z4,z5,z9,z173]),(0,[z1,z2,z3,z4,z5,z174,z9]),(0,[z1,z164,z2,z4,z5,z9,z69])],[(0,[z1,z2,z3,z4,z175,z5,z9])]],
   [[(0,[z1,z2,z176,z3,z4,z5,z9]),(0,[z1,z164,z2,z3,z4,z5,z107])],[(0,[z1,z2,z3,z4,z5,z9,z142]),(0,[z1,z2,z3,z4,z5,z9,z177]),(0,[z1,z2,z178,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z179,z9]),(0,[z10,z1,z2,z3,z21,z5,z9]),(0,[z1,z2,z3,z4,z5,z107,z9]),(0,[z1,z2,z3,z4,z180,z5,z9])],[(0,[z1,z2,z3,z181,z4,z5,z9]),(0,[z1,z2,z3,z60,z4,z5,z9]),(0,[z171,z1,z2,z3,z4,z182,z9])],[(0,[z183,z1,z2,z3,z4,z5,z9]),(0,[z184,z1,z2,z3,z4,z5,z9])],[(0,[z1,z97,z3,z4,z5,z9,z100]),(0,[z1,z2,z3,z4,z5,z185,z9]),(0,[z1,z2,z3,z4,z5,z186,z9]),(0,[z187,z1,z2,z3,z4,z5,z9]),(0,[z1,z188,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z189,z5,z9])],[(0,[z0,z1,z2,z21,z4,z5,z9]),(0,[z10,z190,z1,z2,z4,z5,z9]),(1,[z1,z2,z191,z4,z5,z9]),(0,[z1,z192,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z182,z5,z9])],[(0,[z1,z2,z3,z4,z5,z9,z193]),(0,[z1,z2,z3,z4,z194,z5,z9])],[(0,[z195,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z196,z4,z5,z9]),(0,[z2,z3,z4,z5,z197,z9,z6]),(0,[z1,z2,z3,z4,z5,z9,z198]),(0,[z199,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z200,z9]),(0,[z10,z1,z2,z201,z4,z5,z9]),(1,[z1,z39,z2,z4,z202,z9]),(0,[z1,z2,z3,z4,z5,z9,z203])]],
   [[(0,[z87,z36,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z37,z9]),(0,[z136,z1,z2,z3,z4,z86,z9])],[(0,[z1,z2,z62,z3,z21,z5,z9]),(0,[z1,z204,z2,z3,z4,z5,z9])],[(0,[z87,z1,z2,z3,z4,z5,z9]),(0,[z10,z36,z1,z2,z4,z5,z9]),(0,[z1,z205,z2,z4,z5,z9,z206])],[(0,[z207,z1,z2,z21,z4,z5,z9]),(0,[z29,z1,z2,z3,z30,z5,z9])],[(1,[z1,z2,z208,z4,z5,z9]),(0,[z1,z2,z3,z4,z209,z5,z9]),(0,[z1,z210,z2,z3,z4,z5,z9]),(0,[z1,z211,z2,z3,z4,z5,z9]),(0,[z212,z1,z31,z2,z4,z5,z9])],[(0,[z213,z1,z2,z3,z4,z5,z9]),(0,[z1,z104,z64,z3,z4,z5,z9]),(0,[z1,z2,z3,z214,z4,z5,z9]),(0,[z1,z215,z2,z3,z4,z5,z9]),(0,[z216,z1,z2,z3,z4,z5,z9]),(0,[z190,z82,z1,z2,z4,z5,z9])],[(0,[z1,z2,z3,z24,z4,z5,z9]),(0,[z1,z2,z3,z4,z217,z5,z9]),(1,[z1,z2,z62,z21,z5,z9]),(0,[z218,z1,z2,z21,z4,z5,z9]),(0,[z219,z1,z2,z21,z4,z5,z9])],[(0,[z207,z2,z97,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z220,z5,z9]),(0,[z1,z2,z3,z4,z5,z221,z9]),(0,[z136,z1,z2,z3,z4,z57,z9])]],
   [[(0,[z1,z2,z3,z4,z5,z9,z222]),(0,[z10,z1,z223,z2,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z224,z9])],[(0,[z1,z2,z3,z4,z225,z5,z9]),(0,[z33,z1,z2,z3,z4,z5,z9]),(1,[z38,z2,z3,z4,z5,z197]),(0,[z1,z2,z3,z226,z4,z5,z9]),(0,[z29,z1,z2,z3,z4,z227,z9]),(0,[z1,z2,z3,z4,z5,z228,z9]),(0,[z1,z2,z3,z4,z5,z229,z9])],[(0,[z1,z2,z3,z4,z230,z5,z9]),(0,[z1,z2,z3,z4,z231,z5,z9]),(0,[z1,z2,z3,z4,z5,z57,z9]),(0,[z1,z106,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z232,z5,z9]),(0,[z1,z2,z3,z4,z182,z40,z9])],[(0,[z10,z27,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z233,z5,z9]),(1,[z1,z2,z3,z4,z234,z9]),(1,[z190,z82,z1,z4,z5,z9]),(0,[z1,z2,z3,z4,z182,z5,z80])],[(0,[z48,z1,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z109,z5,z9]),(0,[z1,z2,z3,z235,z4,z5,z9]),(0,[z1,z2,z4,z202,z5,z57,z9]),(0,[z1,z2,z3,z4,z5,z236,z9]),(0,[z1,z2,z3,z4,z5,z237,z9])],[(0,[z238,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z239,z4,z5,z9]),(0,[z23,z1,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z240,z9]),(0,[z1,z2,z3,z4,z182,z79,z9])],[(0,[z88,z1,z2,z3,z4,z109,z9]),(0,[z10,z1,z31,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z241,z9])]],
   [[(0,[z242,z1,z2,z3,z4,z5,z9]),(0,[z243,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z21,z4,z5,z105,z9]),(0,[z1,z2,z3,z4,z5,z9,z244]),(0,[z171,z1,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z245,z4,z5,z9]),(0,[z1,z2,z3,z246,z4,z5,z9]),(0,[z1,z2,z3,z4,z247,z5,z9]),(0,[z1,z2,z3,z4,z182,z5,z79])],[(0,[z1,z248,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z249]),(0,[z1,z250,z2,z3,z4,z5,z9]),(0,[z1,z2,z21,z4,z5,z9,z251]),(0,[z1,z2,z3,z4,z5,z252,z9])],[(0,[z1,z2,z3,z4,z253,z5,z9]),(0,[z190,z82,z1,z3,z4,z5,z9]),(0,[z1,z31,z2,z3,z4,z5,z9])],[(0,[z38,z1,z2,z3,z4,z5,z9]),(0,[z10,z0,z1,z2,z4,z5,z9]),(0,[z254,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z255,z9]),(0,[z1,z2,z3,z4,z256,z5,z9]),(1,[z1,z2,z21,z4,z5,z9])],[(0,[z199,z59,z2,z3,z4,z5,z9]),(0,[z1,z61,z2,z3,z4,z5,z9]),(1,[z257,z2,z3,z4,z5,z9])],[(0,[z1,z2,z258,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z206])],[(0,[z1,z2,z3,z259,z4,z5,z9]),(0,[z1,z2,z3,z4,z260,z5,z9]),(0,[z10,z1,z2,z4,z5,z86,z9]),(1,[z1,z2,z3,z4,z169,z9])]],
   [[(0,[z261,z1,z2,z3,z4,z5,z9]),(0,[z2,z3,z4,z5,z262,z86,z9]),(0,[z1,z2,z3,z4,z86,z9,z80]),(0,[z1,z2,z3,z4,z40,z9,z80]),(0,[z263,z1,z2,z3,z4,z5,z9])],[(0,[z264,z1,z2,z3,z4,z5,z9]),(0,[z265,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z103,z4,z5,z9,z69]),(0,[z1,z2,z3,z4,z5,z9,z100]),(0,[z111,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z266,z4,z5,z9])],[(0,[z1,z2,z267,z3,z4,z5,z9]),(0,[z1,z268,z2,z3,z4,z5,z9])],[(0,[z269,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z270,z5,z9]),(0,[z1,z2,z3,z271,z4,z5,z9]),(0,[z272,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z273,z9]),(1,[z1,z8,z3,z4,z122,z9]),(0,[z1,z2,z3,z4,z5,z274,z9])],[(0,[z275,z1,z2,z3,z4,z5,z9]),(0,[z36,z1,z2,z3,z4,z109,z9])],[(0,[z1,z2,z3,z4,z5,z276,z9]),(0,[z277,z1,z2,z3,z4,z5,z9]),(0,[z136,z1,z39,z2,z4,z5,z9])],[(0,[z1,z2,z3,z278,z4,z5,z9])]],
   [[(0,[z2,z3,z24,z4,z109,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z279]),(0,[z1,z129,z2,z3,z4,z5,z9]),(0,[z1,z3,z4,z122,z5,z19,z9]),(0,[z280,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z281])],[(0,[z282,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z283,z4,z5,z9])],[(0,[z207,z1,z2,z3,z4,z5,z284]),(0,[z10,z1,z164,z2,z4,z5,z9]),(0,[z1,z285,z2,z3,z4,z5,z9])],[(0,[z29,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z21,z4,z202,z5,z9])],[(1,[z48,z64,z3,z4,z5,z9]),(0,[z1,z153,z2,z4,z5,z9,z69]),(0,[z1,z2,z3,z4,z5,z197,z9]),(0,[z1,z2,z3,z4,z5,z227,z9])],[(0,[z1,z2,z3,z4,z5,z9,z286]),(0,[z1,z2,z3,z4,z5,z287,z9]),(0,[z1,z2,z3,z4,z5,z9,z288]),(0,[z1,z2,z3,z289,z4,z5,z9]),(0,[z1,z2,z290,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z291,z9]),(0,[z292,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z293,z9]),(0,[z294,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z259,z21,z4,z5,z9])],[(0,[z85,z1,z2,z3,z5,z86,z9])]],
   [[(0,[z1,z2,z21,z4,z109,z5,z9]),(0,[z1,z2,z3,z4,z5,z295,z9]),(0,[z1,z2,z3,z4,z5,z296,z9]),(0,[z1,z2,z3,z32,z4,z5,z9]),(0,[z1,z2,z3,z4,z297,z5,z9])],[(0,[z2,z97,z3,z4,z5,z9,z6]),(0,[z298,z1,z2,z3,z4,z5,z9]),(0,[z1,z64,z2,z21,z4,z5,z9]),(0,[z7,z1,z3,z4,z5,z19,z9]),(0,[z299,z10,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z15,z4,z5,z9])],[(0,[z1,z2,z3,z4,z300,z5,z9]),(1,[z27,z2,z103,z4,z5,z9]),(0,[z87,z1,z2,z3,z270,z5,z9]),(0,[z1,z2,z3,z4,z301,z5,z9]),(0,[z29,z1,z2,z3,z4,z302,z9]),(0,[z10,z1,z2,z4,z30,z5,z9]),(0,[z1,z104,z2,z3,z4,z5,z100])],[(0,[z1,z2,z3,z4,z5,z303,z9]),(0,[z1,z2,z3,z4,z304,z5,z9]),(0,[z1,z2,z3,z4,z5,z305,z9]),(1,[z1,z59,z3,z4,z5,z100]),(1,[z10,z1,z2,z5,z86,z9])],[(0,[z48,z2,z3,z4,z5,z9,z6]),(0,[z306,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z40,z37,z9]),(0,[z10,z1,z2,z21,z4,z5,z9]),(0,[z307,z10,z1,z2,z4,z5,z9]),(0,[z10,z171,z1,z2,z4,z5,z9])],[(1,[z1,z2,z154,z4,z5,z9]),(0,[z1,z223,z2,z3,z4,z5,z9]),(0,[z308,z1,z2,z3,z4,z5,z9])],[(0,[z1,z309,z2,z3,z4,z5,z9]),(0,[z1,z59,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z310,z4,z5,z9])],[(0,[z10,z1,z2,z97,z4,z5,z9]),(0,[z1,z311,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z312]),(0,[z10,z1,z2,z4,z5,z63,z9]),(0,[z1,z2,z3,z4,z313,z5,z9]),(0,[z171,z1,z2,z3,z70,z4,z5])]],
   [[(0,[z314,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z315,z5,z9])],[(0,[z1,z153,z2,z54,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z316]),(0,[z1,z104,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z202,z5,z72,z9]),(0,[z317,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z318,z9])],[(0,[z1,z2,z21,z4,z5,z86,z9]),(0,[z319,z1,z2,z3,z4,z5,z9])],[(0,[z320,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z321]),(0,[z322,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z323,z9]),(0,[z10,z10,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z324,z4,z5,z9]),(0,[z325,z1,z2,z3,z4,z5,z9]),(0,[z1,z326,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z327,z5,z9]),(0,[z1,z2,z62,z21,z4,z5,z9]),(0,[z1,z328,z2,z3,z4,z5,z9]),(0,[z1,z329,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z330,z4,z5,z9]),(0,[z1,z2,z3,z331,z4,z5,z9]),(0,[z10,z1,z153,z2,z4,z5,z9]),(0,[z1,z53,z3,z54,z4,z5,z9]),(0,[z1,z2,z201,z3,z4,z5,z9]),(0,[z1,z2,z3,z70,z4,z5,z206]),(0,[z1,z2,z3,z4,z5,z9,z332])],[(0,[z1,z2,z333,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z334,z9]),(0,[z335,z10,z1,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z63,z9,z336])],[(0,[z1,z2,z3,z4,z5,z6,z100]),(0,[z1,z2,z3,z4,z5,z11,z9]),(0,[z1,z2,z3,z15,z4,z40,z9])]],
   [[(0,[z337,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z338,z3,z4,z5,z9]),(1,[z1,z2,z60,z4,z5,z9]),(0,[z1,z3,z4,z5,z105,z9,z100]),(0,[z136,z1,z2,z4,z5,z57,z9]),(1,[z1,z2,z4,z5,z9,z336])],[(0,[z207,z1,z2,z3,z4,z5,z9]),(0,[z339,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z340,z9]),(0,[z136,z1,z2,z3,z4,z5,z9])],[(0,[z82,z1,z2,z21,z4,z5,z9]),(0,[z341,z1,z2,z3,z4,z5,z9]),(0,[z342,z10,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z343,z9])],[(0,[z10,z85,z1,z2,z4,z5,z9]),(0,[z344,z1,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z345,z9]),(0,[z1,z2,z3,z40,z5,z86,z9]),(0,[z42,z1,z2,z3,z4,z180,z9]),(0,[z1,z205,z2,z3,z4,z5,z9])],[(0,[z167,z1,z2,z21,z4,z5,z9]),(0,[z219,z1,z2,z3,z4,z5,z9]),(0,[z346,z1,z2,z3,z4,z5,z9]),(0,[z218,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z347,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z5,z9]),(0,[z1,z2,z348,z3,z4,z5,z9]),(0,[z1,z349,z2,z3,z4,z5,z9])],[(0,[z350,z1,z2,z3,z4,z5,z9]),(0,[z190,z1,z2,z54,z4,z5,z9]),(0,[z1,z2,z3,z351,z4,z5,z9])],[(0,[z1,z2,z3,z4,z37,z86,z9]),(0,[z0,z1,z352,z2,z4,z5,z9]),(0,[z1,z31,z2,z191,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z353]),(0,[z1,z2,z3,z4,z5,z354,z9]),(0,[z1,z2,z355,z3,z4,z5,z9]),(0,[z42,z1,z2,z3,z70,z5,z9]),(0,[z42,z1,z2,z3,z4,z160,z9]),(0,[z42,z1,z2,z3,z4,z182,z5])]],
   [[(0,[z10,z48,z1,z2,z4,z5,z9]),(0,[z356,z1,z2,z3,z4,z5,z9]),(0,[z1,z357,z2,z3,z4,z5,z9]),(0,[z190,z1,z2,z21,z4,z5,z9]),(0,[z1,z358,z2,z3,z4,z5,z9]),(0,[z1,z359,z2,z3,z4,z5,z9]),(0,[z360,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z40,z19,z9]),(0,[z361,z1,z2,z3,z4,z5,z9]),(0,[z362,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z363,z5,z9])],[(0,[z364,z1,z2,z3,z4,z5,z9]),(0,[z344,z10,z1,z2,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z9,z80]),(0,[z1,z2,z3,z4,z5,z72,z9]),(0,[z1,z106,z2,z3,z4,z5,z107])],[(0,[z167,z10,z1,z2,z4,z5,z9]),(0,[z82,z1,z153,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z365])],[(0,[z366,z1,z2,z3,z4,z5,z9]),(0,[z7,z1,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z4,z56,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z367]),(0,[z368,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z369,z3,z4,z5,z9]),(0,[z1,z370,z2,z3,z4,z5,z9]),(0,[z167,z1,z153,z2,z4,z5,z9]),(0,[z371,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z154,z4,z270,z5,z9]),(0,[z1,z2,z21,z4,z30,z5,z9]),(0,[z1,z372,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z373,z4,z5,z9]),(0,[z1,z374,z2,z3,z4,z5,z9]),(0,[z1,z2,z245,z21,z4,z5,z9]),(0,[z171,z1,z2,z3,z4,z5,z9])],[(0,[z375,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z376,z9]),(0,[z10,z1,z104,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z377]),(0,[z1,z2,z21,z21,z4,z5,z9]),(0,[z136,z1,z2,z3,z4,z40,z9])]],
   [[(0,[z82,z1,z2,z103,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z378,z9]),(0,[z1,z2,z3,z379,z4,z5,z9]),(0,[z1,z2,z3,z4,z380,z5,z9]),(0,[z1,z31,z2,z3,z32,z5,z9]),(0,[z1,z164,z2,z21,z4,z5,z9]),(0,[z42,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z381,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z382,z9]),(0,[z87,z2,z3,z4,z270,z5,z9]),(0,[z36,z88,z2,z3,z4,z5,z9]),(0,[z383,z10,z1,z2,z4,z5,z9]),(0,[z384,z1,z2,z3,z4,z5,z9]),(0,[z385,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z386,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z9,z6]),(0,[z1,z387,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z4,z5,z9]),(0,[z1,z2,z21,z4,z5,z63,z9])],[(0,[z1,z2,z3,z4,z388,z5,z9]),(0,[z1,z2,z3,z4,z5,z105,z197]),(0,[z1,z2,z3,z4,z389,z5,z9]),(0,[z10,z1,z2,z4,z202,z5,z9]),(0,[z1,z20,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z390,z4,z5,z9]),(1,[z42,z1,z2,z3,z5,z206])],[(0,[z1,z391,z2,z3,z4,z5,z9]),(0,[z1,z53,z2,z54,z4,z5,z9]),(0,[z392,z10,z1,z2,z4,z5,z9])],[(0,[z1,z106,z2,z54,z4,z5,z9]),(0,[z393,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z394,z9])],[(0,[z1,z2,z3,z4,z5,z395,z9]),(1,[z36,z2,z3,z4,z37,z9]),(0,[z1,z2,z3,z4,z5,z396,z9]),(0,[z1,z2,z3,z397,z4,z5,z9]),(0,[z1,z398,z2,z3,z4,z5,z9]),(0,[z1,z399,z2,z3,z4,z5,z9]),(0,[z1,z2,z400,z21,z4,z5,z9]),(0,[z1,z39,z2,z21,z4,z5,z9]),(0,[z401,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z79,z9])],[(0,[z402,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z403]),(0,[z1,z404,z2,z3,z4,z5,z9])]],
   [[(0,[z405,z1,z2,z3,z4,z5,z9]),(0,[z1,z406,z2,z3,z4,z5,z9]),(0,[z1,z2,z4,z5,z9,z49,z206])],[(0,[z407,z1,z2,z3,z4,z5,z9]),(1,[z1,z96,z2,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z9,z408]),(0,[z1,z3,z32,z4,z30,z5,z9]),(0,[z7,z1,z2,z3,z4,z19,z9]),(0,[z10,z1,z2,z70,z4,z5,z9]),(0,[z1,z2,z3,z70,z4,z5,z63]),(0,[z1,z2,z3,z4,z5,z409,z9])],[(0,[z1,z8,z2,z3,z4,z122,z9]),(0,[z10,z1,z2,z4,z182,z5,z9]),(1,[z10,z1,z2,z133,z5,z9]),(0,[z1,z410,z2,z3,z4,z5,z9])],[(0,[z1,z411,z2,z3,z4,z5,z9]),(0,[z153,z2,z3,z103,z4,z5,z9]),(0,[z1,z2,z3,z412,z4,z5,z9]),(0,[z1,z39,z2,z3,z4,z202,z9]),(1,[z1,z2,z3,z4,z182,z79])],[(0,[z1,z2,z3,z4,z5,z9,z413]),(0,[z0,z1,z2,z138,z4,z5,z9]),(1,[z212,z1,z2,z4,z5,z9]),(0,[z1,z414,z2,z3,z4,z5,z9])],[(0,[z1,z64,z3,z4,z5,z9,z100]),(0,[z415,z1,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z37,z9]),(1,[z1,z352,z2,z4,z5,z9]),(0,[z416,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z417,z9]),(0,[z1,z2,z3,z4,z5,z134,z9]),(0,[z1,z2,z3,z4,z5,z9,z418])],[(0,[z1,z2,z3,z4,z5,z284,z9]),(0,[z1,z2,z3,z419,z4,z5,z9]),(0,[z212,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z19,z86,z9]),(0,[z1,z2,z3,z4,z5,z420,z9])]],
   [[(0,[z1,z2,z3,z4,z5,z9,z421]),(0,[z422,z1,z2,z3,z4,z5,z9]),(0,[z257,z2,z3,z4,z5,z86,z9]),(1,[z1,z2,z4,z5,z9,z49])],[(0,[z423,z1,z2,z3,z4,z5,z9]),(1,[z1,z2,z21,z4,z56,z9])],[(0,[z85,z1,z2,z3,z4,z5,z9])],[(0,[z27,z1,z2,z21,z4,z5,z9]),(0,[z1,z424,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z425,z9]),(0,[z1,z2,z3,z4,z5,z426,z9])],[(0,[z10,z1,z2,z24,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z427,z9]),(0,[z1,z2,z3,z428,z4,z5,z9]),(0,[z1,z2,z3,z429,z4,z5,z9]),(0,[z1,z2,z21,z4,z5,z9,z80]),(0,[z430,z1,z2,z3,z4,z5,z9])],[(1,[z10,z1,z2,z4,z5,z9])],[(0,[z1,z64,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z431,z5,z9]),(0,[z1,z2,z3,z432,z4,z5,z9]),(0,[z1,z2,z3,z4,z433,z5,z9])]],
   [[(0,[z434,z1,z2,z3,z4,z5,z9]),(0,[z1,z435,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z436,z5,z9]),(0,[z1,z2,z32,z21,z4,z5,z9]),(0,[z1,z2,z3,z437,z4,z5,z9]),(0,[z1,z2,z3,z21,z4,z169,z9])],[(0,[z10,z1,z2,z4,z5,z57,z9]),(0,[z1,z2,z3,z4,z438,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z439])],[(0,[z38,z2,z3,z4,z5,z197,z9]),(0,[z1,z2,z3,z440,z4,z5,z9]),(0,[z1,z2,z3,z4,z441,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z442]),(1,[z265,z1,z3,z4,z5,z9]),(0,[z42,z171,z1,z2,z3,z4,z5]),(0,[z443,z1,z2,z3,z4,z5,z9])],[(0,[z444,z1,z2,z3,z4,z5,z9])],[(0,[z27,z1,z153,z2,z4,z5,z9]),(0,[z445,z1,z2,z3,z4,z5,z9]),(0,[z1,z3,z32,z4,z122,z5,z9]),(0,[z10,z1,z2,z4,z5,z446,z9]),(0,[z1,z447,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z448])],[(0,[z10,z207,z1,z2,z4,z5,z9]),(0,[z1,z2,z449,z3,z4,z5,z9]),(0,[z1,z450,z2,z3,z4,z5,z9]),(0,[z0,z1,z2,z3,z4,z5,z197]),(0,[z1,z2,z21,z4,z5,z9,z6]),(0,[z1,z2,z3,z4,z5,z451,z9]),(0,[z452,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z453]),(0,[z335,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z21,z4,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z43,z9])],[(0,[z1,z2,z2,z3,z4,z5,z9]),(0,[z88,z1,z2,z21,z4,z5,z9]),(0,[z454,z1,z2,z3,z4,z5,z9])],[(0,[z455,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z456,z9]),(0,[z1,z2,z457,z3,z4,z5,z9])]],
   [[(0,[z48,z1,z64,z3,z4,z5,z9]),(0,[z1,z164,z2,z3,z4,z5,z69]),(0,[z85,z1,z2,z3,z4,z40,z9])],[(0,[z342,z1,z2,z3,z4,z5,z9]),(0,[z87,z1,z2,z3,z24,z5,z9]),(0,[z1,z2,z3,z4,z40,z5,z9]),(0,[z1,z2,z3,z4,z458,z5,z9])],[(0,[z1,z2,z103,z54,z4,z5,z9]),(1,[z1,z2,z3,z4,z35,z9]),(0,[z1,z2,z3,z4,z459,z5,z9]),(0,[z1,z460,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z461]),(0,[z1,z2,z3,z4,z5,z462,z9]),(0,[z42,z1,z2,z3,z5,z9,z206]),(0,[z1,z96,z2,z4,z5,z63,z9])],[(0,[z10,z1,z2,z4,z5,z19,z9]),(0,[z463,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z464,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z465,z9]),(0,[z1,z2,z3,z4,z466,z5,z9]),(0,[z1,z467,z2,z3,z4,z5,z9]),(1,[z1,z2,z138,z4,z5,z9]),(0,[z82,z1,z53,z2,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z9,z206]),(0,[z257,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z468])],[(0,[z1,z2,z97,z21,z4,z5,z9]),(0,[z23,z1,z467,z2,z4,z5,z9]),(0,[z38,z1,z2,z3,z4,z5,z6]),(0,[z469,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z470,z4,z5,z9]),(0,[z1,z2,z21,z70,z4,z5,z9]),(0,[z1,z39,z2,z4,z202,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z471]),(1,[z2,z3,z4,z5,z262,z9]),(0,[z1,z2,z3,z4,z472,z5,z9])],[(0,[z48,z207,z2,z3,z4,z5,z9]),(1,[z207,z97,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z473,z5,z9]),(0,[z1,z2,z21,z4,z182,z5,z9])],[(0,[z1,z2,z4,z5,z252,z86,z9]),(0,[z1,z2,z3,z474,z4,z5,z9])]],
   [[(0,[z82,z1,z2,z3,z4,z5,z9]),(0,[z475,z1,z2,z3,z4,z5,z9]),(0,[z1,z476,z2,z3,z4,z5,z9]),(0,[z477,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z478])],[(0,[z1,z2,z3,z4,z479,z5,z9]),(0,[z480,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z21,z4,z5,z37,z9]),(0,[z481,z1,z2,z3,z4,z5,z9])],[(0,[z10,z1,z2,z4,z270,z5,z9]),(0,[z1,z482,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z3,z5,z86,z9])],[(0,[z483,z1,z2,z3,z4,z5,z9]),(1,[z87,z2,z3,z270,z5,z9]),(1,[z1,z467,z2,z4,z5,z9]),(0,[z1,z484,z2,z3,z4,z5,z9]),(0,[z1,z59,z2,z3,z4,z5,z105]),(0,[z10,z1,z59,z2,z4,z5,z9])],[(0,[z1,z485,z2,z3,z4,z5,z9]),(0,[z36,z1,z2,z21,z4,z5,z9]),(0,[z1,z486,z2,z3,z4,z5,z9]),(1,[z1,z2,z3,z4,z227,z9]),(0,[z1,z2,z3,z4,z487,z5,z9]),(0,[z265,z1,z3,z4,z5,z86,z9]),(0,[z488,z1,z2,z3,z4,z5,z86]),(0,[z1,z2,z3,z4,z5,z9,z489])],[(0,[z1,z2,z3,z4,z5,z490,z9]),(0,[z1,z2,z3,z4,z5,z9,z491])],[(1,[z1,z2,z3,z4,z5,z284]),(0,[z1,z2,z3,z4,z492,z5,z9]),(0,[z1,z153,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z493,z9]),(0,[z0,z1,z2,z3,z4,z5,z9]),(0,[z494,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z21,z24,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z495])]],
   [[(0,[z1,z496,z2,z3,z4,z5,z9]),(0,[z29,z7,z1,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z234,z9]),(0,[z497,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z498,z4,z5,z9])],[(0,[z167,z27,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z197,z9]),(0,[z1,z2,z3,z4,z499,z5,z9]),(0,[z1,z2,z3,z4,z500,z5,z9]),(0,[z1,z2,z3,z501,z4,z5,z9]),(0,[z1,z59,z61,z2,z4,z5,z9]),(0,[z1,z2,z3,z502,z4,z5,z9]),(0,[z1,z2,z62,z3,z5,z86,z9]),(0,[z1,z2,z3,z503,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z504]),(0,[z1,z505,z2,z3,z4,z5,z9])],[(0,[z1,z2,z54,z4,z5,z9,z69]),(0,[z1,z506,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z507])],[(0,[z1,z2,z3,z4,z5,z9,z508]),(0,[z1,z509,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z510,z5,z9]),(0,[z1,z2,z511,z3,z4,z5,z9]),(0,[z1,z2,z3,z191,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z512,z9]),(0,[z1,z2,z21,z4,z5,z57,z9]),(0,[z1,z2,z3,z4,z513,z5,z9])],[(0,[z10,z1,z2,z103,z4,z5,z9]),(1,[z1,z31,z3,z32,z5,z9]),(0,[z1,z2,z3,z4,z5,z514,z9]),(1,[z1,z3,z4,z5,z134,z9])],[(0,[z88,z2,z3,z4,z109,z5,z9]),(0,[z1,z2,z3,z4,z109,z86,z9]),(0,[z10,z1,z2,z32,z4,z5,z9]),(0,[z1,z2,z3,z515,z4,z5,z9]),(0,[z516,z10,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z517,z9])],[(0,[z1,z518,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z519]),(0,[z190,z1,z53,z3,z4,z5,z9]),(0,[z7,z1,z3,z32,z4,z5,z9]),(0,[z10,z1,z2,z4,z122,z5,z9]),(0,[z10,z1,z2,z15,z4,z5,z9]),(0,[z1,z2,z3,z520,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z521])]],
   [[(0,[z1,z2,z3,z4,z522,z5,z9]),(1,[z1,z2,z3,z4,z180,z9])],[(0,[z87,z1,z2,z3,z4,z234,z9]),(0,[z1,z2,z3,z4,z5,z523,z9]),(0,[z1,z2,z3,z4,z524,z5,z9]),(0,[z525,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z526]),(1,[z68,z2,z3,z4,z5,z9]),(1,[z1,z104,z3,z4,z5,z105]),(0,[z10,z1,z106,z2,z4,z5,z9]),(0,[z1,z527,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z182,z86,z9])],[(0,[z1,z2,z3,z528,z4,z5,z9]),(0,[z529,z10,z1,z2,z4,z5,z9]),(0,[z10,z1,z2,z4,z133,z5,z9]),(0,[z1,z2,z3,z5,z63,z9,z206]),(0,[z1,z2,z3,z4,z5,z530,z9])],[(0,[z1,z2,z3,z208,z4,z5,z9]),(0,[z0,z1,z424,z3,z4,z5,z9])],[(0,[z1,z531,z2,z3,z4,z5,z9]),(1,[z1,z2,z373,z4,z5,z9]),(0,[z532,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z169,z9]),(0,[z1,z2,z3,z4,z5,z9,z69]),(1,[z1,z2,z3,z4,z160,z9])],[(0,[z2,z3,z24,z4,z270,z5,z9]),(0,[z1,z2,z3,z4,z5,z533,z9]),(0,[z1,z2,z3,z4,z5,z534,z9])],[(0,[z1,z535,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z536,z5,z9]),(0,[z537,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z373,z4,z30,z5,z9]),(0,[z1,z2,z21,z4,z5,z19,z9]),(0,[z85,z1,z2,z3,z15,z5,z9]),(1,[z488,z1,z2,z3,z4,z5])],[(0,[z538,z1,z2,z3,z4,z5,z9]),(0,[z23,z1,z2,z3,z4,z5,z9]),(0,[z10,z280,z1,z2,z4,z5,z9]),(0,[z10,z1,z2,z62,z4,z5,z9]),(0,[z1,z2,z21,z4,z5,z9,z206])]],
   [[(0,[z1,z539,z2,z3,z4,z5,z9])],[(0,[z87,z1,z2,z21,z4,z5,z9]),(0,[z2,z3,z4,z109,z5,z37,z9]),(0,[z1,z2,z3,z4,z5,z9,z540])],[(0,[z541,z1,z2,z3,z4,z5,z9]),(1,[z10,z1,z2,z15,z5,z9]),(0,[z10,z1,z39,z2,z4,z5,z9]),(0,[z542,z1,z2,z3,z4,z5,z9])],[(0,[z543,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z544]),(0,[z0,z1,z338,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z545,z5,z9]),(1,[z85,z1,z2,z3,z86,z9])],[(0,[z167,z153,z2,z3,z4,z5,z9])],[(1,[z1,z2,z3,z4,z5,z9]),(0,[z546,z1,z2,z3,z4,z5,z9]),(0,[z48,z1,z97,z3,z4,z5,z9]),(0,[z167,z1,z2,z103,z4,z5,z9]),(0,[z1,z2,z21,z4,z270,z5,z9]),(0,[z1,z2,z3,z547,z4,z5,z9]),(0,[z548,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z549,z5,z9]),(0,[z1,z2,z3,z4,z5,z550,z9])],[(0,[z1,z2,z3,z4,z551,z5,z9]),(0,[z1,z552,z2,z3,z4,z5,z9]),(0,[z553,z1,z2,z3,z4,z5,z9]),(0,[z1,z39,z2,z3,z4,z86,z9]),(0,[z1,z2,z3,z4,z554,z5,z9]),(1,[z1,z2,z4,z5,z236,z9])],[(0,[z1,z2,z3,z4,z5,z555,z9]),(0,[z1,z2,z3,z4,z556,z5,z9]),(0,[z82,z1,z106,z2,z4,z5,z9]),(1,[z1,z2,z3,z4,z56,z9])]],
   [[(0,[z87,z10,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z557,z5,z9]),(0,[z1,z2,z3,z4,z558,z5,z9])],[(0,[z559,z1,z2,z3,z4,z5,z9]),(0,[z1,z53,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z54,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z560]),(0,[z488,z1,z2,z3,z4,z5,z9])],[(0,[z561,z1,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z107,z9]),(0,[z1,z106,z2,z21,z4,z5,z9]),(1,[z1,z2,z4,z5,z252,z9])],[(0,[z1,z2,z3,z4,z5,z562,z9]),(0,[z10,z1,z135,z2,z4,z5,z9]),(0,[z1,z2,z161,z21,z4,z5,z9])],[(0,[z207,z1,z64,z3,z4,z5,z9]),(0,[z563,z1,z2,z3,z4,z5,z9]),(1,[z1,z2,z3,z4,z302,z9]),(0,[z1,z564,z2,z3,z4,z5,z9]),(1,[z1,z2,z3,z246,z5,z9])],[(0,[z1,z565,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z566]),(0,[z0,z2,z3,z4,z5,z9,z6]),(0,[z1,z2,z21,z4,z5,z197,z9]),(0,[z1,z2,z3,z4,z5,z9,z567]),(0,[z1,z2,z3,z4,z5,z568,z9]),(0,[z1,z2,z569,z3,z4,z5,z9])],[(0,[z1,z570,z2,z3,z4,z5,z9]),(0,[z571,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z572])],[(0,[z1,z2,z3,z4,z5,z9,z573])]],
   [[(0,[z207,z1,z2,z3,z4,z5,z142]),(0,[z1,z2,z3,z4,z574,z5,z9]),(0,[z171,z1,z2,z3,z4,z5,z80]),(0,[z1,z2,z3,z4,z5,z9,z575])],[(0,[z1,z2,z3,z4,z5,z576,z9]),(0,[z1,z31,z2,z21,z4,z5,z9]),(0,[z1,z2,z577,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z578,z9]),(0,[z1,z579,z2,z3,z4,z5,z9])],[(1,[z1,z424,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z9]),(0,[z38,z1,z2,z21,z4,z5,z9]),(0,[z29,z1,z31,z3,z4,z5,z9]),(0,[z1,z580,z2,z3,z4,z5,z9]),(0,[z1,z8,z3,z4,z122,z5,z9]),(0,[z1,z2,z21,z4,z122,z5,z9]),(0,[z1,z59,z104,z3,z4,z5,z9]),(0,[z10,z1,z2,z3,z133,z5,z9]),(0,[z1,z2,z4,z40,z5,z236,z9])],[(0,[z1,z106,z153,z2,z4,z5,z9]),(0,[z299,z1,z2,z3,z4,z5,z9]),(1,[z1,z129,z2,z4,z5,z9])],[(0,[z29,z1,z2,z3,z32,z5,z9]),(0,[z1,z2,z581,z3,z4,z5,z9]),(0,[z171,z1,z2,z3,z4,z5,z79])],[(0,[z582,z1,z2,z3,z4,z5,z9]),(0,[z583,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z21,z4,z133,z5,z9]),(0,[z1,z164,z106,z2,z4,z5,z9])],[(0,[z584,z1,z2,z3,z4,z5,z9]),(0,[z307,z1,z2,z3,z4,z5,z9]),(1,[z1,z2,z21,z4,z169,z9]),(0,[z1,z2,z3,z15,z40,z5,z9]),(0,[z42,z1,z2,z3,z4,z5,z63]),(0,[z1,z2,z3,z70,z5,z63,z9])],[(0,[z1,z585,z2,z3,z4,z5,z9]),(1,[z88,z2,z3,z4,z109,z9]),(0,[z1,z2,z3,z4,z5,z105,z9]),(0,[z308,z1,z2,z4,z5,z86,z9])]],
   [[(0,[z586,z1,z2,z3,z4,z5,z9]),(0,[z1,z587,z2,z3,z4,z5,z9]),(0,[z1,z106,z2,z103,z4,z5,z9]),(0,[z23,z1,z2,z289,z4,z5,z9]),(0,[z1,z2,z3,z4,z588,z5,z9]),(0,[z589,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z251])],[(0,[z1,z2,z3,z4,z5,z590,z9]),(0,[z1,z591,z2,z3,z4,z5,z9]),(0,[z10,z1,z53,z2,z4,z5,z9]),(0,[z1,z592,z2,z3,z4,z5,z9]),(0,[z1,z8,z2,z21,z4,z5,z9]),(0,[z1,z2,z21,z4,z315,z5,z9])],[(1,[z1,z593,z2,z4,z5,z9]),(0,[z88,z1,z2,z3,z4,z37,z9]),(1,[z1,z338,z3,z4,z5,z9]),(0,[z1,z2,z594,z3,z4,z5,z9]),(0,[z1,z2,z62,z3,z133,z5,z9]),(0,[z1,z2,z21,z4,z150,z5,z9])],[(0,[z1,z2,z97,z3,z4,z5,z9]),(0,[z1,z2,z3,z595,z4,z5,z9]),(0,[z596,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z597,z9]),(0,[z598,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z599,z5,z9]),(0,[z1,z2,z3,z4,z5,z197,z100]),(0,[z10,z1,z2,z4,z5,z79,z9]),(0,[z600,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z517,z86]),(0,[z1,z2,z3,z601,z4,z5,z9]),(0,[z602,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z603,z5,z9]),(0,[z604,z1,z2,z3,z4,z5,z9]),(0,[z82,z1,z2,z4,z5,z9,z69]),(0,[z1,z2,z3,z4,z5,z605,z9]),(0,[z10,z1,z2,z3,z4,z5,z9]),(0,[z1,z606,z2,z3,z4,z5,z9])],[(1,[z1,z2,z289,z4,z5,z9]),(0,[z1,z352,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z607,z5,z9]),(0,[z1,z608,z2,z3,z4,z5,z9])],[(0,[z1,z609,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z610,z5,z9])]],
   [[(0,[z1,z2,z3,z4,z5,z611,z9]),(0,[z1,z2,z3,z4,z5,z612,z9]),(0,[z1,z2,z3,z4,z613,z5,z9])],[(0,[z207,z1,z411,z2,z4,z5,z9]),(0,[z1,z2,z614,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z615]),(0,[z616,z1,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z9,z244]),(0,[z1,z617,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z618,z5,z9])],[(0,[z1,z2,z3,z4,z5,z619,z9]),(0,[z36,z1,z2,z3,z4,z5,z9]),(0,[z1,z104,z2,z3,z4,z5,z9]),(0,[z1,z620,z2,z3,z4,z5,z9])],[(0,[z621,z1,z2,z3,z4,z5,z9]),(0,[z23,z1,z2,z3,z24,z5,z9]),(0,[z1,z2,z622,z3,z4,z5,z9]),(0,[z1,z2,z623,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z624,z9])],[(0,[z27,z1,z2,z103,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z625]),(0,[z626,z1,z2,z3,z4,z5,z9]),(0,[z1,z627,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z628,z5,z9]),(0,[z516,z1,z2,z3,z4,z5,z9]),(0,[z1,z629,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z630,z9]),(0,[z1,z2,z3,z4,z122,z86,z9]),(0,[z1,z2,z62,z3,z4,z5,z9]),(0,[z631,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z21,z4,z5,z107,z9]),(0,[z1,z2,z3,z15,z4,z86,z9]),(0,[z1,z2,z3,z4,z632,z5,z9])],[(0,[z1,z633,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z634,z4,z5,z9]),(0,[z1,z59,z2,z3,z4,z5,z100]),(0,[z1,z2,z3,z4,z5,z635,z9]),(0,[z636,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z103,z21,z4,z5,z9]),(0,[z23,z1,z2,z3,z270,z5,z9]),(0,[z1,z593,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z302,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z637]),(0,[z1,z8,z2,z3,z4,z19,z9]),(0,[z1,z2,z3,z4,z5,z638,z9])]],
   [[(0,[z207,z1,z2,z208,z4,z5,z9]),(0,[z1,z2,z3,z639,z4,z5,z9]),(0,[z1,z2,z3,z640,z4,z5,z9]),(0,[z1,z641,z2,z3,z4,z5,z9]),(0,[z36,z1,z2,z3,z4,z37,z9]),(0,[z1,z2,z3,z4,z642,z5,z9]),(0,[z1,z2,z3,z70,z4,z182,z5])],[(0,[z529,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z643,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z644,z9]),(0,[z1,z2,z3,z4,z645,z5,z9]),(0,[z646,z1,z2,z3,z4,z5,z9]),(1,[z10,z1,z2,z21,z5,z9]),(0,[z1,z2,z3,z4,z202,z5,z9]),(0,[z1,z106,z2,z3,z4,z5,z69])],[(0,[z647,z1,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z9,z100]),(0,[z1,z2,z3,z4,z5,z9,z648])],[(0,[z344,z1,z2,z3,z4,z5,z9]),(0,[z64,z2,z97,z3,z4,z5,z9]),(0,[z649,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z650,z5,z9]),(0,[z1,z651,z2,z3,z4,z5,z9])],[(0,[z167,z1,z2,z3,z4,z5,z9]),(0,[z1,z59,z2,z21,z4,z5,z9]),(0,[z1,z2,z21,z4,z56,z5,z9]),(0,[z1,z106,z2,z4,z5,z107,z9]),(0,[z1,z2,z3,z4,z5,z262,z9]),(1,[z1,z2,z3,z4,z5,z517])],[(0,[z1,z2,z3,z4,z5,z105,z6]),(0,[z652,z1,z2,z3,z4,z5,z9]),(1,[z171,z1,z2,z3,z4,z80])],[(0,[z653,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z109,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z654]),(0,[z1,z655,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z336])]],
   [[(0,[z1,z2,z3,z4,z5,z656,z9]),(0,[z23,z2,z3,z24,z4,z5,z9]),(0,[z10,z1,z2,z4,z441,z5,z9])],[(0,[z207,z1,z97,z3,z4,z5,z9]),(0,[z190,z1,z2,z3,z4,z5,z9]),(0,[z657,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z658,z5,z9]),(0,[z1,z2,z3,z70,z4,z5,z9])],[(1,[z1,z411,z2,z4,z5,z9]),(1,[z7,z1,z3,z4,z19,z9]),(0,[z659,z1,z2,z3,z4,z5,z9])],[(0,[z383,z1,z2,z3,z4,z5,z9]),(0,[z660,z1,z2,z3,z4,z5,z9])],[(0,[z661,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z662,z3,z4,z5,z9]),(0,[z663,z1,z2,z3,z4,z5,z9])],[(0,[z7,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z664])],[(0,[z665,z1,z2,z3,z4,z5,z9]),(0,[z392,z1,z2,z3,z4,z5,z9])],[(0,[z1,z593,z2,z4,z270,z5,z9]),(0,[z38,z1,z2,z3,z4,z5,z197]),(0,[z10,z1,z2,z4,z40,z5,z9]),(0,[z1,z2,z21,z4,z5,z79,z9])]],
   [[(0,[z1,z2,z666,z3,z4,z5,z9]),(0,[z1,z2,z667,z3,z4,z5,z9]),(0,[z1,z668,z2,z3,z4,z5,z9]),(0,[z136,z1,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z4,z669,z5,z9])],[(0,[z1,z670,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z400,z4,z5,z9]),(0,[z1,z164,z2,z3,z4,z5,z9]),(1,[z308,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z86,z9]),(0,[z671,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z672,z9]),(0,[z1,z2,z3,z4,z5,z9,z673])],[(0,[z674,z1,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z675,z5,z9]),(0,[z676,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z677,z5,z9]),(0,[z1,z678,z2,z3,z4,z5,z9]),(0,[z42,z1,z2,z3,z4,z5,z206]),(1,[z1,z205,z2,z4,z5,z9])],[(0,[z1,z2,z3,z679,z4,z5,z9]),(0,[z680,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z109,z40,z9]),(0,[z1,z681,z2,z3,z4,z5,z9]),(1,[z199,z2,z3,z4,z5,z9]),(0,[z1,z2,z682,z3,z4,z5,z9])],[(0,[z683,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z684,z5,z9]),(0,[z136,z1,z2,z3,z4,z202,z9])],[(0,[z1,z53,z2,z3,z4,z5,z9]),(0,[z1,z685,z2,z3,z4,z5,z9]),(0,[z686,z1,z2,z3,z4,z5,z9]),(0,[z1,z39,z2,z3,z4,z5,z9]),(1,[z1,z2,z3,z15,z40,z9])]],
   [[(0,[z1,z687,z2,z3,z4,z5,z9]),(0,[z1,z688,z2,z3,z4,z5,z9]),(0,[z689,z1,z2,z3,z4,z5,z9]),(0,[z690,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z691,z9]),(0,[z362,z1,z2,z21,z4,z5,z9])],[(0,[z1,z2,z692,z3,z4,z5,z9]),(0,[z1,z68,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z693,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z694])],[(0,[z695,z1,z2,z3,z4,z5,z9]),(1,[z29,z1,z3,z30,z5,z9])],[(0,[z696,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z9,z697]),(0,[z1,z2,z3,z4,z5,z446,z9]),(0,[z1,z2,z3,z4,z5,z9,z698])],[(0,[z1,z2,z3,z4,z699,z5,z9])],[(0,[z1,z2,z3,z4,z700,z5,z9]),(0,[z1,z2,z54,z21,z4,z5,z9]),(0,[z701,z1,z2,z3,z4,z5,z9]),(1,[z1,z651,z2,z4,z5,z9])],[(0,[z702,z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z703,z3,z4,z5,z9]),(0,[z1,z2,z21,z4,z5,z9,z100]),(0,[z1,z2,z3,z4,z5,z704,z9]),(0,[z1,z2,z3,z246,z202,z5,z9]),(0,[z705,z1,z2,z3,z4,z5,z9]),(0,[z1,z651,z2,z4,z40,z5,z9])],[(0,[z1,z2,z3,z4,z5,z706,z9]),(0,[z42,z1,z2,z21,z4,z5,z9])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z4,z5,z142]),(0,[z1,z2,z3,z707,z5,z9]),(0,[z23,z2,z289,z24,z5,z9]),(0,[z1,z2,z4,z708,z5,z9]),(0,[z10,z1,z2,z5,z530,z9]),(0,[z85,z257,z2,z3,z86,z9])],[(0,[z1,z2,z208,z4,z5,z284]),(0,[z1,z31,z191,z32,z5,z9]),(0,[z1,z2,z3,z549,z86,z9])],[(0,[z1,z2,z709,z4,z5,z9]),(0,[z48,z64,z21,z4,z5,z9]),(0,[z2,z3,z4,z109,z234,z9]),(0,[z1,z2,z3,z4,z5,z710]),(0,[z711,z1,z2,z4,z5,z9]),(0,[z10,z36,z2,z4,z37,z9]),(0,[z1,z2,z712,z4,z5,z9])],[(0,[z1,z713,z2,z4,z5,z9]),(0,[z2,z3,z4,z5,z9,z714]),(0,[z1,z2,z3,z4,z715,z9])],[(0,[z1,z53,z201,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z716])],[(0,[z1,z2,z717,z4,z5,z9]),(0,[z87,z2,z3,z270,z234,z9]),(0,[z1,z718,z3,z4,z5,z9]),(0,[z10,z1,z2,z196,z5,z9]),(0,[z292,z2,z3,z4,z5,z6]),(1,[z719,z1,z4,z5,z9]),(1,[z1,z3,z4,z720,z9])],[(0,[z2,z3,z4,z721,z37,z9]),(0,[z1,z722,z2,z4,z5,z9])]],
   [[(0,[z1,z2,z3,z4,z5,z723]),(0,[z1,z724,z2,z3,z4,z5]),(0,[z1,z106,z2,z4,z5,z139]),(0,[z29,z1,z3,z30,z227,z9]),(0,[z1,z2,z4,z5,z9,z725]),(0,[z1,z2,z4,z5,z9,z726]),(0,[z218,z2,z259,z4,z5,z9]),(0,[z1,z164,z2,z4,z5,z69]),(0,[z2,z3,z4,z5,z727,z9]),(0,[z1,z2,z4,z5,z9,z728])],[(0,[z1,z729,z2,z4,z5,z9]),(0,[z207,z97,z21,z4,z5,z9]),(0,[z167,z153,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z730,z9]),(0,[z10,z1,z2,z21,z5,z9]),(1,[z1,z2,z4,z5,z716])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z1,z2,z731,z4,z5,z9]),(0,[z10,z732,z2,z4,z5,z9])],[(0,[z1,z2,z89,z21,z5,z9]),(0,[z10,z1,z2,z21,z56,z9])],[(0,[z1,z506,z2,z4,z5,z69]),(0,[z1,z2,z3,z4,z5,z517]),(0,[z1,z2,z4,z5,z733,z9])],[(0,[z734,z2,z3,z4,z5,z9]),(0,[z10,z488,z1,z2,z4,z5])],[(0,[z1,z2,z735,z4,z5,z9]),(0,[z10,z1,z2,z5,z736,z9])],[(0,[z1,z2,z737,z4,z5,z9]),(0,[z553,z153,z2,z4,z5,z9]),(0,[z23,z2,z3,z738,z5,z9]),(0,[z1,z2,z3,z4,z5,z739]),(0,[z1,z2,z3,z4,z5,z740]),(0,[z741,z1,z2,z4,z5,z9]),(0,[z1,z742,z3,z4,z5,z9]),(0,[z1,z2,z743,z4,z5,z9])]],
   [[(0,[z1,z338,z3,z4,z5,z6]),(0,[z10,z1,z2,z161,z5,z9]),(0,[z1,z2,z4,z5,z744,z9])],[(0,[z1,z411,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z745]),(0,[z1,z352,z338,z4,z5,z9]),(0,[z746,z1,z2,z4,z5,z9]),(0,[z7,z1,z3,z4,z19,z9])],[(0,[z27,z747,z2,z4,z5,z9]),(0,[z1,z748,z2,z4,z5,z9])],[(0,[z10,z1,z2,z5,z568,z9]),(0,[z1,z39,z2,z4,z202,z9])],[(0,[z1,z2,z3,z4,z749,z9]),(0,[z1,z2,z21,z4,z750,z9])],[(0,[z732,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z751]),(0,[z1,z2,z4,z752,z5,z9])],[(0,[z1,z753,z3,z4,z5,z9]),(0,[z754,z2,z3,z4,z5,z9]),(0,[z1,z2,z755,z4,z5,z9])],[(0,[z1,z756,z2,z4,z5,z9]),(0,[z0,z424,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z757,z9]),(0,[z10,z1,z753,z4,z5,z9]),(0,[z111,z1,z2,z4,z169,z9]),(0,[z1,z2,z3,z235,z40,z9])]],
   [[(0,[z1,z2,z208,z4,z5,z9]),(0,[z218,z2,z103,z4,z5,z9]),(1,[z2,z3,z738,z5,z9]),(0,[z29,z1,z373,z30,z5,z9]),(0,[z308,z1,z2,z4,z5,z9])],[(0,[z10,z1,z338,z4,z5,z9])],[(0,[z1,z2,z3,z4,z721,z9]),(0,[z1,z2,z4,z5,z758,z9]),(0,[z1,z2,z62,z21,z5,z9]),(0,[z1,z2,z3,z4,z759,z9]),(0,[z1,z39,z2,z246,z202,z9])],[(0,[z1,z2,z21,z599,z5,z9]),(0,[z1,z2,z4,z5,z9,z760]),(0,[z761,z2,z3,z4,z5,z9]),(0,[z1,z2,z4,z5,z9,z762]),(0,[z1,z205,z2,z4,z5,z9]),(0,[z1,z2,z245,z4,z5,z43])],[(0,[z1,z763,z3,z4,z5,z9]),(0,[z764,z2,z3,z4,z5,z9]),(0,[z68,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z15,z441,z9]),(0,[z1,z2,z62,z21,z56,z9])],[(0,[z2,z3,z4,z5,z765,z9]),(0,[z68,z2,z3,z4,z5,z105]),(0,[z10,z1,z2,z4,z766,z9]),(0,[z1,z767,z3,z4,z5,z9]),(0,[z768,z1,z2,z4,z5,z9])],[(0,[z242,z1,z3,z4,z5,z100]),(0,[z1,z769,z3,z4,z5,z9]),(0,[z36,z2,z3,z4,z234,z9]),(0,[z38,z2,z3,z4,z5,z197]),(0,[z770,z2,z3,z4,z5,z9]),(0,[z719,z1,z54,z4,z5,z9]),(0,[z771,z2,z3,z4,z5,z9]),(0,[z1,z2,z4,z5,z772,z9]),(0,[z1,z2,z3,z15,z40,z9])],[(0,[z0,z338,z3,z4,z5,z6]),(0,[z773,z1,z2,z4,z5,z9]),(0,[z652,z1,z2,z3,z86,z9]),(0,[z308,z2,z4,z5,z262,z9])]],
   [[(0,[z1,z2,z3,z4,z234,z9]),(0,[z190,z82,z1,z4,z5,z9]),(0,[z7,z1,z3,z4,z227,z9]),(0,[z1,z3,z4,z5,z9,z774]),(0,[z1,z2,z775,z4,z5,z9]),(0,[z776,z1,z2,z4,z5,z9]),(0,[z171,z1,z2,z3,z4,z777])],[(1,[z734,z3,z4,z5,z9]),(0,[z29,z1,z3,z30,z5,z9]),(0,[z1,z2,z778,z4,z5,z9]),(0,[z1,z2,z21,z4,z779,z9])],[(0,[z1,z2,z3,z4,z780,z9]),(0,[z10,z1,z2,z5,z517,z86]),(0,[z10,z1,z2,z438,z5,z9]),(0,[z1,z2,z165,z3,z86,z9])],[(0,[z1,z781,z2,z4,z5,z9])],[(0,[z153,z747,z2,z4,z5,z9]),(0,[z1,z782,z2,z4,z5,z9]),(0,[z475,z1,z2,z21,z5,z9]),(0,[z10,z1,z783,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z784]),(0,[z1,z39,z2,z4,z785,z9]),(0,[z1,z3,z4,z5,z9,z786])],[(1,[z97,z3,z4,z5,z142]),(0,[z1,z688,z54,z4,z5,z9]),(0,[z1,z2,z4,z5,z787,z9]),(0,[z1,z2,z788,z4,z5,z9]),(0,[z1,z2,z4,z5,z736,z9])],[(0,[z10,z1,z2,z613,z5,z9])],[(0,[z257,z308,z2,z4,z5,z9])]],
   [[(0,[z1,z789,z3,z4,z5,z9])],[(0,[z257,z2,z3,z4,z5,z9]),(0,[z272,z1,z2,z3,z86,z9]),(0,[z1,z2,z4,z5,z790,z9]),(0,[z132,z2,z3,z4,z5,z197]),(0,[z1,z2,z3,z4,z791,z9]),(0,[z792,z1,z2,z4,z5,z9])],[(0,[z1,z793,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z794])],[(0,[z190,z1,z4,z150,z5,z9]),(0,[z1,z795,z2,z4,z5,z9]),(0,[z10,z1,z2,z122,z86,z9]),(0,[z1,z2,z3,z4,z169,z9])],[(0,[z292,z97,z3,z4,z5,z9]),(0,[z36,z2,z21,z4,z37,z9]),(0,[z10,z1,z2,z501,z5,z9]),(0,[z10,z1,z2,z4,z5,z796]),(0,[z308,z1,z4,z5,z134,z9])],[(0,[z1,z411,z2,z4,z5,z142]),(0,[z2,z3,z738,z270,z5,z9]),(0,[z1,z20,z54,z4,z5,z9]),(0,[z1,z59,z61,z4,z5,z100]),(0,[z1,z2,z3,z4,z797,z9]),(0,[z1,z2,z4,z5,z785,z9])],[(0,[z798,z1,z2,z4,z5,z9]),(0,[z799,z2,z3,z4,z5,z9]),(0,[z800,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z351,z5,z9]),(0,[z257,z2,z4,z5,z252,z9])],[(0,[z257,z2,z3,z4,z37,z9]),(0,[z1,z53,z54,z4,z5,z9]),(0,[z801,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z4,z802,z9]),(0,[z1,z3,z4,z5,z803,z9]),(0,[z2,z4,z5,z252,z262,z9])]],
   [[(0,[z1,z61,z2,z4,z5,z9]),(0,[z10,z1,z804,z4,z5,z9])],[(0,[z1,z106,z2,z4,z5,z276]),(0,[z1,z2,z3,z70,z5,z63])],[(0,[z10,z1,z2,z479,z5,z9]),(0,[z1,z2,z3,z5,z72,z9]),(0,[z1,z2,z21,z4,z182,z79])],[(0,[z1,z2,z449,z21,z5,z9]),(0,[z1,z2,z3,z805,z5,z9])],[(0,[z1,z2,z806,z4,z5,z9])],[(0,[z807,z1,z2,z3,z5,z9]),(0,[z38,z2,z3,z4,z5,z619]),(0,[z1,z808,z3,z4,z5,z9]),(0,[z2,z3,z24,z5,z255,z9]),(0,[z1,z2,z809,z4,z5,z9]),(0,[z2,z21,z4,z5,z262,z9])],[],[(0,[z1,z2,z3,z4,z5,z810]),(0,[z1,z2,z21,z4,z811,z9])]],
   [[(0,[z48,z64,z3,z4,z5,z9])],[(0,[z1,z2,z812,z4,z5,z9]),(0,[z1,z2,z3,z4,z813,z9]),(0,[z2,z3,z4,z5,z197,z814]),(0,[z10,z1,z2,z4,z182,z79])],[(0,[z88,z2,z21,z4,z109,z9]),(0,[z1,z106,z2,z4,z5,z107])],[(0,[z10,z538,z1,z2,z5,z9]),(0,[z815,z1,z2,z3,z4,z9]),(0,[z1,z816,z2,z4,z5,z9]),(0,[z10,z1,z2,z500,z5,z9])],[(0,[z48,z2,z3,z4,z5,z142])],[(0,[z1,z817,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z818,z9]),(0,[z10,z1,z104,z4,z5,z105])],[(0,[z1,z2,z3,z4,z819,z9])],[(0,[z674,z2,z103,z4,z5,z9]),(0,[z317,z2,z103,z4,z5,z9]),(0,[z2,z3,z4,z5,z721,z9]),(0,[z1,z59,z3,z4,z5,z100]),(0,[z10,z1,z2,z5,z86,z9]),(0,[z10,z2,z5,z262,z86,z9]),(0,[z1,z2,z21,z4,z820,z9]),(0,[z1,z2,z3,z4,z785,z9]),(0,[z1,z4,z5,z252,z134,z9]),(0,[z1,z821,z2,z4,z5,z9])]],
   [[(0,[z1,z2,z822,z4,z5,z9]),(0,[z68,z2,z60,z4,z5,z9]),(0,[z265,z1,z21,z4,z5,z9]),(0,[z308,z1,z2,z4,z5,z517]),(0,[z1,z823,z3,z4,z5,z9])],[(0,[z1,z2,z824,z4,z5,z9]),(0,[z1,z2,z21,z4,z825,z9]),(0,[z136,z1,z2,z4,z57,z9])],[(0,[z586,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z826,z9]),(0,[z827,z1,z2,z4,z5,z9]),(0,[z10,z1,z2,z520,z5,z9])],[(0,[z1,z2,z828,z4,z5,z9]),(0,[z1,z2,z3,z4,z829,z9]),(0,[z294,z64,z3,z4,z5,z9]),(0,[z1,z2,z3,z196,z40,z9]),(0,[z136,z1,z2,z4,z236,z9])],[(0,[z1,z2,z3,z4,z9,z830]),(0,[z38,z338,z3,z4,z5,z9]),(0,[z10,z1,z2,z684,z5,z9]),(0,[z1,z3,z4,z122,z67,z9]),(0,[z68,z104,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z182,z426])],[(0,[z10,z1,z2,z5,z169,z9]),(0,[z1,z21,z4,z5,z134,z9])],[(0,[z1,z2,z15,z40,z236,z9])],[(0,[z1,z2,z3,z4,z831,z9]),(0,[z1,z2,z752,z133,z5,z9]),(0,[z136,z1,z2,z4,z252,z9])]],
   [[(0,[z1,z2,z21,z4,z35,z9]),(0,[z1,z2,z4,z832,z5,z9]),(0,[z1,z2,z833,z4,z5,z9]),(0,[z1,z2,z21,z4,z834,z9])],[(0,[z64,z734,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z777])],[(0,[z463,z2,z3,z4,z109,z9]),(0,[z719,z1,z53,z4,z5,z9]),(0,[z7,z1,z3,z4,z720,z9]),(0,[z10,z1,z2,z5,z9,z540])],[(0,[z835,z2,z3,z4,z5,z9]),(0,[z1,z8,z3,z4,z720,z9])],[(0,[z1,z2,z3,z4,z5,z836]),(0,[z1,z2,z3,z4,z766,z9]),(0,[z837,z2,z3,z4,z5,z9]),(0,[z1,z2,z4,z5,z9,z336]),(0,[z1,z2,z3,z838,z86,z9])],[(0,[z1,z747,z2,z4,z5,z9]),(0,[z1,z3,z4,z5,z9,z839]),(0,[z10,z1,z2,z71,z5,z9]),(0,[z10,z840,z2,z4,z5,z9])],[(0,[z841,z1,z2,z4,z5,z9]),(0,[z82,z719,z1,z4,z5,z9]),(1,[z1,z3,z842,z5,z9]),(0,[z265,z1,z3,z4,z19,z9]),(0,[z843,z2,z3,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z844]),(0,[z1,z2,z21,z331,z5,z9]),(0,[z10,z1,z2,z4,z35,z9]),(0,[z1,z2,z3,z4,z845,z9]),(0,[z2,z3,z4,z738,z5,z9]),(0,[z1,z2,z21,z310,z5,z9]),(0,[z1,z2,z3,z4,z846,z9])]],
   [[(0,[z1,z2,z3,z847,z5,z9]),(0,[z2,z3,z4,z5,z814,z9]),(0,[z10,z1,z2,z21,z169,z9]),(0,[z10,z1,z848,z4,z5,z9]),(0,[z1,z2,z4,z5,z9,z716]),(0,[z1,z651,z2,z15,z5,z9]),(0,[z1,z2,z70,z5,z63,z336])],[(0,[z87,z2,z21,z270,z5,z9]),(0,[z1,z2,z849,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z850]),(0,[z257,z2,z3,z4,z5,z517])],[(0,[z1,z2,z851,z4,z5,z9]),(0,[z1,z2,z21,z4,z227,z9]),(0,[z1,z2,z62,z752,z5,z9]),(0,[z42,z1,z2,z3,z180,z206])],[(0,[z1,z2,z3,z4,z5,z852]),(0,[z10,z1,z853,z4,z5,z9]),(0,[z1,z854,z3,z4,z5,z9]),(0,[z1,z2,z21,z5,z78,z9])],[(0,[z1,z2,z21,z4,z5,z284]),(0,[z1,z565,z3,z4,z5,z100]),(0,[z1,z2,z855,z4,z5,z9]),(0,[z1,z2,z191,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z856]),(0,[z1,z2,z3,z4,z857,z9]),(0,[z10,z1,z5,z134,z86,z9]),(0,[z42,z1,z2,z21,z5,z206])],[(0,[z1,z2,z3,z4,z858,z9]),(0,[z1,z2,z3,z4,z859,z9]),(0,[z42,z1,z2,z3,z160,z206])],[(0,[z1,z2,z3,z4,z779,z9]),(0,[z1,z860,z3,z4,z5,z9]),(0,[z29,z1,z3,z842,z5,z9]),(0,[z10,z1,z39,z2,z86,z9]),(0,[z42,z1,z2,z3,z158,z5])]],
   [[(0,[z1,z2,z861,z4,z5,z9]),(0,[z1,z2,z862,z4,z5,z9]),(0,[z863,z2,z3,z4,z5,z9]),(0,[z68,z2,z3,z4,z5,z100]),(0,[z1,z104,z3,z4,z5,z774]),(0,[z1,z2,z4,z5,z9,z864])],[(0,[z10,z38,z2,z4,z5,z197]),(0,[z10,z1,z2,z4,z227,z9]),(0,[z1,z2,z865,z4,z5,z9]),(0,[z335,z10,z1,z2,z86,z9]),(0,[z42,z1,z2,z5,z49,z206])],[(0,[z167,z2,z4,z315,z5,z9]),(0,[z190,z719,z1,z4,z5,z9]),(0,[z10,z1,z2,z3,z169,z9]),(0,[z1,z2,z3,z4,z79,z777])],[(0,[z1,z64,z3,z4,z5,z142]),(0,[z10,z1,z2,z4,z5,z284]),(0,[z866,z2,z3,z4,z5,z9]),(0,[z867,z2,z3,z4,z5,z9]),(0,[z868,z1,z2,z4,z5,z9]),(0,[z1,z2,z869,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z796]),(0,[z1,z2,z4,z5,z716,z69]),(1,[z1,z2,z3,z5,z870])],[(0,[z1,z2,z871,z4,z5,z9]),(0,[z1,z872,z2,z4,z5,z9]),(0,[z257,z3,z4,z5,z134,z9]),(0,[z1,z2,z3,z5,z9,z870])],[(0,[z873,z2,z3,z4,z5,z9]),(0,[z265,z1,z3,z4,z227,z9]),(0,[z1,z20,z400,z4,z5,z9]),(0,[z85,z2,z3,z262,z86,z9])],[(0,[z529,z10,z1,z2,z86,z9]),(0,[z1,z2,z5,z736,z86,z9]),(0,[z1,z2,z21,z4,z180,z9]),(1,[z1,z2,z3,z838,z9]),(0,[z1,z651,z2,z15,z40,z9])],[(0,[z1,z2,z4,z5,z874,z9]),(0,[z1,z104,z21,z4,z5,z105]),(0,[z42,z1,z2,z3,z5,z206])]],
   [[(0,[z1,z875,z2,z4,z5,z9])],[(0,[z2,z3,z24,z738,z5,z9]),(0,[z876,z1,z2,z4,z5,z9]),(0,[z1,z877,z2,z4,z5,z9])],[(0,[z1,z2,z3,z4,z5,z878]),(0,[z879,z1,z2,z4,z5,z9]),(0,[z10,z23,z2,z24,z5,z9]),(0,[z880,z2,z3,z4,z5,z9]),(0,[z1,z2,z21,z4,z160,z9]),(0,[z1,z2,z3,z91,z40,z9])],[(0,[z881,z1,z2,z3,z4,z9]),(0,[z1,z2,z3,z4,z882,z9]),(0,[z1,z2,z4,z5,z883,z9]),(0,[z1,z2,z4,z56,z169,z9]),(0,[z1,z2,z15,z21,z40,z9]),(0,[z1,z884,z2,z4,z5,z9])],[(0,[z97,z3,z4,z5,z9,z142])],[(0,[z10,z1,z2,z15,z86,z9]),(0,[z10,z1,z2,z4,z180,z9])],[(0,[z1,z2,z3,z4,z5,z885]),(0,[z1,z2,z3,z4,z886,z9]),(0,[z1,z151,z3,z4,z122,z9]),(0,[z887,z2,z3,z4,z5,z9]),(0,[z10,z1,z2,z130,z5,z9])],[(0,[z2,z3,z4,z5,z814,z6])]],
   [[(0,[z1,z2,z3,z4,z888,z9]),(0,[z1,z889,z3,z4,z5,z9]),(0,[z1,z2,z3,z890,z5,z9]),(0,[z199,z61,z2,z4,z5,z9]),(0,[z10,z171,z1,z2,z4,z80])],[(0,[z1,z2,z891,z4,z5,z9]),(0,[z212,z1,z2,z4,z5,z9]),(0,[z10,z1,z2,z4,z160,z9])],[(0,[z892,z1,z2,z4,z5,z9]),(0,[z1,z2,z893,z4,z5,z9]),(0,[z1,z2,z3,z4,z894,z9]),(0,[z87,z2,z154,z270,z5,z9]),(0,[z338,z3,z4,z5,z9,z6]),(0,[z895,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z182,z237]),(0,[z1,z2,z3,z70,z5,z870]),(0,[z1,z2,z3,z70,z5,z530])],[(0,[z1,z2,z21,z4,z5,z9]),(0,[z207,z97,z3,z4,z5,z284]),(0,[z2,z3,z4,z5,z9,z896])],[(0,[z1,z2,z3,z4,z897,z9]),(0,[z1,z2,z4,z5,z9,z49])],[(0,[z1,z2,z21,z4,z56,z9]),(0,[z136,z1,z2,z4,z11,z9]),(0,[z898,z1,z2,z4,z5,z9])],[(0,[z1,z899,z2,z3,z4,z5]),(0,[z48,z460,z3,z4,z5,z9]),(0,[z23,z2,z21,z24,z5,z9]),(0,[z1,z2,z900,z4,z5,z9]),(0,[z383,z1,z2,z4,z5,z244]),(0,[z10,z1,z2,z158,z5,z9])],[(0,[z1,z901,z2,z4,z5,z9]),(0,[z1,z3,z842,z30,z5,z9]),(0,[z1,z2,z4,z252,z169,z9]),(0,[z1,z39,z2,z3,z72,z9])]],
   [[(0,[z902,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z903]),(0,[z1,z2,z3,z4,z5,z904]),(0,[z10,z1,z2,z4,z5,z905]),(0,[z10,z85,z1,z2,z86,z9]),(0,[z1,z2,z3,z752,z5,z9])],[(0,[z1,z2,z3,z4,z906,z9]),(0,[z1,z2,z3,z4,z9,z907]),(0,[z1,z31,z3,z842,z5,z9]),(0,[z1,z68,z3,z4,z5,z100])],[(0,[z10,z1,z2,z4,z5,z9]),(0,[z1,z2,z21,z4,z302,z9]),(0,[z1,z2,z5,z252,z72,z9])],[(0,[z1,z2,z3,z738,z5,z9]),(0,[z1,z8,z3,z4,z122,z9]),(0,[z10,z1,z2,z170,z5,z9]),(0,[z362,z1,z2,z4,z5,z251]),(0,[z85,z1,z3,z134,z86,z9])],[(0,[z10,z1,z2,z4,z56,z9])],[(0,[z42,z1,z205,z2,z5,z206])],[(0,[z126,z97,z3,z4,z5,z9]),(0,[z265,z1,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z838,z9])],[(0,[z1,z2,z208,z4,z5,z142]),(0,[z199,z59,z3,z4,z5,z100]),(0,[z257,z488,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z908,z9]),(0,[z1,z424,z21,z4,z5,z9]),(0,[z38,z2,z3,z4,z5,z814]),(0,[z1,z909,z2,z4,z5,z9])],[(0,[z1,z2,z910,z4,z5,z9]),(0,[z911,z1,z2,z4,z5,z9]),(0,[z1,z2,z912,z4,z5,z9]),(0,[z1,z913,z3,z4,z5,z9]),(0,[z82,z1,z223,z4,z5,z9]),(0,[z10,z1,z2,z4,z302,z9]),(0,[z10,z1,z2,z246,z5,z9]),(0,[z10,z2,z4,z5,z262,z9])],[(0,[z10,z914,z2,z4,z5,z9])],[(0,[z1,z915,z2,z4,z5,z9]),(0,[z265,z1,z4,z5,z252,z9])],[(0,[z1,z734,z3,z4,z5,z9]),(1,[z2,z3,z4,z721,z9])],[(0,[z1,z916,z2,z3,z4,z9]),(0,[z10,z1,z2,z5,z9,z198]),(0,[z307,z1,z2,z4,z5,z446])],[(0,[z1,z917,z3,z4,z5,z9]),(0,[z10,z1,z424,z4,z5,z9]),(0,[z216,z10,z1,z2,z5,z9]),(0,[z1,z2,z4,z5,z9,z918]),(0,[z443,z1,z2,z3,z86,z9]),(0,[z1,z3,z4,z5,z9,z919])],[(0,[z1,z2,z3,z4,z920,z9]),(0,[z10,z199,z2,z4,z5,z9]),(1,[z10,z1,z2,z169,z9])]],
   [[(0,[z1,z97,z3,z4,z5,z142]),(0,[z1,z2,z3,z4,z5,z850]),(0,[z1,z338,z21,z4,z5,z9]),(0,[z299,z1,z201,z4,z5,z9]),(0,[z85,z488,z1,z2,z3,z86])],[(0,[z1,z2,z3,z4,z9,z921]),(0,[z27,z2,z103,z4,z5,z9]),(0,[z1,z2,z922,z4,z5,z9]),(0,[z1,z2,z4,z923,z5,z9]),(0,[z488,z1,z2,z4,z5,z252])],[(0,[z207,z97,z3,z4,z5,z9]),(0,[z392,z1,z223,z4,z5,z9]),(0,[z1,z164,z2,z4,z5,z716]),(0,[z85,z1,z2,z3,z517,z86]),(0,[z924,z2,z3,z4,z5,z9])],[(0,[z10,z265,z1,z5,z86,z9])],[(0,[z1,z2,z154,z4,z5,z9]),(0,[z199,z2,z60,z4,z5,z9]),(0,[z1,z59,z3,z4,z5,z774]),(0,[z1,z925,z2,z4,z5,z9])],[],[(0,[z10,z48,z64,z4,z5,z9]),(0,[z10,z1,z2,z214,z5,z9]),(0,[z10,z1,z4,z5,z134,z9]),(0,[z926,z2,z3,z4,z5,z9]),(1,[z1,z2,z4,z785,z9])],[(0,[z1,z2,z21,z4,z5,z142]),(0,[z59,z68,z3,z4,z5,z100]),(0,[z1,z2,z3,z4,z5,z751]),(0,[z927,z2,z3,z4,z5,z9])]],
   [[(0,[z10,z1,z2,z369,z5,z9]),(0,[z928,z1,z2,z4,z5,z9]),(0,[z1,z3,z4,z842,z5,z9]),(0,[z1,z31,z32,z21,z5,z9])],[(0,[z10,z207,z97,z4,z5,z9]),(0,[z1,z2,z3,z4,z929,z5]),(0,[z1,z2,z161,z4,z56,z9])],[(0,[z1,z2,z622,z21,z5,z9]),(0,[z1,z2,z21,z4,z715,z9])],[(0,[z930,z1,z2,z4,z5,z9]),(0,[z931,z1,z2,z3,z4,z9]),(0,[z136,z1,z2,z4,z785,z9]),(0,[z932,z2,z3,z4,z5,z9]),(0,[z1,z2,z4,z5,z9,z933])],[(0,[z68,z3,z4,z5,z9,z100]),(0,[z488,z2,z3,z4,z5,z262])],[(0,[z734,z97,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z750,z9]),(0,[z1,z2,z934,z4,z5,z9]),(0,[z1,z424,z138,z4,z5,z9])],[(0,[z1,z3,z4,z122,z227,z9]),(0,[z935,z2,z3,z4,z5,z9]),(0,[z1,z2,z936,z4,z5,z9]),(0,[z1,z2,z161,z246,z5,z9])],[(0,[z1,z2,z937,z4,z5,z9]),(1,[z2,z3,z4,z5,z814]),(0,[z1,z2,z60,z4,z5,z9]),(0,[z10,z1,z2,z5,z252,z9])]],
   [[(0,[z1,z2,z3,z4,z5,z938]),(0,[z10,z1,z2,z253,z5,z9]),(0,[z939,z1,z2,z4,z5,z9]),(0,[z1,z2,z21,z4,z730,z9]),(0,[z488,z1,z2,z21,z4,z5])],[(0,[z0,z2,z21,z4,z5,z6]),(0,[z1,z31,z3,z32,z5,z9]),(0,[z335,z1,z2,z4,z441,z9])],[(0,[z1,z2,z3,z4,z940,z9])],[(0,[z1,z2,z21,z4,z5,z517])],[(0,[z1,z941,z3,z4,z5,z9]),(0,[z1,z2,z4,z5,z107,z251])],[(0,[z68,z2,z3,z4,z5,z9]),(0,[z1,z942,z2,z4,z5,z9]),(0,[z1,z338,z138,z4,z5,z9]),(0,[z85,z1,z2,z21,z86,z9])],[(0,[z1,z2,z943,z4,z5,z9]),(0,[z944,z1,z2,z3,z4,z9]),(0,[z1,z945,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z784]),(0,[z319,z1,z2,z21,z5,z9])],[(0,[z27,z135,z2,z4,z5,z9]),(0,[z10,z1,z2,z235,z5,z9]),(0,[z1,z2,z3,z503,z86,z9])]],
   [[(0,[z1,z2,z3,z4,z5,z946]),(0,[z1,z2,z3,z4,z947,z9]),(0,[z1,z2,z4,z5,z9,z948]),(0,[z7,z1,z21,z4,z19,z9]),(0,[z10,z887,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z160,z9])],[(0,[z719,z1,z3,z4,z5,z9]),(0,[z1,z39,z2,z4,z236,z9])],[(0,[z10,z1,z2,z4,z5,z517]),(0,[z488,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z949,z9]),(0,[z1,z2,z950,z4,z5,z9]),(0,[z10,z136,z1,z2,z86,z9]),(0,[z1,z2,z3,z5,z63,z870])],[(0,[z257,z2,z3,z4,z109,z9]),(0,[z1,z2,z4,z951,z5,z9]),(0,[z10,z1,z2,z4,z952,z9]),(0,[z1,z2,z3,z5,z953,z9]),(0,[z265,z3,z4,z5,z262,z9])],[(0,[z1,z954,z3,z4,z5,z9]),(0,[z1,z955,z3,z4,z5,z9]),(0,[z1,z39,z2,z4,z252,z9]),(0,[z85,z1,z2,z252,z86,z9]),(1,[z1,z2,z3,z4,z777])],[(0,[z10,z1,z2,z15,z5,z9])],[(0,[z1,z2,z956,z4,z5,z9]),(0,[z516,z280,z2,z4,z5,z9]),(0,[z85,z1,z2,z3,z86,z9])]],
   [[(0,[z1,z2,z3,z5,z9,z957]),(0,[z1,z958,z2,z4,z5,z9])],[(0,[z2,z338,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z959,z9]),(0,[z10,z1,z2,z503,z5,z9]),(0,[z1,z2,z3,z4,z802,z9]),(0,[z1,z2,z21,z4,z759,z9])],[(0,[z1,z2,z960,z4,z5,z9]),(0,[z1,z2,z961,z4,z5,z9]),(0,[z962,z2,z3,z4,z5,z9]),(0,[z1,z2,z4,z5,z236,z9])],[(0,[z1,z2,z3,z4,z5,z963]),(0,[z1,z964,z3,z4,z5,z9]),(0,[z1,z2,z4,z5,z965,z9]),(0,[z199,z2,z21,z4,z5,z9]),(0,[z1,z2,z3,z4,z966,z9])],[(0,[z1,z2,z3,z4,z5,z967]),(0,[z1,z2,z62,z21,z169,z9])],[(0,[z968,z1,z2,z3,z5,z9]),(0,[z36,z2,z3,z4,z37,z9]),(0,[z1,z338,z3,z4,z5,z197])],[(0,[z1,z2,z4,z5,z252,z9]),(0,[z1,z2,z3,z4,z9,z777])],[(0,[z1,z2,z21,z4,z234,z9]),(0,[z87,z2,z3,z270,z35,z9]),(0,[z1,z2,z4,z5,z969,z9]),(0,[z1,z2,z4,z56,z57,z9]),(0,[z1,z2,z970,z4,z5,z9])]],
   [[(0,[z1,z971,z3,z4,z5,z9]),(0,[z257,z2,z3,z4,z234,z9]),(0,[z1,z2,z3,z4,z302,z9]),(0,[z29,z1,z21,z30,z5,z9]),(0,[z1,z972,z2,z4,z5,z9]),(0,[z1,z96,z2,z4,z5,z9])],[(0,[z1,z2,z3,z4,z973,z9]),(0,[z1,z2,z3,z4,z5,z774]),(0,[z1,z2,z4,z56,z236,z9]),(0,[z488,z1,z2,z3,z4,z80]),(0,[z1,z2,z3,z4,z182,z160])],[(0,[z10,z1,z2,z15,z441,z9]),(0,[z1,z2,z4,z974,z5,z9]),(0,[z10,z1,z2,z133,z5,z9])],[(0,[z1,z2,z3,z975,z5,z9]),(0,[z10,z118,z1,z2,z5,z9]),(0,[z488,z1,z2,z3,z4,z160]),(0,[z1,z2,z4,z5,z9,z976]),(0,[z1,z2,z3,z4,z182,z79])],[(0,[z1,z977,z2,z3,z4,z5]),(0,[z1,z2,z978,z4,z5,z9]),(0,[z10,z1,z2,z181,z5,z9]),(0,[z1,z2,z3,z5,z979,z9]),(0,[z1,z2,z3,z501,z40,z9]),(0,[z10,z1,z2,z15,z40,z9]),(0,[z1,z2,z3,z4,z5,z980])],[(0,[z1,z352,z2,z4,z5,z9]),(0,[z350,z1,z2,z21,z5,z9]),(0,[z1,z2,z981,z4,z5,z9]),(0,[z1,z2,z982,z4,z5,z9]),(0,[z1,z2,z3,z5,z9,z983]),(0,[z85,z1,z2,z3,z838,z9])],[(0,[z1,z424,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z984,z9]),(0,[z1,z2,z62,z3,z169,z9])],[(0,[z1,z2,z985,z4,z5,z9]),(0,[z10,z0,z2,z4,z5,z6]),(0,[z1,z129,z2,z4,z5,z9])]],
   [[(0,[z1,z2,z986,z4,z5,z9]),(0,[z1,z2,z987,z4,z5,z9]),(0,[z1,z2,z988,z4,z5,z9]),(0,[z10,z843,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z811,z9])],[(0,[z1,z989,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z990,z9]),(0,[z1,z991,z2,z4,z5,z9]),(0,[z10,z1,z2,z157,z5,z9]),(0,[z1,z2,z4,z785,z57,z9]),(0,[z1,z2,z3,z992,z5,z9])],[(0,[z1,z2,z3,z4,z5,z993])],[(0,[z1,z2,z3,z994,z5,z9]),(0,[z1,z995,z2,z3,z4,z5]),(0,[z88,z2,z3,z4,z109,z9]),(0,[z1,z996,z2,z3,z4,z5])],[(0,[z1,z3,z4,z5,z997,z9]),(0,[z2,z3,z4,z5,z517,z262])],[(0,[z1,z2,z3,z5,z998,z9]),(1,[z338,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z999,z9]),(0,[z1000,z2,z3,z4,z5,z9]),(0,[z1001,z1,z2,z4,z5,z9]),(0,[z1,z1002,z2,z4,z5,z9]),(0,[z1,z1003,z2,z4,z5,z9]),(0,[z42,z1,z2,z3,z5,z870])],[(0,[z1,z338,z3,z4,z5,z9]),(0,[z10,z265,z1,z4,z5,z9]),(0,[z401,z1,z2,z21,z5,z9]),(0,[z1,z2,z3,z4,z5,z870])],[(0,[z1,z2,z1004,z4,z5,z9]),(0,[z1,z2,z3,z4,z1005,z9]),(0,[z10,z1,z59,z4,z5,z100]),(1,[z1,z2,z752,z5,z9]),(0,[z1,z2,z3,z4,z1006,z9]),(0,[z1,z2,z3,z5,z870,z206])]],
   [[(0,[z48,z734,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z820,z9]),(0,[z1,z2,z1007,z4,z5,z9]),(0,[z1,z3,z4,z122,z720,z9]),(0,[z1,z2,z21,z70,z5,z63])],[(0,[z1,z2,z1008,z4,z5,z9]),(0,[z1,z1009,z3,z4,z5,z9]),(0,[z88,z2,z3,z4,z721,z9]),(0,[z2,z3,z4,z109,z721,z9]),(0,[z1,z1010,z2,z4,z5,z9]),(0,[z1,z2,z21,z5,z72,z9])],[(0,[z444,z97,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z1011]),(0,[z1,z2,z3,z4,z825,z9]),(0,[z136,z1,z2,z4,z169,z9]),(0,[z1,z2,z3,z4,z182,z777])],[(0,[z1,z2,z1012,z4,z5,z9]),(0,[z1,z3,z4,z5,z774,z100])],[(0,[z1,z2,z1013,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z1014]),(0,[z1,z3,z32,z842,z5,z9]),(0,[z1,z2,z246,z5,z57,z9])],[(0,[z430,z153,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z9,z1015]),(0,[z10,z1,z2,z37,z86,z9])],[(0,[z1016,z1,z2,z4,z5,z9])],[(0,[z10,z1,z2,z70,z5,z63]),(0,[z1,z2,z3,z5,z838,z9])]],
   [[(0,[z1,z2,z1017,z4,z5,z9]),(0,[z87,z2,z3,z253,z5,z9]),(0,[z1,z1018,z2,z4,z5,z9]),(0,[z10,z1,z2,z5,z72,z9]),(0,[z171,z1,z2,z21,z4,z80])],[(0,[z1,z2,z3,z4,z35,z9]),(0,[z1,z2,z3,z1019,z5,z9]),(0,[z1,z2,z3,z4,z834,z9]),(0,[z1,z2,z1020,z4,z5,z9])],[(0,[z1,z2,z3,z4,z777,z80])],[(0,[z1,z2,z138,z4,z5,z9]),(0,[z1,z3,z4,z5,z1021,z9]),(0,[z33,z2,z4,z315,z5,z9])],[(0,[z2,z3,z4,z5,z262,z9]),(0,[z1,z1022,z3,z4,z5,z9]),(0,[z1,z1023,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z1024,z9]),(0,[z1,z2,z21,z4,z818,z9])],[(0,[z1,z1025,z2,z4,z5,z9])],[(0,[z207,z411,z97,z4,z5,z9]),(0,[z1,z1026,z2,z4,z5,z9]),(0,[z1,z59,z21,z4,z5,z100]),(0,[z1,z2,z1027,z4,z5,z9])],[(0,[z29,z1,z3,z500,z5,z9]),(0,[z1,z2,z3,z4,z1028,z9]),(0,[z529,z1,z2,z4,z11,z9])]],
   [[],[(0,[z1,z1029,z3,z4,z5,z9])],[(0,[z1,z467,z2,z4,z5,z9]),(0,[z87,z2,z3,z270,z5,z9]),(0,[z171,z1,z2,z3,z4,z80])],[(0,[z1,z1030,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z1031,z9]),(0,[z2,z3,z4,z109,z533,z9]),(0,[z1,z482,z3,z4,z5,z105]),(0,[z1,z2,z3,z4,z952,z9]),(0,[z1,z2,z3,z4,z227,z9]),(0,[z42,z10,z1,z2,z5,z206]),(0,[z1,z39,z2,z4,z56,z9])],[(0,[z1032,z1,z2,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z1033]),(0,[z1,z3,z4,z5,z720,z9]),(0,[z1034,z1,z2,z4,z5,z9]),(0,[z171,z1,z2,z3,z4,z160])],[(0,[z1,z2,z3,z4,z5,z284]),(0,[z23,z467,z2,z24,z5,z9]),(0,[z1,z2,z1035,z4,z5,z9]),(0,[z1,z2,z3,z4,z1036,z9])],[(0,[z2,z97,z3,z4,z5,z142]),(0,[z747,z2,z103,z4,z5,z9]),(0,[z1,z1037,z3,z4,z5,z9]),(0,[z1038,z1,z3,z4,z5,z9]),(0,[z1,z2,z4,z5,z252,z517])],[(0,[z719,z1,z2,z4,z5,z9]),(0,[z10,z1,z2,z547,z5,z9]),(0,[z82,z1,z12,z4,z5,z9]),(0,[z2,z3,z4,z5,z1039,z9]),(0,[z1,z39,z2,z202,z72,z9])]],
   [[(0,[z1040,z1,z2,z4,z5,z9]),(0,[z10,z68,z2,z4,z5,z9]),(0,[z1,z39,z2,z246,z5,z9])],[(0,[z10,z1,z2,z4,z5,z142]),(0,[z1,z2,z1041,z4,z5,z9]),(0,[z1,z2,z3,z1042,z5,z9]),(0,[z1,z2,z4,z202,z169,z9])],[(0,[z1043,z1,z2,z3,z5,z9]),(0,[z1,z1044,z2,z4,z5,z9]),(0,[z1,z3,z4,z720,z19,z9])],[(0,[z0,z352,z2,z4,z5,z6]),(0,[z212,z1,z31,z32,z5,z9]),(1,[z68,z3,z4,z5,z100]),(0,[z10,z257,z2,z4,z5,z9])],[(0,[z1,z3,z4,z5,z134,z9]),(0,[z1,z2,z1045,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z1046])],[(0,[z1,z2,z1047,z4,z5,z9]),(0,[z1,z2,z1048,z3,z5,z9]),(0,[z36,z2,z3,z4,z721,z9]),(0,[z10,z1,z2,z5,z255,z9]),(0,[z10,z1,z2,z19,z86,z9]),(0,[z1,z39,z2,z4,z441,z9])],[(0,[z1,z2,z3,z4,z1049,z9]),(0,[z1,z2,z21,z4,z846,z9]),(0,[z136,z1,z2,z3,z72,z9])],[(0,[z1,z2,z4,z5,z9,z1050]),(0,[z1,z164,z2,z4,z5,z244]),(0,[z1,z2,z3,z4,z180,z9])]],
   [[(0,[z10,z1,z2,z260,z5,z9]),(0,[z1,z2,z3,z4,z9,z1051]),(0,[z1,z104,z3,z4,z5,z105])],[(0,[z199,z2,z3,z4,z5,z9]),(0,[z1,z2,z1052,z4,z5,z9]),(0,[z10,z1,z2,z86,z9,z80]),(0,[z1,z848,z3,z4,z5,z9])],[(0,[z82,z561,z1,z4,z5,z9])],[(0,[z1,z2,z373,z4,z5,z9]),(0,[z10,z1,z2,z15,z11,z9]),(0,[z10,z1,z1053,z4,z5,z9]),(0,[z1,z2,z21,z5,z9,z448]),(0,[z1,z2,z3,z1054,z5,z9])],[(0,[z1,z2,z3,z1055,z5,z9]),(0,[z914,z2,z3,z4,z5,z9]),(0,[z10,z1,z31,z32,z5,z9]),(0,[z1,z2,z21,z4,z857,z9])],[(0,[z207,z734,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z1056]),(0,[z1,z2,z3,z4,z1057,z9]),(0,[z1,z2,z4,z5,z9,z1058]),(0,[z1059,z2,z3,z4,z5,z9])],[(0,[z1060,z1,z2,z3,z4,z9]),(0,[z488,z265,z1,z3,z4,z5])],[(0,[z87,z593,z2,z270,z5,z9]),(0,[z10,z29,z1,z30,z5,z9])]],
   [[],[(0,[z207,z97,z3,z4,z5,z142]),(0,[z1,z2,z3,z1061,z5,z9]),(0,[z68,z61,z2,z4,z5,z9]),(0,[z1,z2,z1062,z4,z5,z9]),(0,[z1,z651,z2,z4,z5,z9]),(0,[z1,z106,z2,z4,z5,z716]),(0,[z265,z1,z3,z4,z5,z517])],[(0,[z1,z2,z1063,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z905]),(0,[z167,z747,z2,z4,z5,z9]),(0,[z1,z3,z4,z5,z105,z774]),(0,[z10,z1,z2,z91,z5,z9])],[(0,[z1,z2,z1064,z4,z5,z9]),(0,[z10,z1,z2,z4,z5,z856]),(0,[z10,z257,z2,z5,z86,z9]),(0,[z1,z106,z2,z4,z5,z446]),(0,[z1,z2,z62,z5,z252,z9]),(0,[z1,z2,z3,z1065,z5,z9]),(0,[z85,z265,z1,z3,z86,z9])],[(0,[z1,z2,z3,z4,z5,z9]),(0,[z1,z2,z1066,z4,z5,z9]),(0,[z10,z1,z2,z437,z5,z9]),(0,[z1,z2,z4,z5,z43,z69]),(0,[z1,z2,z21,z5,z9,z471])],[(0,[z97,z3,z4,z5,z6,z100]),(0,[z1,z2,z3,z1067,z5,z9]),(0,[z1,z2,z21,z473,z5,z9]),(0,[z29,z1,z3,z30,z302,z9]),(0,[z1,z2,z4,z202,z785,z9]),(0,[z488,z308,z1,z2,z4,z5]),(0,[z1,z2,z3,z15,z838,z9])],[(0,[z1,z1068,z2,z4,z5,z9]),(0,[z1069,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z9,z1070]),(0,[z1,z2,z3,z4,z56,z9])],[(0,[z23,z2,z3,z24,z5,z9]),(0,[z1,z2,z1071,z4,z5,z9])]],
   [[(0,[z38,z2,z21,z4,z5,z197]),(0,[z1,z3,z32,z5,z334,z9]),(0,[z1,z1072,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z9,z1073]),(0,[z10,z1,z2,z4,z757,z9]),(0,[z1,z2,z3,z4,z5,z1074]),(0,[z1,z2,z4,z5,z9,z1075])],[(0,[z87,z10,z2,z270,z5,z9]),(0,[z0,z2,z138,z4,z5,z6])],[(0,[z10,z1,z2,z466,z5,z9]),(0,[z1,z1076,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z814]),(0,[z1,z2,z3,z1077,z5,z9]),(0,[z1,z59,z60,z4,z5,z100]),(0,[z219,z1,z4,z150,z5,z9]),(0,[z85,z308,z1,z2,z86,z9])],[(0,[z1078,z1,z2,z4,z5,z9]),(0,[z1,z2,z1079,z4,z5,z9]),(0,[z1,z2,z3,z246,z5,z9]),(0,[z1,z2,z3,z40,z838,z9])],[(0,[z1,z783,z3,z4,z5,z9]),(0,[z342,z135,z2,z4,z5,z9]),(0,[z3,z4,z5,z134,z262,z9])],[(0,[z1,z2,z4,z1080,z5,z9]),(0,[z1,z2,z3,z4,z1081,z9])],[(0,[z87,z2,z3,z738,z5,z9]),(0,[z1082,z1,z2,z3,z4,z9]),(0,[z265,z308,z1,z4,z5,z9])],[(0,[z1,z104,z3,z4,z5,z99]),(0,[z1083,z2,z3,z4,z5,z9])]],
   [[(0,[z1,z527,z54,z4,z5,z9]),(0,[z1,z1084,z2,z4,z5,z9]),(0,[z10,z1,z8,z4,z122,z9]),(0,[z1085,z1,z2,z4,z5,z9]),(0,[z488,z1,z3,z4,z5,z134]),(0,[z488,z1,z2,z3,z4,z182])],[(0,[z1,z2,z3,z4,z1086,z9]),(0,[z10,z1,z2,z4,z234,z9]),(0,[z1,z126,z3,z4,z5,z100]),(0,[z1,z1053,z3,z4,z5,z9]),(0,[z1,z651,z2,z5,z86,z9])],[(1,[z747,z2,z4,z5,z9]),(0,[z1,z424,z352,z4,z5,z9]),(0,[z265,z1,z3,z4,z122,z9]),(0,[z10,z837,z2,z4,z5,z9]),(0,[z529,z1,z2,z3,z86,z9]),(0,[z1,z2,z4,z5,z107,z716])],[(0,[z10,z88,z2,z4,z109,z9]),(0,[z1087,z2,z3,z4,z5,z9]),(0,[z257,z2,z21,z4,z5,z9]),(0,[z257,z265,z3,z4,z5,z9])],[],[(0,[z10,z1,z2,z679,z5,z9]),(0,[z1,z1088,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z720,z9]),(0,[z1,z2,z21,z4,z169,z9]),(0,[z1,z96,z2,z70,z5,z63])],[(0,[z747,z2,z3,z4,z5,z9]),(0,[z29,z1,z129,z30,z5,z9]),(0,[z10,z1,z2,z4,z888,z9]),(0,[z10,z1,z2,z390,z5,z9]),(0,[z840,z2,z3,z4,z5,z9])],[(0,[z280,z153,z2,z4,z5,z9]),(0,[z10,z1,z2,z5,z334,z9]),(0,[z1,z2,z21,z752,z5,z9])]],
   [[(0,[z1,z1089,z2,z4,z5,z9]),(0,[z10,z7,z1,z4,z19,z9])],[(0,[z207,z97,z208,z4,z5,z9]),(0,[z1,z593,z2,z4,z5,z9]),(0,[z1,z1090,z2,z4,z5,z9]),(0,[z0,z2,z3,z4,z5,z814]),(0,[z1,z2,z246,z21,z5,z9]),(0,[z1091,z2,z3,z4,z5,z9])],[(0,[z1,z411,z2,z4,z5,z284]),(0,[z1,z2,z1092,z4,z5,z9]),(0,[z1,z2,z3,z842,z5,z9]),(0,[z1,z8,z21,z4,z122,z9]),(0,[z10,z1,z2,z513,z5,z9]),(0,[z2,z3,z4,z5,z9,z1093])],[(0,[z1,z2,z4,z5,z9,z1094])],[(0,[z10,z1,z2,z109,z86,z9]),(0,[z1,z3,z4,z5,z1095,z9]),(0,[z10,z1,z2,z4,z169,z9]),(0,[z1,z3,z4,z5,z134,z517])],[(0,[z1,z1096,z3,z4,z5,z9]),(0,[z1,z2,z289,z4,z5,z9]),(0,[z1,z518,z2,z4,z5,z69]),(1,[z1,z3,z4,z5,z774])],[(0,[z1,z2,z3,z4,z5,z1097]),(0,[z565,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z4,z797,z9]),(0,[z10,z488,z1,z2,z5,z86]),(0,[z1,z804,z3,z4,z5,z9]),(0,[z10,z1,z2,z752,z5,z9])],[(0,[z1,z853,z3,z4,z5,z9]),(0,[z10,z1,z2,z182,z86,z9])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 537) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 537).take 533) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1070).take 90) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1160)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [537, 533, 90] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 128).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 128).take 128).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [128, 128] = true :=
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

end PEqualNP.Outside.L_meta_86345

theorem PEqualNP.Outside.L_meta_86345 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372904 * 2 ^ 32 + 4007714816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372904 * 2 ^ 32 + 4007714816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_86345.solve