import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_89870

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
  Nat.testBit (3941132480 * 2 ^ 32 + 3934816384) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x030ec3bc0335ada0#64 ++ 0x40061d8778066b5b#64 ++ 0x9f1fc7fc07fffff5#64 ++ 0xff3e3f8ff80fffff#64 : BitVec 256),
   (0x28615855b88ad690#64 ++ 0x0a50c2b0ab7115ad#64 ++ 0xe8e1f87ff88fffbe#64 ++ 0x7fd1c3f0fff11fff#64 : BitVec 256),
   (0xd0b62d8adf0c6309#64 ++ 0x05a16c5b15be18c6#64 ++ 0xf0fe3f8fff0c63df#64 ++ 0x5fe1fc7f1ffe18c7#64 : BitVec 256),
   (0x7d003ee06dd07804#64 ++ 0x26fa007dc0dba0f0#64 ++ 0x7f003ff07ff07c67#64 ++ 0xaefe007fe0ffe0f8#64 : BitVec 256),
   (0xfefb800076ef0003#64 ++ 0x19fdf70000edde00#64 ++ 0xffffc0007fff8007#64 ++ 0xcbffff8000ffff00#64 : BitVec 256),
   (0xffddf77f00000000#64 ++ 0xf1ffbbeefe000000#64 ++ 0xffffffff80000078#64 ++ 0x0dffffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [14, 11]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00220880df0c6309 0x0400441101be18c6 0x000000007f0c6387 0x5200000000fe18c7

def z1 : W := mkw 0x030ec3bc0335ada0 0x40061d8778066b5b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z2 : W := mkw 0x28615855b88ad690 0x0a50c2b0ab7115ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z3 : W := mkw 0x7c003c406cc05004 0x26f8007880d980a0 0x6000380078000002 0x00c0007000f00000

def z4 : W := mkw 0x7d003ee06dd07804 0x26fa007dc0dba0f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z5 : W := mkw 0xd0b62d8adf0c6309 0x05a16c5b15be18c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z6 : W := mkw 0xfefb800076ef0003 0x19fdf70000edde00 0xffffc0007fff8007 0xcbffff8000ffff00

def z7 : W := mkw 0xd0b02c02dc084209 0x05a1605805b81084 0x60e03803f800000a 0x00c1c07007f00000

def z8 : W := mkw 0x7d0036e001102800 0x20fa006dc0022050 0x7f003ff007f07c65 0xaefe007fe00fe0f8

def z9 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0xffffffff80000078 0x0dffffffff000000

def z10 : W := mkw 0x000200800335ada0 0x0000040100066b5b 0x0000000007ffff85 0xf2000000000fffff

def z11 : W := mkw 0xfcd1344300000000 0xb1f9a26886000000 0x60e0380380000008 0x00c1c07007000000

def z12 : W := mkw 0xfffdf77f308a0000 0xf9fffbeefe611400 0xfffffffff88f807e 0x4ffffffffff11f00

def z13 : W := mkw 0xfcb03c42fcc8520d 0x27f9607885f990a4 0x60e03803f800000a 0x00c1c07007f00000

def z14 : W := mkw 0x7d223ee0ffdc7b0d 0x26fa447dc1ffb8f6 0x7f003ff07ffc7fe7 0xfefe007fe0fff8ff

def z15 : W := mkw 0x0104777f00000000 0xe00208eefe000000 0x00003fff80000078 0x0400007fff000000

def z16 : W := mkw 0x030cc33c00000000 0x4006198678000000 0x9f1fc7fc00000070 0x0d3e3f8ff8000000

def z17 : W := mkw 0xffdff7ff0335ada0 0xf1ffbfeffe066b5b 0xffffffff87fffffd 0xffffffffff0fffff

def z18 : W := mkw 0x030e83a803352920 0x40061d0750066a52 0x971e078c077c63d5 0xdf2e3c0f180ef8c7

def z19 : W := mkw 0xfcf3000076ef0003 0x19f9e60000edde00 0x60e000007fff8007 0xc2c1c00000ffff00

def z20 : W := mkw 0x010477ff0110ada0 0xe00208effe02215b 0x00003fff80007ff8 0x3400007fff0000ff

def z21 : W := mkw 0x022a800076ef0003 0x0804550000edde00 0x9f1fc0007fff8007 0xcb3e3f8000ffff00

def z22 : W := mkw 0x7d617ef5fddafe94 0x2efac2fdebfbb5fd 0xffe1ffffffffffff 0xffffc3ffffffffff

def z23 : W := mkw 0x01003ee009107804 0x2602007dc01220f0 0x00003ff000007c60 0x2400007fe00000f8

def z24 : W := mkw 0x82fb8000122f0003 0x1905f70000245e00 0x80ffc000000f8000 0x4101ff8000001f00

def z25 : W := mkw 0xfeffa50a76ef0003 0x19fdff4a14edde00 0xffffff8fffff805f 0xcfffffff1fffff00

def z26 : W := mkw 0x01043fea89107b0c 0x2602087fd51220f6 0x00003fff80007ff8 0x3400007fff0000ff

def z27 : W := mkw 0x0022000076ef0003 0x0800440000edde00 0x000000007fff8007 0xc200000000ffff00

def z28 : W := mkw 0xd094250a00000000 0x01a1284a14000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z29 : W := mkw 0xffffffffdf0c6309 0xf5ffffffffbe18c6 0xffffffffff0c63ff 0x5ffffffffffe18c7

def z30 : W := mkw 0x002609889b0c6300 0x00004c13113618c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z31 : W := mkw 0x2e49800020e30002 0x185c93000041c600 0x0f01c00000f38000 0x801e03800001e700

def z32 : W := mkw 0x2b6fdbfdbbbfffb0 0x4a56dfb7fb777fff 0xffffffffffffffff 0xffffffffffffffff

def z33 : W := mkw 0x00042d8a89006308 0x0400085b151200c6 0x00003f8f800063d8 0x1400007f1f0000c7

def z34 : W := mkw 0x020a800002250000 0x0004150000044a00 0x9f1fc00007ff8005 0xcb3e3f80000fff00

def z35 : W := mkw 0x2800000020800000 0x0050000000410000 0x6800000078800006 0x0ad0000000f10000

def z36 : W := mkw 0xffffa72a76ef0003 0xf9ffff4e54edde00 0xffffc7807fff8047 0xcbffff8f00ffff00

def z37 : W := mkw 0x030e83a803352920 0x40061d0750066a52 0x171e078007700041 0x802e3c0f000ee000

def z38 : W := mkw 0x7c617c55fccad694 0x2ef8c2f8abf995ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z39 : W := mkw 0x2f49d27500000000 0xf05e93a4ea000000 0x0f01c07000000020 0x001e0380e0000000

def z40 : W := mkw 0x2a6b800032af0000 0x0854d70000655e00 0xffffc0007fff8007 0xcbffff8000ffff00

def z41 : W := mkw 0xffddff7f6cc05004 0xf7ffbbfefed980a0 0xfffffffff800007a 0x0dfffffffff00000

def z42 : W := mkw 0x0006018803042100 0x00000c0310060842 0x901e078c070c63d5 0x5f203c0f180e18c7

def z43 : W := mkw 0xd3beefbedf3defa9 0x45a77ddf7dbe7bdf 0xffffffffffffffff 0xffffffffffffffff

def z44 : W := mkw 0x2d00126020d01804 0x225a0024c041a030 0x0f00007000f01c20 0xa01e0000e001e038

def z45 : W := mkw 0x7d003ee04d006000 0x24fa007dc09a00c0 0x7f003ff07f006067 0x0efe007fe0fe00c0

def z46 : W := mkw 0x0000080088004200 0x0000001001100084 0x0000380f80006398 0x140000701f0000c7

def z47 : W := mkw 0xf8f77ddfff8ef799 0x0ff1eefbbfff1def 0xf8ffffffff8fffff 0x7ff1ffffffff1fff

def z48 : W := mkw 0x00200000308a0000 0x0800400000611400 0x00000000788f8006 0x4200000000f11f00

def z49 : W := mkw 0xf8f77ddfdf0c6309 0x05f1eefbbfbe18c6 0xf8ffffffff0c63ff 0x5ff1fffffffe18c7

def z50 : W := mkw 0xfd943fea6dd07804 0x27fb287fd4dba0f0 0xfffe3ffffff07c7f 0xaffffc7fffffe0f8

def z51 : W := mkw 0xfed9800000000000 0x11fdb30000000000 0xffffc00000000000 0x09ffff8000000000

def z52 : W := mkw 0xffffffffbbbfffb0 0xfbffffffff777fff 0xffffffffffffffff 0xffffffffffffffff

def z53 : W := mkw 0x010002a001102800 0x0002000540022050 0x1f0007f007f07c65 0xae3e000fe00fe0f8

def z54 : W := mkw 0x2800184028805000 0x02500030805100a0 0x6800387078807c26 0x2ed00070e0f100f8

def z55 : W := mkw 0x01047ffc0910fda4 0x660208fff81221fb 0x00003ffc00007ff0 0x3400007ff80000ff

def z56 : W := mkw 0x7f0abee06ff57804 0x26fe157dc0dfeaf0 0xff1ffff07ffffc67 0xeffe3fffe0fffff8

def z57 : W := mkw 0xfefbd855feefd693 0x1bfdf7b0abfddfad 0xfffff87fffffffbf 0xfffffff0ffffffff

def z58 : W := mkw 0xff9cbfea6dd07804 0xf7ff397fd4dba0f0 0x7f1e3ff07ff07c67 0xaefe3c7fe0ffe0f8

def z59 : W := mkw 0x030cc33c00318ca0 0x4006198678006319 0x9f1fc7fc00f39c70 0xad3e3f8ff801e738

def z60 : W := mkw 0xfcd5354b00000000 0xb1f9aa6a96000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z61 : W := mkw 0xffddf77f20d01804 0xf3ffbbeefe41a030 0xffffffff80f01c78 0xadffffffff01e038

def z62 : W := mkw 0x82ddc11f00000000 0xd105bb823e000000 0x80ffc00f80000018 0x0101ff801f000000

def z63 : W := mkw 0xfeffad8affef630b 0x1dfdff5b15ffdec6 0xffffff8fffffe3df 0xdfffffff1fffffc7

def z64 : W := mkw 0x030ac2b40335ada0 0x4006158568066b5b 0x0f01c07007ffffa5 0xf21e0380e00fffff

def z65 : W := mkw 0x2f49c23420f38ca2 0x585e93846841e719 0x0f01c07000f39c20 0xa01e0380e001e738

def z66 : W := mkw 0x28610000308a0000 0x0850c20000611400 0xe8e1c000788f8006 0x4bd1c38000f11f00

def z67 : W := mkw 0x0104272a00000000 0xe002084e54000000 0x0000078000000040 0x0000000f00000000

def z68 : W := mkw 0x2945777f00000000 0xe0528aeefe000000 0xe8e1ffff80000078 0x0dd1c3ffff000000

def z69 : W := mkw 0xfdb23ee07fdc7805 0x27fb647dc0ffb8f0 0xfffe3ff07ffc7c67 0xeffffc7fe0fff8f8

def z70 : W := mkw 0x7d00366020d01804 0x22fa006cc041a030 0x7f003ff000f01c60 0xacfe007fe001e038

def z71 : W := mkw 0x2b49d27520b39cb0 0x4a5693a4ea416739 0x0f01c07000f39c20 0xa01e0380e001e738

def z72 : W := mkw 0xfeff810af6ef030b 0x19fdff0215edde06 0xffffc00fffff839f 0xdbffff801fffff07

def z73 : W := mkw 0x00220880df3defa9 0x0400441101be7bdf 0x000000007fffff87 0xf200000000ffffff

def z74 : W := mkw 0xfdd5777f00000000 0xf1fbaaeefe000000 0x60e03fff80000078 0x04c1c07fff000000

def z75 : W := mkw 0x7d0036e065d03804 0x26fa006dc0cba070 0x1f0007f007f01c61 0xa03e000fe00fe038

def z76 : W := mkw 0xd092000046040001 0x01a12400008c0800 0x101e000007000001 0x00203c00000e0000

def z77 : W := mkw 0xfffff77f76ef0003 0xf9ffffeefeedde00 0xffffffffffff807f 0xcfffffffffffff00

def z78 : W := mkw 0x0000000000318ca0 0x0000000000006319 0x0000000000f39c00 0xa00000000001e738

def z79 : W := mkw 0x2841505500000000 0x005082a0aa000000 0xe8e1f87f80000038 0x0dd1c3f0ff000000

def z80 : W := mkw 0x01007ef58910fe94 0x260200fdeb1221fd 0x00003fff80007ff8 0x3400007fff0000ff

def z81 : W := mkw 0x2841505520829490 0x0a5082a0aa410529 0x0801c07000839c20 0x20100380e0010738

def z82 : W := mkw 0x28611841b88a5210 0x0a50c230837114a4 0x60e03803f800000a 0x00c1c07007f00000

def z83 : W := mkw 0x7c613c41fcca5214 0x2ef8c27883f994a4 0x60e03803f800000a 0x00c1c07007f00000

def z84 : W := mkw 0xf8d5755f00000000 0x01f1aaeabe000000 0xf8ffffff80000078 0x0df1ffffff000000

def z85 : W := mkw 0x0000000064c00000 0x0000000000c98000 0x000000007ff00007 0x8200000000ffe000

def z86 : W := mkw 0x8094010a00000000 0x0101280214000000 0x80fe000f80000018 0x0101fc001f000000

def z87 : W := mkw 0xd0b62d8adf0c6309 0x05a16c5b15be18c6 0x70fe3f83ff00004b 0x00e1fc7f07fe0000

def z88 : W := mkw 0xfffdff7fb88ad690 0xfbfffbfeff7115ad 0xfffffffff88ffffe 0x7ffffffffff11fff

def z89 : W := mkw 0xd0b02c82dd086209 0x05a1605905ba10c4 0x70e03f83ff00604f 0x0ee1c07f07fe00c0

def z90 : W := mkw 0x0020080098084200 0x0000401001301084 0xe0e0380ff80c639e 0x5fc1c0701ff018c7

def z91 : W := mkw 0xfefb808077ffada3 0x19fdf70100efff5b 0xffffc0007fffff87 0xfbffff8000ffffff

def z92 : W := mkw 0xffddf77f20829490 0xfbffbbeefe410529 0xffffffff80839c78 0x2dffffffff010738

def z93 : W := mkw 0xffd9b66000000000 0x31ffb36cc0000000 0xfffffff000000060 0x0dffffffe0000000

def z94 : W := mkw 0x0308c23400318ca0 0x4006118468006319 0x0f01c07000f39c20 0xa01e0380e001e738

def z95 : W := mkw 0x000058558800d690 0x020000b0ab1001ad 0x0000387f80007fb8 0x34000070ff0000ff

def z96 : W := mkw 0xffffffffff8ef799 0xffffffffffff1def 0xffffffffff8fffff 0x7fffffffffff1fff

def z97 : W := mkw 0x00200800b88ad690 0x0a004010017115ad 0x00000000788fff86 0x7200000000f11fff

def z98 : W := mkw 0xd79ca72a00000000 0xf1af394e54000000 0x171e078000000040 0x002e3c0f00000000

def z99 : W := mkw 0x000008806dd07804 0x0600001100dba0f0 0x000000007ff07c07 0xa200000000ffe0f8

def z100 : W := mkw 0x7d00366000000000 0x20fa006cc0000000 0x7f003ff000000060 0x0cfe007fe0000000

def z101 : W := mkw 0x80b6090a9a0c4309 0x01016c1215341886 0xe0fe380ff80c639e 0x5fc1fc701ff018c7

def z102 : W := mkw 0xd0b67ddfdf0cf799 0x07a16cfbbfbe19ef 0xf0fe3fffff0c7fff 0x7fe1fc7ffffe18ff

def z103 : W := mkw 0xffddffff6dd07804 0xf7ffbbfffedba0f0 0xfffffffffff07c7f 0xafffffffffffe0f8

def z104 : W := mkw 0x5400240044400004 0x24a8004800888000 0x0000000000000000 0x0000000000000000

def z105 : W := mkw 0xffddc33c00000000 0x51ffbb8678000000 0xffffc7fc00000070 0x0dffff8ff8000000

def z106 : W := mkw 0x2e69800030eb0002 0x185cd3000061d600 0xefe1c00078ff8006 0xcbdfc38000f1ff00

def z107 : W := mkw 0xd0b42d0a98084200 0x01a1685a15301084 0xf0fe3f8ff80c63de 0x5fe1fc7f1ff018c7

def z108 : W := mkw 0xd0b20000560c0001 0x01a1640000ac1800 0xf0fe00007f0c0007 0x4be1fc0000fe1800

def z109 : W := mkw 0xffddf77f00008480 0xf1ffbbeefe000109 0xffffffff808ffffc 0x7fffffffff011fff

def z110 : W := mkw 0x2f49d27520829490 0xfa5e93a4ea410529 0x0f01c07000839c20 0x201e0380e0010738

def z111 : W := mkw 0xffddf7ff01102800 0xf1ffbbeffe022050 0xffffffff87f07c7d 0xafffffffff0fe0f8

def z112 : W := mkw 0x2c00104020c01004 0x2258002080418020 0x0000000000000000 0x0000000000000000

def z113 : W := mkw 0xffffc3bc77ffada3 0x59ffff8778efff5b 0xffffc7fc7ffffff7 0xffffff8ff8ffffff

def z114 : W := mkw 0x020ec11c022585a0 0x40041d8238044b0b 0x801fc00c000f8390 0x51003f8018001f07

def z115 : W := mkw 0x00610000100a0000 0x0800c20000201400 0x80e1c000000f8000 0x4101c38000001f00

def z116 : W := mkw 0x50002c804d006000 0x04a00059009a00c0 0x70003f807f006047 0x0ee0007f00fe00c0

def z117 : W := mkw 0xfdb63feaffdc7b0d 0x27fb6c7fd5ffb8f6 0xfffe3ffffffc7fff 0xfffffc7ffffff8ff

def z118 : W := mkw 0x7c002c806dc06000 0x04f8005900db80c0 0x7f003f807ff06047 0x8efe007f00ffe0c0

def z119 : W := mkw 0x01045bfd8910ffb0 0x420208b7fb1221ff 0x00003fff80007ff8 0x3400007fff0000ff

def z120 : W := mkw 0x2841505500000000 0x005082a0aa000000 0x0801c07000000020 0x00100380e0000000

def z121 : W := mkw 0xd79ec3bc4775ada3 0x51af3d87788eeb5b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z122 : W := mkw 0xfffffffc7ffffda7 0x7ffffffff8fffffb 0xfffffffc7ffffff7 0xfffffffff8ffffff

def z123 : W := mkw 0xfffbc23476ff8ca3 0x59fff78468edff19 0xffffc0707fff9c27 0xebffff80e0ffff38

def z124 : W := mkw 0x7d0036e045502804 0x24fa006dc08aa050 0x7f003ff007700061 0x8cfe007fe00ee000

def z125 : W := mkw 0x7c00344000000000 0x20f8006880000000 0x6000380000000000 0x00c0007000000000

def z126 : W := mkw 0x286358d5ff8ef799 0x0e50c6b1abff1def 0xe8e1f87fff8fffbf 0x7fd1c3f0ffff1fff

def z127 : W := mkw 0x280058542880d480 0x025000b0a85101a9 0xe801f87c788fffb6 0x7fd003f0f8f11fff

def z128 : W := mkw 0x7d0002a065d02800 0x00fa000540cba050 0x7f0007f07ff07c67 0xaefe000fe0ffe0f8

def z129 : W := mkw 0xfefbb44376ef0003 0xb9fdf76886edde00 0xfffff803ffff800f 0xcbfffff007ffff00

def z130 : W := mkw 0xf8f13c43fc8a5219 0x0ff1e27887f914a4 0x60e03803f800000a 0x00c1c07007f00000

def z131 : W := mkw 0x0100423400108ca0 0x4002008468002119 0x0000007000001c20 0x20000000e0000038

def z132 : W := mkw 0xfcf73dcbdf0c6309 0xb5f9ee7b97be18c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z133 : W := mkw 0x00614815980ac690 0x0800c2902b30158d 0xe0e1f80ff80fe39e 0x5fc1c3f01ff01fc7

def z134 : W := mkw 0x28615055900a8690 0x0850c2a0ab20150d 0xe8e1f87f800f83b8 0x5dd1c3f0ff001f07

def z135 : W := mkw 0xaafdd95fb88ad690 0xdb55fbb2bf7115ad 0xe8fff87ff88fffbe 0x7fd1fff0fff11fff

def z136 : W := mkw 0x50042d8acd006308 0x04a0085b159a00c6 0x70003f8fff0063df 0x1ee0007f1ffe00c7

def z137 : W := mkw 0x0020080098084200 0x0000401001301084 0x00000000780c6386 0x5200000000f018c7

def z138 : W := mkw 0x000058558800d690 0x020000b0ab1001ad 0x8801f87f808fffbc 0x7f1003f0ff011fff

def z139 : W := mkw 0x2f69da75b88ad690 0xfa5ed3b4eb7115ad 0xefe1f87ff88fffbe 0x7fdfc3f0fff11fff

def z140 : W := mkw 0x2800184028805000 0x02500030805100a0 0x6000380078000002 0x00c0007000f00000

def z141 : W := mkw 0x7d0026a065d02804 0x24fa004d40cba050 0x7f0007807ff00047 0x8afe000f00ffe000

def z142 : W := mkw 0x020a800002250000 0x0004150000044a00 0x801fc000000f8000 0x41003f8000001f00

def z143 : W := mkw 0x2e4b800022e70002 0x185c97000045ce00 0x9f1fc00007ff8005 0xcb3e3f80000fff00

def z144 : W := mkw 0x28615055b08a9690 0x0a50c2a0ab61152d 0x88e1c07f808f9fb8 0x7111c380ff011f3f

def z145 : W := mkw 0x80b20000120c0001 0x0101640000241800 0x80fe0000000c0000 0x4101fc0000001800

def z146 : W := mkw 0xd194777f00000000 0xe1a328eefe000000 0xf0fe3fff80000078 0x0de1fc7fff000000

def z147 : W := mkw 0x0004250a00000000 0x0000084a14000000 0x00003f8f80000058 0x0400007f1f000000

def z148 : W := mkw 0x82ffc11f920c0309 0xd105ff823f241806 0x80ffc00f800c0398 0x5101ff801f001807

def z149 : W := mkw 0x030cc33c00008480 0x4006198678000109 0x9f1fc7fc008ffff4 0x7f3e3f8ff8011fff

def z150 : W := mkw 0x29617ef5b99afe94 0x2e52c2fdeb7335fd 0xe8e1fffff88ffffe 0x7fd1c3fffff11fff

def z151 : W := mkw 0xd0b6010ad60c0309 0x01a16c0215ac1806 0xf0fe000fff0c039f 0x5be1fc001ffe1807

def z152 : W := mkw 0x00262d8adf0c6309 0x04004c5b15be18c6 0x00003f8fff0c63df 0x5600007f1ffe18c7

def z153 : W := mkw 0x00003c4008005004 0x26000078801000a0 0x0000380000000000 0x0000007000000000

def z154 : W := mkw 0x030edbfd8b35ffb0 0x42061db7fb166bff 0x9f1fffff87fffffd 0xff3e3fffff0fffff

def z155 : W := mkw 0xafddd37f00000000 0xf15fbba6fe000000 0x8fffc07f80000038 0x011fff80ff000000

def z156 : W := mkw 0x284158552882d490 0x0a5082b0aa5105a9 0x6801f8707883fc26 0x2ed003f0e0f107f8

def z157 : W := mkw 0x28615855b88ad690 0x0a50c2b0ab7115ad 0x0801c070788fffa6 0x72100380e0f11fff

def z158 : W := mkw 0x010443bc0110ada0 0x400208877802215b 0x000007fc00007ff0 0x3400000ff80000ff

def z159 : W := mkw 0x7c00000064c00000 0x00f8000000c98000 0x7f0000007ff00007 0x8afe000000ffe000

def z160 : W := mkw 0x00614015900a8690 0x0800c2802b20150d 0x80e1c00f800f8398 0x5101c3801f001f07

def z161 : W := mkw 0x550026a045502804 0x24aa004d408aa050 0x1700078007700041 0x802e000f000ee000

def z162 : W := mkw 0xd69a800046650003 0x11ad3500008cca00 0x171e000007700001 0x802e3c00000ee000

def z163 : W := mkw 0xd59627aa4754290d 0x25ab2c4f548ea852 0x171e078007700041 0x802e3c0f000ee000

def z164 : W := mkw 0x2841505520829490 0x0a5082a0aa410529 0xe8e1f87f80839c38 0x2dd1c3f0ff010738

def z165 : W := mkw 0x50062d884f046100 0x04a00c5b109e08c2 0xf01e3f8c7f0c63d7 0x5fe03c7f18fe18c7

def z166 : W := mkw 0x7f0cf77c00000000 0x60fe19eef8000000 0xff1ffffc00000070 0x0dfe3ffff8000000

def z167 : W := mkw 0x2b4fd3fd23b7bdb0 0x4a569fa7fa476f7b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z168 : W := mkw 0x0000000000008480 0x0000000000000109 0x00000000008fff84 0x7200000000011fff

def z169 : W := mkw 0x0004010800000000 0x0000080210000000 0x901e078c00000050 0x0d203c0f18000000

def z170 : W := mkw 0xfcf1000074ca0003 0x19f9e20000e99400 0x60e0000078000002 0x00c1c00000f00000

def z171 : W := mkw 0xd1b62faadf1c6b09 0x05a36c5f55be38d6 0xfffe3ffffffc7fff 0xfffffc7ffffff8ff

def z172 : W := mkw 0x010002a001102800 0x0002000540022050 0x000007f000007c60 0x2400000fe00000f8

def z173 : W := mkw 0xd2fb8000562f0003 0x19a5f70000ac5e00 0xf0ffc0007f0f8007 0x4be1ff8000fe1f00

def z174 : W := mkw 0x7d04777f00000000 0xe0fa08eefe000000 0x7f003fff80000078 0x0cfe007fff000000

def z175 : W := mkw 0xd79ea7aa03352920 0xf1af3d4f54066a52 0x171e078007700041 0x802e3c0f000ee000

def z176 : W := mkw 0xd6ba8000566d0003 0x11ad750000acda00 0xf7fe00007f7c0007 0xcbeffc0000fef800

def z177 : W := mkw 0x7d417ef56dd07804 0x26fa82fdeadba0f0 0xffe1fffffff07c7f 0xafffc3ffffffe0f8

def z178 : W := mkw 0xfffbbee07fff7807 0x3ffff77dc0fffef0 0xfffffff07ffffc67 0xefffffffe0fffff8

def z179 : W := mkw 0x0000000020e30002 0x080000000041c600 0x0000000000f38000 0x800000000001e700

def z180 : W := mkw 0x0000401400008480 0x0000008028000109 0x8801c07c008fffb4 0x7f100380f8011fff

def z181 : W := mkw 0x7f0efffc6ff5fda4 0x66fe1dfff8dfebfb 0xff1ffffc7ffffff7 0xfffe3ffff8ffffff

def z182 : W := mkw 0xd0962d8a4f046109 0x05a12c5b149e08c2 0x701e3f807f006047 0x0ee03c7f00fe00c0

def z183 : W := mkw 0xfffb82a077ff2803 0x19fff70540effe50 0xffffc7f07ffffc67 0xefffff8fe0fffff8

def z184 : W := mkw 0x570ea7a847752924 0x64ae1d4f508eea52 0x171e078007700041 0x802e3c0f000ee000

def z185 : W := mkw 0x50222c80df0c6309 0x04a0445901be18c6 0x70003f807f0c63c7 0x5ee0007f00fe18c7

def z186 : W := mkw 0x0004258a01002108 0x0400084b14020042 0x0000078000000040 0x0000000f00000000

def z187 : W := mkw 0xfeddc11f00000000 0xd1fdbb823e000000 0xffffc00f80000018 0x09ffff801f000000

def z188 : W := mkw 0xfedda50a00000000 0x11fdbb4a14000000 0xffffff8f80000058 0x0dffffff1f000000

def z189 : W := mkw 0x28614014308a8480 0x0850c28028611509 0xe8e1c07c788fffb6 0x7fd1c380f8f11fff

def z190 : W := mkw 0x286158d5fddafe94 0x0e50c2b1abfbb5fd 0xe8e1f87fffffffbf 0xffd1c3f0ffffffff

def z191 : W := mkw 0xffddf7ff45502804 0xf5ffbbeffe8aa050 0xffffffff87700079 0x8dffffffff0ee000

def z192 : W := mkw 0x030ac23402358ca0 0x4006158468046b19 0x9f1fc07007ff9c25 0xeb3e3f80e00fff38

def z193 : W := mkw 0x2d001ae06dd07804 0x265a0035c0dba0f0 0x0f0000707ff07c27 0xa21e0000e0ffe0f8

def z194 : W := mkw 0xfefbac807fef6003 0x1dfdf75900ffdec0 0xffffff807fffe047 0xcfffffff00ffffc0

def z195 : W := mkw 0x020ec19c0335ada0 0x40041d8338066b5b 0x801fc00c07ffff95 0xf3003f80180fffff

def z196 : W := mkw 0x020cc11c00000000 0x4004198238000000 0x801fc00c00000010 0x01003f8018000000

def z197 : W := mkw 0x5000240000000000 0x00a0004800000000 0x70003f8000000040 0x0ce0007f00000000

def z198 : W := mkw 0x026fc11d922f87b0 0x4804df823b245f0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z199 : W := mkw 0x28610000308a0000 0x0850c20000611400 0x60e0000078000002 0x00c1c00000f00000

def z200 : W := mkw 0xd2dde51f00000000 0xd1a5bbca3e000000 0xf0ffff8f80000058 0x0de1ffff1f000000

def z201 : W := mkw 0xff9abee06ff57807 0x37ff357dc0dfeaf0 0x7f1e3ff07ff07c67 0xaefe3c7fe0ffe0f8

def z202 : W := mkw 0x030e83a80335ada0 0x40061d0750066b5b 0x171e078007ffffc5 0xf22e3c0f000fffff

def z203 : W := mkw 0x010643bc0314ada0 0x40020c877806295b 0x901e07fc070c7ff5 0x7f203c0ff80e18ff

def z204 : W := mkw 0x036fc3bd933fafb0 0x4806df877b267f5f 0x9fffc7ff87fffffd 0xff3fff8fff0fffff

def z205 : W := mkw 0xd79ce73e00000000 0xf1af39ce7c000000 0x9f1fc7fc00000070 0x0d3e3f8ff8000000

def z206 : W := mkw 0x00220880ffdc7b0d 0x0600441101ffb8f6 0x000000007ffc7f87 0xf200000000fff8ff

def z207 : W := mkw 0x50002c806dd07804 0x06a0005900dba0f0 0x70003f807ff07c47 0xaee0007f00ffe0f8

def z208 : W := mkw 0xd79ea72a46650003 0xf1af3d4e548cca00 0x171e078007700041 0x802e3c0f000ee000

def z209 : W := mkw 0x7d003ee06dd07804 0x26fa007dc0dba0f0 0x60003ff078007c62 0x24c0007fe0f000f8

def z210 : W := mkw 0x78617cd5fd8af690 0x0ef0c2f9abfb15ed 0xf8e1ffffff8fffff 0x7ff1c3ffffff1fff

def z211 : W := mkw 0xfdd13ee36dd07804 0xb7fba27dc6dba0f0 0x7fe03ff3fff07c6f 0xaeffc07fe7ffe0f8

def z212 : W := mkw 0x28415855a882d690 0x0a5082b0ab5105ad 0x0801f87f8083ffb8 0x341003f0ff0107ff

def z213 : W := mkw 0xd490000044400003 0x11a9200000888000 0x0000000000000000 0x0000000000000000

def z214 : W := mkw 0x7e0a800066e50000 0x00fc150000cdca00 0xff1fc0007fff8007 0xcbfe3f8000ffff00

def z215 : W := mkw 0xfedb800046650003 0x11fdb700008cca00 0xffffc00007700001 0x89ffff80000ee000

def z216 : W := mkw 0x0000505500009490 0x020000a0aa000129 0x0000007000001c20 0x20000000e0000038

def z217 : W := mkw 0x00220000920c0309 0x0000440001241806 0x00000000000c0380 0x5000000000001807

def z218 : W := mkw 0x030a82a003352800 0x0006150540066a50 0x9f1fc7f007fffc65 0xef3e3f8fe00ffff8

def z219 : W := mkw 0x010643bc0335ada0 0x40020c8778066b5b 0x000007fc07fffff5 0xf600000ff80fffff

def z220 : W := mkw 0x7d003ee06dd07804 0x26fa007dc0dba0f0 0x77003f807f700043 0x80ee007f00fee000

def z221 : W := mkw 0xd096258a47042109 0x05a12c4b148e0842 0x901e078c070c63d5 0x5f203c0f180e18c7

def z222 : W := mkw 0x0104433c00000000 0x4002088678000000 0x000007fc00000070 0x0400000ff8000000

def z223 : W := mkw 0xffddf77f20e30002 0xf9ffbbeefe41c600 0xffffffff80f38078 0x8dffffffff01e700

def z224 : W := mkw 0xfefb8880ffef630b 0x1dfdf71101ffdec6 0xffffc0007fffe387 0xdbffff8000ffffc7

def z225 : W := mkw 0xd090240200000000 0x01a1204804000000 0x60e0380380000008 0x00c1c07007000000

def z226 : W := mkw 0xf8f30000768e0001 0x09f1e60000ed1c00 0xf8ffc0007f8f8007 0x4bf1ff8000ff1f00

def z227 : W := mkw 0x0308c2b40131aca0 0x4006118568026359 0x1f01c7f007f3fc65 0xae3e038fe00fe7f8

def z228 : W := mkw 0xd0b6250a920c0309 0x01a16c4a15241806 0xf0fe3f8f800c03d8 0x5de1fc7f1f001807

def z229 : W := mkw 0x2c41000020c20002 0x1858820000418400 0x0000000000000000 0x0000000000000000

def z230 : W := mkw 0xfcf72d8affce630b 0x1df9ee5b15ff9cc6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z231 : W := mkw 0xfef9800074ca0003 0x19fdf30000e99400 0xffffc00078000002 0x09ffff8000f00000

def z232 : W := mkw 0xd096258a47042109 0x05a12c4b148e0842 0x101e078007000041 0x00203c0f000e0000

def z233 : W := mkw 0x7f0ef7fc0335ada0 0x60fe1deff8066b5b 0xff1ffffc07fffff5 0xfffe3ffff80fffff

def z234 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z235 : W := mkw 0x2a6bd855baafd690 0x0a54d7b0ab755fad 0xfffff87fffffffbf 0xfffffff0ffffffff

def z236 : W := mkw 0xfcb2000076cc0001 0x01f9640000ed9800 0xfffe00007ffc0007 0xcbfffc0000fff800

def z237 : W := mkw 0xd0b62d8affef630b 0x0da16c5b15ffdec6 0xf0fe3f8fffffe3df 0xdfe1fc7f1fffffc7

def z238 : W := mkw 0x01000aa06dd07804 0x0602001540dba0f0 0x1f0007f07ff07c67 0xae3e000fe0ffe0f8

def z239 : W := mkw 0x0000080008004000 0x0000001000100080 0x6000380078006006 0x0ec0007000f000c0

def z240 : W := mkw 0x80b6018a930c2309 0x01016c0315261846 0x90fe078f870c63dd 0x5f21fc0f1f0e18c7

def z241 : W := mkw 0x7c615855fccad690 0x0af8c2b0abf995ad 0xffe1f87fffffffbf 0xffffc3f0ffffffff

def z242 : W := mkw 0xd39ee7be0335ada0 0x41a73dcf7c066b5b 0xffffffff87fffffd 0xffffffffff0fffff

def z243 : W := mkw 0x83ddc33f00000000 0xd107bb867e000000 0x9fffc7ff80000078 0x0d3fff8fff000000

def z244 : W := mkw 0xffffc33c76ef0003 0x59ffff8678edde00 0xffffc7fc7fff8077 0xcfffff8ff8ffff00

def z245 : W := mkw 0x010042b40110ac80 0x0002008568022159 0x9f01c7fc07fffff5 0xff3e038ff80fffff

def z246 : W := mkw 0x020ec11c022585a0 0x40041d8238044b0b 0x881fc07c008fffb4 0x7f103f80f8011fff

def z247 : W := mkw 0x5500262000000000 0x20aa004c40000000 0x1700078000000040 0x002e000f00000000

def z248 : W := mkw 0x00200800dc084209 0x0400401001b81084 0x0000000078000002 0x0000000000f00000

def z249 : W := mkw 0x83ddf77f00000000 0xf107bbeefe000000 0x80ffffff80000078 0x0501ffffff000000

def z250 : W := mkw 0xd090000000000000 0x01a1200000000000 0xf0fe000000000000 0x09e1fc0000000000

def z251 : W := mkw 0x5000248045002000 0x04a00049008a0040 0x1000078007000041 0x0020000f000e0000

def z252 : W := mkw 0x030cc3bc0110ada0 0x400619877802215b 0x9f1fc7fc00007ff0 0x3d3e3f8ff80000ff

def z253 : W := mkw 0x28615055308a9490 0x0a50c2a0aa611529 0xe8e1c070788f9c26 0x6bd1c380e0f11f38

def z254 : W := mkw 0x80b6010a920c0309 0x01016c0215241806 0x80fe000f800c0398 0x5101fc001f001807

def z255 : W := mkw 0x7d00366064c00000 0x20fa006cc0c98000 0x7f003ff07ff00067 0x8efe007fe0ffe000

def z256 : W := mkw 0xfeffa58a77ef210b 0x1dfdff4b14efde42 0xffffc7807fff8047 0xcbffff8f00ffff00

def z257 : W := mkw 0x030ec33c022585a0 0x40061d8678044b0b 0x9f1fc7fc000f83f0 0x5d3e3f8ff8001f07

def z258 : W := mkw 0x0000088089006308 0x04000011011200c6 0x0000000000006380 0x10000000000000c7

def z259 : W := mkw 0xaaddd15f00000000 0xd155bba2be000000 0xe8fff87f80000038 0x0dd1fff0ff000000

def z260 : W := mkw 0xd0b6258a570c2109 0x05a16c4b14ae1842 0xf0fe07807f0c0047 0x4be1fc0f00fe1800

def z261 : W := mkw 0x000000800110ada0 0x000000010002215b 0x0000000000007f80 0x30000000000000ff

def z262 : W := mkw 0xd0b62d8adf3defa9 0x05a16c5b15be7bdf 0xf0fe3f8fffffffdf 0xffe1fc7f1fffffff

def z263 : W := mkw 0x28005855a880d690 0x025000b0ab5101ad 0x6800387ff8807fbe 0x3ed00070fff100ff

def z264 : W := mkw 0x2f4fc3bc23f7ada2 0x585e9f877847ef5b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z265 : W := mkw 0x0002000002040000 0x0000040000040800 0x901e0000070c0005 0x4b203c00000e1800

def z266 : W := mkw 0xfcf17c57b88ad690 0xbbf9e2f8af7115ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z267 : W := mkw 0xd094250a00000000 0x01a1284a14000000 0x101e078000000040 0x00203c0f00000000

def z268 : W := mkw 0x030cc3bc0131ada0 0x400619877802635b 0x0f01c7fc00f3fff0 0xb41e038ff801e7ff

def z269 : W := mkw 0x00020000022585a0 0x0000040000044b0b 0x00000000000f8380 0x5000000000001f07

def z270 : W := mkw 0x0249800000230002 0x1804930000004600 0x0001c00000038000 0x0000038000000700

def z271 : W := mkw 0x01047fff89006308 0xe40208ffff1200c6 0x00003fff800063f8 0x1400007fff0000c7

def z272 : W := mkw 0x030ec33c02250000 0x40061d8678044a00 0x9f1fc7fc07ff8075 0xcf3e3f8ff80fff00

def z273 : W := mkw 0xd39ce73e00000000 0x41a739ce7c000000 0xffffffff80000078 0x0dffffffff000000

def z274 : W := mkw 0xd2ffad8adf2f630b 0x1da5ff5b15be5ec6 0xf0ffff8fff0fe3df 0x5fe1ffff1ffe1fc7

def z275 : W := mkw 0xfefb8000560c0001 0x11fdf70000ac1800 0xffffc0007f0c0007 0x4bffff8000fe1800

def z276 : W := mkw 0x2f49d27500318ca0 0xf05e93a4ea006319 0x0f01c07000f39c20 0xa01e0380e001e738

def z277 : W := mkw 0x5400000044400000 0x00a8000000888000 0x1700000007700001 0x802e0000000ee000

def z278 : W := mkw 0x82fb800076ef0003 0x1905f70000edde00 0x80ffc0007fff8007 0xc301ff8000ffff00

def z279 : W := mkw 0x7f49bee06df37806 0x3efe937dc0dbe6f0 0x7f01fff07ff3fc67 0xaefe03ffe0ffe7f8

def z280 : W := mkw 0xffdfffff6ff5fda4 0xf7ffbffffedfebfb 0xffffffffffffffff 0xffffffffffffffff

def z281 : W := mkw 0xd3beefbedf0c6309 0x45a77ddf7dbe18c6 0xffffffffff0c63ff 0x5ffffffffffe18c7

def z282 : W := mkw 0xffddf77f64c00000 0xf1ffbbeefec98000 0xfffffffffff0007f 0x8fffffffffffe000

def z283 : W := mkw 0x0002000002250000 0x0000040000044a00 0x0000000007ff8005 0xc2000000000fff00

def z284 : W := mkw 0x78003cc06d807000 0x06f0007980db00e0 0x78003ff07f807c67 0x2ef0007fe0ff00f8

def z285 : W := mkw 0x030cf77f00000000 0xe00619eefe000000 0x9f1fffff80000078 0x0d3e3fffff000000

def z286 : W := mkw 0xfffdfffffddafe94 0xfffffbfffffbb5fd 0xffffffffffffffff 0xffffffffffffffff

def z287 : W := mkw 0xfef9d855b88ad690 0x1bfdf3b0ab7115ad 0xfffff87ff88fffbe 0x7ffffff0fff11fff

def z288 : W := mkw 0x7d613ee1fdda7a14 0x2efac27dc3fbb4f4 0x7fe03ff3fff07c6f 0xaeffc07fe7ffe0f8

def z289 : W := mkw 0xd0b22c02de0c4209 0x05a1645805bc1884 0xf0fe3803ff0c000f 0x4be1fc7007fe1800

def z290 : W := mkw 0xfffdff7f98084200 0xf1fffbfeff301084 0xfffffffff80c63fe 0x5ffffffffff018c7

def z291 : W := mkw 0x7f49f67500000000 0xf0fe93ecea000000 0x7f01fff000000060 0x0cfe03ffe0000000

def z292 : W := mkw 0x010002a001102800 0x0002000540022050 0x1700078007700041 0x802e000f000ee000

def z293 : W := mkw 0x020e810802250120 0x40041d0210044a02 0x001e000000000000 0x00003c0000000000

def z294 : W := mkw 0x28611841b88ad690 0x0a50c230837115ad 0x60e03803f88fff8e 0x72c1c07007f11fff

def z295 : W := mkw 0xffddffff4d006000 0xf5ffbbfffe9a00c0 0xffffffffff00607f 0x0ffffffffffe00c0

def z296 : W := mkw 0xd79ca72a00000000 0xf1af394e54000000 0xf7fe3f8f80000058 0x0deffc7f1f000000

def z297 : W := mkw 0x2d00126000000000 0x205a0024c0000000 0x0f00007000000020 0x001e0000e0000000

def z298 : W := mkw 0x83ffc3bc133fada3 0x5907ff8778267f5b 0x9fffc7fc07fffff5 0xff3fff8ff80fffff

def z299 : W := mkw 0x2b4dd37d00000000 0x40569ba6fa000000 0xffffffff80000078 0x0dffffffff000000

def z300 : W := mkw 0x0000008001002000 0x0000000100020040 0x1000078007006045 0x0e20000f000e00c0

def z301 : W := mkw 0xfcb63dcaffcc730d 0x27f96c7b95ff98e6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z302 : W := mkw 0xd2ba8000562d0001 0x01a5750000ac5a00 0xffffc0007fff8007 0xcbffff8000ffff00

def z303 : W := mkw 0x0000344300000000 0xa000006886000000 0x0000380380000008 0x0000007007000000

def z304 : W := mkw 0x82fdc11f900a8690 0xd905fb823f20150d 0x80ffc00f800f8398 0x5101ff801f001f07

def z305 : W := mkw 0x7d043feaedd07b0c 0x26fa087fd5dba0f6 0x7f003ffffff07fff 0xbefe007fffffe0ff

def z306 : W := mkw 0x0004010a80000308 0x0000080215000006 0x0000000f80000398 0x100000001f000007

def z307 : W := mkw 0xd0b2000076ef0003 0x09a1640000edde00 0xf0fe00007fff8007 0xcbe1fc0000ffff00

def z308 : W := mkw 0xfefbac02feef420b 0x1dfdf75805fdde84 0xfffff803ffff800f 0xcbfffff007ffff00

def z309 : W := mkw 0xfffdf77f74ca0003 0xf9fffbeefee99400 0xfffffffff800007a 0x0dfffffffff00000

def z310 : W := mkw 0xfcf11841fcca5213 0x1bf9e23083f994a4 0x60e03803f800000a 0x00c1c07007f00000

def z311 : W := mkw 0xffffffffffdc7b0d 0xf7ffffffffffb8f6 0xfffffffffffc7fff 0xfffffffffffff8ff

def z312 : W := mkw 0x7f6ffffdffffffb4 0x6efedffffbffffff 0xffffffffffffffff 0xffffffffffffffff

def z313 : W := mkw 0x82ffc11c122f85a3 0x5905ff8238245f0b 0x80ffc00c000f8390 0x5101ff8018001f07

def z314 : W := mkw 0x00242d8a99086308 0x0400485b153210c6 0xe0e03f8ff80c63de 0x5fc1c07f1ff018c7

def z315 : W := mkw 0x83dfc3bf0335ada0 0xd107bf877e066b5b 0x9fffc7ff87fffffd 0xff3fff8fff0fffff

def z316 : W := mkw 0x01047f7f8800d690 0xe20208feff1001ad 0x00003fff80007ff8 0x3400007fff0000ff

def z317 : W := mkw 0xffddb76b00000000 0xf1ffbb6ed6000000 0x77fe3f8380000048 0x00effc7f07000000

def z318 : W := mkw 0x29615af5b99afe90 0x0a52c2b5eb7335fd 0xffe1ffffffffffff 0xffffc3ffffffffff

def z319 : W := mkw 0xfdd1366300000000 0xb1fba26cc6000000 0x7fe03ff380000068 0x0cffc07fe7000000

def z320 : W := mkw 0xd0b60188570c2101 0x01a16c0310ae1842 0xf0fe078c7f0c63d7 0x5fe1fc0f18fe18c7

def z321 : W := mkw 0x2e6b800076ef0003 0x185cd70000edde00 0x0f01c0007fff8007 0xc21e038000ffff00

def z322 : W := mkw 0xffdfc3bc0335ada0 0x51ffbf8778066b5b 0xffffc7fc07fffff5 0xffffff8ff80fffff

def z323 : W := mkw 0x29657f7fb88ad690 0xea52cafeff7115ad 0xe8e1fffff88ffffe 0x7fd1c3fffff11fff

def z324 : W := mkw 0xfeffc11f76ef0003 0xd9fdff823eedde00 0xffffc00fffff801f 0xcbffff801fffff00

def z325 : W := mkw 0xd39ea7aa47352929 0x45a73d4f548e6a52 0x171e078007700041 0x802e3c0f000ee000

def z326 : W := mkw 0x0022008077ffada3 0x0800440100efff5b 0x000000007fffff87 0xf200000000ffffff

def z327 : W := mkw 0xfd94376a00000000 0x21fb286ed4000000 0xfffe3fff80000078 0x0dfffc7fff000000

def z328 : W := mkw 0x7d003ee009107804 0x26fa007dc01220f0 0x7f003ff000007c60 0x2cfe007fe00000f8

def z329 : W := mkw 0x020a80800335ada0 0x0004150100066b5b 0x9f1fc00007ffff85 0xfb3e3f80000fffff

def z330 : W := mkw 0x7c003c406cc05004 0x26f8007880d980a0 0x6800387078807c26 0x2ed00070e0f100f8

def z331 : W := mkw 0x0004411c000085a0 0x400008823800010b 0x0000000c00000390 0x1000000018000007

def z332 : W := mkw 0x0208800000000000 0x0004110000000000 0x9f1fc00000000000 0x093e3f8000000000

def z333 : W := mkw 0xfefbd05576ef9493 0x1bfdf7a0aaeddf29 0xffffc0707fff9c27 0xebffff80e0ffff38

def z334 : W := mkw 0xffbefffefffdffad 0x67ff7dfffdfffbff 0xffffffffffffffff 0xffffffffffffffff

def z335 : W := mkw 0xfeffad8adf0c6309 0x15fdff5b15be18c6 0xffffff8fff0c63df 0x5fffffff1ffe18c7

def z336 : W := mkw 0x7c003c406cc05004 0x26f8007880d980a0 0x7f0038007ff00007 0x8afe007000ffe000

def z337 : W := mkw 0x51003ee04d107804 0x26a2007dc09a20f0 0x70003ff07f007c67 0x2ee0007fe0fe00f8

def z338 : W := mkw 0x0000401580008690 0x000000802b00010d 0x0000000f80000398 0x100000001f000007

def z339 : W := mkw 0xf8f72d8aff8e6309 0x0df1ee5b15ff1cc6 0xf8ffff8fff8fe3df 0x5ff1ffff1fff1fc7

def z340 : W := mkw 0xd0942d8a89006308 0x05a1285b151200c6 0xf0fe3f8f800063d8 0x1de1fc7f1f0000c7

def z341 : W := mkw 0x000240940335ada0 0x0000048128066b5b 0x8801c07c07ffffb5 0xff100380f80fffff

def z342 : W := mkw 0x28201840b88ad690 0x0a504030817115ad 0x68003870788fffa6 0x7ed00070e0f11fff

def z343 : W := mkw 0x0000401400000000 0x0000008028000000 0x8801c07c00000030 0x0d100380f8000000

def z344 : W := mkw 0xfcf1000074ca0003 0x19f9e20000e99400 0xe8e1c000788f8006 0x4bd1c38000f11f00

def z345 : W := mkw 0x0208800000210000 0x0004110000004200 0x0f01c00000f38000 0x801e03800001e700

def z346 : W := mkw 0x286358d5bbbfffb0 0x0a50c6b1ab777fff 0xe8e1f87fffffffbf 0xffd1c3f0ffffffff

def z347 : W := mkw 0xd7beafaadf0c6309 0xf5af7d5f55be18c6 0xf7fe3f8fff0c63df 0x5feffc7f1ffe18c7

def z348 : W := mkw 0x7d617e75b88ad690 0x2afac2fceb7115ad 0xffe1fffff88ffffe 0x7fffc3fffff11fff

def z349 : W := mkw 0x01003ee06dd07804 0x2602007dc0dba0f0 0x00003ff07ff07c67 0xa600007fe0ffe0f8

def z350 : W := mkw 0x28615855b88ad690 0x0a50c2b0ab7115ad 0x68e1f873f8839c2a 0x20d1c3f0e7f10738

def z351 : W := mkw 0xfffff7ff77ffada3 0xf9ffffeffeefff5b 0xffffffffffffffff 0xffffffffffffffff

def z352 : W := mkw 0x002058559808d690 0x020040b0ab3011ad 0xe0e0387ff80c7fbe 0x7fc1c070fff018ff

def z353 : W := mkw 0x80f10000100a0003 0x1901e20000201400 0x00e0000000000000 0x0001c00000000000

def z354 : W := mkw 0xfef9800074eb0003 0x19fdf30000e9d600 0x6fe1c00078f38002 0x80dfc38000f1e700

def z355 : W := mkw 0x51002ea04d106800 0x04a2005d409a20d0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z356 : W := mkw 0xd0b20800de0c4201 0x01a1641001bc1884 0xf0fe380fff0c639f 0x5fe1fc701ffe18c7

def z357 : W := mkw 0x2c00000020c00000 0x0058000000418000 0x0f00000000f00000 0x801e00000001e000

def z358 : W := mkw 0x010202a00335ada0 0x0002040540066b5b 0x1f0007f007ffffe5 0xfe3e000fe00fffff

def z359 : W := mkw 0xfefbbc407eef5007 0x3ffdf77880fddea0 0xfffff8007fff8007 0xcbfffff000ffff00

def z360 : W := mkw 0x0004018801002100 0x0000080310020042 0x0000078c000063d0 0x1400000f180000c7

def z361 : W := mkw 0x01046fbe8910efa8 0x440208df7d1221df 0x00003fff80007ff8 0x3400007fff0000ff

def z362 : W := mkw 0xd0b22c82df0c6309 0x05a1645905be18c6 0x60e03803ff0c638f 0x52c1c07007fe18c7

def z363 : W := mkw 0x2d615a75b8dade94 0x2a5ac2b4eb71b5bd 0xefe1f87ff8ffffbe 0xffdfc3f0fff1ffff

def z364 : W := mkw 0x2841585528805000 0x025082b0aa5100a0 0xe8e1f87ff8807c3e 0x2fd1c3f0fff100f8

def z365 : W := mkw 0x00260988df0c6309 0x04004c1311be18c6 0x901e078c7f0c63d7 0x5f203c0f18fe18c7

def z366 : W := mkw 0x0608800000610002 0x100c11000000c200 0x0700000000700000 0x800e00000000e000

def z367 : W := mkw 0x0100126000101804 0x22020024c0002030 0x0000007000001c20 0x20000000e0000038

def z368 : W := mkw 0xffdff7ff03042100 0xf1ffbfeffe060842 0xffffffff870c63fd 0x5fffffffff0e18c7

def z369 : W := mkw 0xffd9d27500000000 0xf1ffb3a4ea000000 0xffffc07000000020 0x09ffff80e0000000

def z370 : W := mkw 0x2841000000000000 0x0050820000000000 0xe8e1c00000000000 0x09d1c38000000000

def z371 : W := mkw 0x7f0ec3bc67f5ada0 0x40fe1d8778cfeb5b 0xff1fc7fc7ffffff7 0xfffe3f8ff8ffffff

def z372 : W := mkw 0x28614015b08a8690 0x0850c2802b61150d 0xe8e1c00ff88f839e 0x5bd1c3801ff11f07

def z373 : W := mkw 0xfcd1000000000000 0x11f9a20000000000 0x60e0000000000000 0x00c1c00000000000

def z374 : W := mkw 0x2f4df77f00000000 0xf05e9beefe000000 0x0f01ffff80000078 0x041e03ffff000000

def z375 : W := mkw 0x0000184188005210 0x02000030831000a4 0x0000380380000008 0x0000007007000000

def z376 : W := mkw 0xd0b62d8aff8ef799 0x0fa16c5b15ff1def 0xf0fe3f8fff8fffdf 0x7fe1fc7f1fff1fff

def z377 : W := mkw 0x01047fff09107804 0xe60208fffe1220f0 0x00003fff80007c78 0x2400007fff0000f8

def z378 : W := mkw 0x00200800b88ad690 0x0a004010017115ad 0xe0e0380ff88fff9e 0x7fc1c0701ff11fff

def z379 : W := mkw 0x00220880ff8ef799 0x0e00441101ff1def 0x000000007f8fff87 0x7200000000ff1fff

def z380 : W := mkw 0x2f49d27520e30002 0xf85e93a4ea41c600 0x0f01c07000f38020 0x801e0380e001e700

def z381 : W := mkw 0x032ecbbcbbbfffb0 0x4a065d9779777fff 0x9f1fc7fc7ffffff7 0xff3e3f8ff8ffffff

def z382 : W := mkw 0x030c832800000000 0x4006190650000000 0x171e078000000040 0x002e3c0f00000000

def z383 : W := mkw 0xffdff77f02250000 0xf1ffbfeefe044a00 0xffffffff87ff807d 0xcfffffffff0fff00

def z384 : W := mkw 0x7c0008806dd07804 0x06f8001100dba0f0 0x7f0000007ff07c07 0xaafe000000ffe0f8

def z385 : W := mkw 0x7d007ef5edd0fe94 0x26fa00fdebdba1fd 0x7f003ffffff07fff 0xbefe007fffffe0ff

def z386 : W := mkw 0x020ec11c022585a0 0x40041d8238044b0b 0x9f1fc00c07ff8395 0xdb3e3f80180fff07

def z387 : W := mkw 0xfeddf55f00000000 0xf1fdbbeabe000000 0xe0fff80f80000018 0x01c1fff01f000000

def z388 : W := mkw 0xffddf7ff0110ada0 0xf1ffbbeffe02215b 0xffffffff80007ff8 0x3dffffffff0000ff

def z389 : W := mkw 0x030ec3bc03352920 0x40061d8778066a52 0x9f1fc7fc07700071 0x8d3e3f8ff80ee000

def z390 : W := mkw 0x032ecbbcdf3defa9 0x44065d9779be7bdf 0x9f1fc7fc7ffffff7 0xff3e3f8ff8ffffff

def z391 : W := mkw 0x7c003cc06dc07004 0x26f8007980db80e0 0x70003f807f006047 0x0ee0007f00fe00c0

def z392 : W := mkw 0x00204814b88ad690 0x0a004090297115ad 0x8801c07c788fffb6 0x7f100380f8f11fff

def z393 : W := mkw 0x032ecbbc9b3defa0 0x40065d9779367bdf 0xffffffffffffffff 0xffffffffffffffff

def z394 : W := mkw 0xffdda72a00000000 0xf1ffbb4e54000000 0xffffc78000000040 0x09ffff8f00000000

def z395 : W := mkw 0xd2beed9edf2de7a9 0x45a57ddb3dbe5bcf 0xf0ffff8fff0fe3df 0x5fe1ffff1ffe1fc7

def z396 : W := mkw 0xfefb8000122f0003 0x19fdf70000245e00 0xffffc000000f8000 0x49ffff8000001f00

def z397 : W := mkw 0x829c810a00000000 0xd105390214000000 0x001e000000000000 0x00003c0000000000

def z398 : W := mkw 0x00220880ffef630b 0x0c00441101ffdec6 0x000000007fffe387 0xd200000000ffffc7

def z399 : W := mkw 0x0002008003352920 0x0000040100066a52 0x0000000007700001 0x80000000000ee000

def z400 : W := mkw 0xfefb800076ef0003 0x19fdf70000edde00 0xe0ffc000780f8002 0x41c1ff8000f01f00

def z401 : W := mkw 0x28615855b88ad690 0x0a50c2b0ab7115ad 0x60e0387ff8007fba 0x34c1c070fff000ff

def z402 : W := mkw 0x002048149808c680 0x000040902930118d 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z403 : W := mkw 0xffddf77f00318ca0 0xf1ffbbeefe006319 0xffffffff80f39c78 0xadffffffff01e738

def z404 : W := mkw 0x01003ee009107804 0x2602007dc01220f0 0x1f003ff007f07c65 0xae3e007fe00fe0f8

def z405 : W := mkw 0x010443bc0110ada0 0x400208877802215b 0x1f0007fc07f07ff5 0xbe3e000ff80fe0ff

def z406 : W := mkw 0x00220000560c0001 0x0000440000ac1800 0x000000007f0c0007 0x4200000000fe1800

def z407 : W := mkw 0x7f0ebfe86ff57924 0x66fe1d7fd0dfeaf2 0x7f1e3ff07ff07c67 0xaefe3c7fe0ffe0f8

def z408 : W := mkw 0x2f49d27500000000 0xf05e93a4ea000000 0xefe1f87f80000038 0x0ddfc3f0ff000000

def z409 : W := mkw 0x29003ee029907804 0x2652007dc05320f0 0x68003ff078807c66 0x2ed0007fe0f100f8

def z410 : W := mkw 0xd0b62d8adf0c6309 0x05a16c5b15be18c6 0x101e07807f0c63c7 0x52203c0f00fe18c7

def z411 : W := mkw 0x83bec3be933dafa9 0x41077d877d267b5f 0x9fffc7ff87fffffd 0xff3fff8fff0fffff

def z412 : W := mkw 0xfffff77f122f0003 0xf9ffffeefe245e00 0xffffffff800f8078 0x4dffffffff001f00

def z413 : W := mkw 0x032ec3bc77ffada3 0x48065d8778efff5b 0x9f1fc7fc7ffffff7 0xff3e3f8ff8ffffff

def z414 : W := mkw 0x0000088009107804 0x06000011001220f0 0x0000000000007c00 0x20000000000000f8

def z415 : W := mkw 0x7d047ffc6dd0fda4 0x66fa08fff8dba1fb 0x7f003ffc7ff07ff7 0xbefe007ff8ffe0ff

def z416 : W := mkw 0x00614015900a8690 0x0800c2802b20150d 0x88e1c07f808fffbc 0x7f11c380ff011fff

def z417 : W := mkw 0xffd9f67700000000 0xf1ffb3ecee000000 0x6fe1f87380000028 0x00dfc3f0e7000000

def z418 : W := mkw 0x020e818803252100 0x00041d0310064a42 0x9f1fc78c07ffe3d5 0xdf3e3f8f180fffc7

def z419 : W := mkw 0xfdf13ee07dda7807 0x3ffbe27dc0fbb4f0 0x7fe03ff07ff07c67 0xaeffc07fe0ffe0f8

def z420 : W := mkw 0x00047ddf8900f798 0x060008fbbf1201ef 0x00003fff80007ff8 0x3400007fff0000ff

def z421 : W := mkw 0x030ec33c02358da0 0x40061d8678046b1b 0x8f1fc07c00ff9fb0 0xf11e3f80f801ff3f

def z422 : W := mkw 0xfffff77f560c0001 0xf1ffffeefeac1800 0xffffffffff0c007f 0x4ffffffffffe1800

def z423 : W := mkw 0x0000000020829490 0x0a00000000410529 0x0000000000839c00 0x2000000000010738

def z424 : W := mkw 0x0002008003042100 0x0000040100060842 0x00000000070c6385 0x52000000000e18c7

def z425 : W := mkw 0x28635855feefd693 0x0a50c6b0abfddfad 0xe8e1f87fffffffbf 0xffd1c3f0ffffffff

def z426 : W := mkw 0x280018c06dd07804 0x0650003180dba0f0 0x680038707ff07c27 0xaed00070e0ffe0f8

def z427 : W := mkw 0x7e49800064e30002 0x18fc930000c9c600 0x7f01c0007ff38007 0x8afe038000ffe700

def z428 : W := mkw 0x82bec11e922d87a9 0x41057d823d245b0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z429 : W := mkw 0x2c41104100000000 0xb058822082000000 0x0000000000000000 0x0000000000000000

def z430 : W := mkw 0xfdb03ee2fdd87a0d 0x27fb607dc5fbb0f4 0x7fe03ff3fff07c6f 0xaeffc07fe7ffe0f8

def z431 : W := mkw 0xfffb926076ff1807 0x3bfff724c0edfe30 0xffffc0707fff9c27 0xebffff80e0ffff38

def z432 : W := mkw 0xf8f17c57fc8ad699 0x0ff1e2f8aff915ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z433 : W := mkw 0x7d203ee0fdd87a04 0x26fa407dc1fbb0f4 0xffe03ffffffc7fff 0xffffc07ffffff8ff

def z434 : W := mkw 0xffffbfeaffff7b0f 0x3fffff7fd5fffef6 0xffffffffffffffff 0xffffffffffffffff

def z435 : W := mkw 0xfefb88807fff7807 0x1ffdf71100fffef0 0xffffc0007ffffc07 0xebffff8000fffff8

def z436 : W := mkw 0x28611840388a5000 0x0a50c230807114a0 0xe8e1f870788ffc26 0x6fd1c3f0e0f11ff8

def z437 : W := mkw 0x28611841b88a5210 0x0a50c230837114a4 0xe8e1f803f88f800e 0x4bd1c3f007f11f00

def z438 : W := mkw 0xd0b42d0adc084209 0x05a1685a15b81084 0xf0fe3f8ff800005a 0x0de1fc7f1ff00000

def z439 : W := mkw 0x29001ae029907800 0x02520035c05320f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z440 : W := mkw 0x2d001a6028d05804 0x225a0034c051a0b0 0x6f00387078f07c26 0xaede0070e0f1e0f8

def z441 : W := mkw 0xfed9b44300000000 0xb1fdb36886000000 0xfffff80380000008 0x09fffff007000000

def z442 : W := mkw 0xa8f7595fba8ed799 0x0b51eeb2bf751daf 0xe8fff87ff88fffbe 0x7fd1fff0fff11fff

def z443 : W := mkw 0x00220880bbbfffb0 0x0a00441101777fff 0x000000007fffff87 0xf200000000ffffff

def z444 : W := mkw 0x28615855b88ad690 0x0a50c2b0ab7115ad 0xe0e1f80ff80f839a 0x51c1c3f01ff01f07

def z445 : W := mkw 0x82ff810a922f030b 0x1905ff0215245e06 0x80ffc00f800f8398 0x5101ff801f001f07

def z446 : W := mkw 0x00200800b88a5210 0x0a004010017114a4 0x0000000078000002 0x0000000000f00000

def z447 : W := mkw 0x0000505500000000 0x000000a0aa000000 0x0000387f80000038 0x04000070ff000000

def z448 : W := mkw 0xd6ba800076ef0003 0x19ad750000edde00 0x171e00007fff8007 0xc22e3c0000ffff00

def z449 : W := mkw 0x030cc3bc01102800 0x4006198778022050 0x9f1fc7fc07f07c75 0xaf3e3f8ff80fe0f8

def z450 : W := mkw 0x00200880fddafe94 0x0e00401101fbb5fd 0x000000007fffff87 0xf200000000ffffff

def z451 : W := mkw 0x0000184008005000 0x02000030801000a0 0x0000387000007c20 0x24000070e00000f8

def z452 : W := mkw 0x7d417ef56dd2fc94 0x2efa82fdeadba5f9 0x7f01fff07ff3fc67 0xaefe03ffe0ffe7f8

def z453 : W := mkw 0x0020000090080200 0x0000400001201004 0x80e0000f800c0398 0x5101c0001f001807

def z454 : W := mkw 0x0000008001102800 0x0000000100022050 0x0000000007f07c05 0xa2000000000fe0f8

def z455 : W := mkw 0x7d003e6028805000 0x22fa007cc05100a0 0x7f003ff078807c66 0x2efe007fe0f100f8

def z456 : W := mkw 0x0000000020d01804 0x020000000041a030 0x0000000000f01c00 0xa00000000001e038

def z457 : W := mkw 0xfcd1745700000000 0xb1f9a2e8ae000000 0xe8e1f87f80000038 0x0dd1c3f0ff000000

def z458 : W := mkw 0x7d023ee06ff5fda4 0x26fa047dc0dfebfb 0x7f003ff07fffffe7 0xfefe007fe0ffffff

def z459 : W := mkw 0xfefb98407eef5003 0x1bfdf73080fddea0 0xfffff8707ffffc27 0xeffffff0e0fffff8

def z460 : W := mkw 0xd6bead8adf6d630b 0x15ad7d5b15bedac6 0xf7fe3f8fff7c63df 0xdfeffc7f1ffef8c7

def z461 : W := mkw 0x7c22000076ef0003 0x08f8440000edde00 0x7f0000007fff8007 0xcafe000000ffff00

def z462 : W := mkw 0xd79ee7be0335ada0 0xf1af3dcf7c066b5b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z463 : W := mkw 0x00610001900a0210 0x0800c20003201404 0x00e0000380000008 0x0001c00007000000

def z464 : W := mkw 0x030ecbbc6ff5fda4 0x46061d9778dfebfb 0x9f1fc7fc7ffffff7 0xff3e3f8ff8ffffff

def z465 : W := mkw 0x2f4fd3fd0335ada0 0xf05e9fa7fa066b5b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z466 : W := mkw 0xd0b22c805f0c6001 0x05a1645900be18c0 0xf0fe3f807f0c6047 0x4fe1fc7f00fe18c0

def z467 : W := mkw 0xfd963fea6fd4790d 0x27fb2c7fd4dfa8f2 0x7f1e3ff07ff07c67 0xaefe3c7fe0ffe0f8

def z468 : W := mkw 0xfcf12c02fcca420b 0x1df9e25805f99484 0x60e03803f800000a 0x00c1c07007f00000

def z469 : W := mkw 0xfcf1344374ca0003 0xb9f9e26886e99400 0x60e03803f800000a 0x00c1c07007f00000

def z470 : W := mkw 0x2f08d27420f19ca4 0x625e11a4e841e339 0x0f01c07000f39c20 0xa01e0380e001e738

def z471 : W := mkw 0x7d41767500000000 0x20fa82ecea000000 0xffe1ffff80000078 0x0dffc3ffff000000

def z472 : W := mkw 0xd0f76d9fdf0ee799 0x0da1eedb3fbe1dcf 0xf0ffff8fff0fe3df 0x5fe1ffff1ffe1fc7

def z473 : W := mkw 0xd79cf77f00000000 0xf1af39eefe000000 0x171e3fff80000078 0x042e3c7fff000000

def z474 : W := mkw 0x28611841b88a5210 0x0a50c230837114a4 0xe0e0380ff80c639e 0x5fc1c0701ff018c7

def z475 : W := mkw 0xfed9d05500000000 0x11fdb3a0aa000000 0xfffff87f80000038 0x0dfffff0ff000000

def z476 : W := mkw 0xf8f35855fe8ed691 0x0bf1e6b0abfd1dad 0xf8fff87fff8fffbf 0x7ff1fff0ffff1fff

def z477 : W := mkw 0x00205855b88ad690 0x0a0040b0ab7115ad 0x0000387ff88fffbe 0x76000070fff11fff

def z478 : W := mkw 0x7f08fef46df1fca4 0x66fe11fde8dbe3f9 0x7f01fff07ff3fc67 0xaefe03ffe0ffe7f8

def z479 : W := mkw 0xfefb8800feefd693 0x1bfdf71001fddfad 0xffffc0007fffff87 0xfbffff8000ffffff

def z480 : W := mkw 0x0000401400008480 0x0000008028000109 0x0801c07000839c20 0x20100380e0010738

def z481 : W := mkw 0xd0b42d8add086309 0x05a1685b15ba10c6 0x60e03f8ff80063da 0x14c1c07f1ff000c7

def z482 : W := mkw 0x2d41527520d29c94 0x2a5a82a4ea41a539 0x0f01c07000f39c20 0xa01e0380e001e738

def z483 : W := mkw 0xfedb800066e70003 0x19fdb70000cdce00 0x1f1fc00007f38001 0x803e3f80000fe700

def z484 : W := mkw 0x000008804d006000 0x04000011009a00c0 0x000000007f006007 0x0200000000fe00c0

def z485 : W := mkw 0xfffbb66076ef0003 0x39fff76cc0edde00 0xfffffff07fff8067 0xcfffffffe0ffff00

def z486 : W := mkw 0x0006010802040100 0x00000c0210040802 0x801e000c000c0390 0x51003c0018001807

def z487 : W := mkw 0xd5b62faadf5c6b0d 0x25ab6c5f55beb8d6 0xf7fe3f8fff7c63df 0xdfeffc7f1ffef8c7

def z488 : W := mkw 0x7d613ee07dda7804 0x2efac27dc0fbb4f0 0xffe1fff07ffffc67 0xefffc3ffe0fffff8

def z489 : W := mkw 0x7c0018406cc05000 0x02f8003080d980a0 0x7f0038707ff07c27 0xaefe0070e0ffe0f8

def z490 : W := mkw 0x2e69d855b8ebd692 0x1a5cd3b0ab71d7ad 0xefe1f87ff8ffffbe 0xffdfc3f0fff1ffff

def z491 : W := mkw 0xd79e83a847752923 0x51af3d07508eea52 0x171e078007700041 0x802e3c0f000ee000

def z492 : W := mkw 0x0020000074ca0003 0x0800400000e99400 0x0000000078000002 0x0000000000f00000

def z493 : W := mkw 0x0100022000100800 0x0002000440002010 0x0f00007000f01c20 0xa01e0000e001e038

def z494 : W := mkw 0x0000000000000000 0x0000000000000000 0xe0e0380f80000018 0x0dc1c0701f000000

def z495 : W := mkw 0x0000000000000000 0x0000000000000000 0x0800007000807c24 0x2e100000e00100f8

def z496 : W := mkw 0xffffdbfdffffffb3 0x5bffffb7fbffffff 0xffffffffffffffff 0xffffffffffffffff

def z497 : W := mkw 0xffff83a877ff2923 0x59ffff0750effe52 0xffffc7807fff8047 0xcbffff8f00ffff00

def z498 : W := mkw 0x2800104000000000 0x0050002080000000 0x6800387000000020 0x0cd00070e0000000

def z499 : W := mkw 0x0708822000000000 0xf00e110440000000 0x0700000000000000 0x000e000000000000

def z500 : W := mkw 0x2841000020820000 0x0850820000410400 0x0801c00000838000 0x0010038000010700

def z501 : W := mkw 0x010443bc0110ada0 0x400208877802215b 0x8801c7fc008ffff4 0x7f10038ff8011fff

def z502 : W := mkw 0x2b69da75b8bbdeb0 0x4a56d3b4eb7177bd 0xefe1f87ff8ffffbe 0xffdfc3f0fff1ffff

def z503 : W := mkw 0xd096258a03042100 0x01a12c4b14060842 0xf0fe3f8f870c63dd 0x5fe1fc7f1f0e18c7

def z504 : W := mkw 0x2f49926020f31806 0x3a5e9324c041e630 0x0f01c07000f39c20 0xa01e0380e001e738

def z505 : W := mkw 0x82fbc015922f8693 0x1905f7802b245f0d 0x80ffc00f800f8398 0x5101ff801f001f07

def z506 : W := mkw 0xffffffffffef630b 0xfdffffffffffdec6 0xffffffffffffe3ff 0xdfffffffffffffc7

def z507 : W := mkw 0xfdb63feadf0c6309 0x25fb6c7fd5be18c6 0xfffe3fffff0c63ff 0x5ffffc7ffffe18c7

def z508 : W := mkw 0x7d00126064d01804 0x22fa0024c0c9a030 0x7f0000707ff01c27 0xaafe0000e0ffe038

def z509 : W := mkw 0xfcb62d8affcc6309 0x05f96c5b15ff98c6 0xfffe3f8ffffc63df 0xdffffc7f1ffff8c7

def z510 : W := mkw 0xaafbd855baafd693 0x1b55f7b0ab755fad 0xe8fff87ff88fffbe 0x7fd1fff0fff11fff

def z511 : W := mkw 0xfefb9841feef5213 0x1bfdf73083fddea4 0xfffff803ffff800f 0xcbfffff007ffff00

def z512 : W := mkw 0x7f0cfffc6dd07804 0x66fe19fff8dba0f0 0xff1ffffc7ff07c77 0xaffe3ffff8ffe0f8

def z513 : W := mkw 0x000008008800d690 0x02000010011001ad 0x0000000000007f80 0x30000000000000ff

def z514 : W := mkw 0x2e49800000000000 0x105c930000000000 0x0f01c00000000000 0x001e038000000000

def z515 : W := mkw 0x0002008047042109 0x04000401008e0842 0x0000000007000001 0x00000000000e0000

def z516 : W := mkw 0x0100022000000000 0x0002000440000000 0x1f0007f000000060 0x0c3e000fe0000000

def z517 : W := mkw 0x28615855b88a5210 0x0a50c2b0ab7114a4 0xe8e1f87ff800003a 0x0dd1c3f0fff00000

def z518 : W := mkw 0xaafb800032af0003 0x1955f70000655e00 0xe8ffc000788f8006 0x4bd1ff8000f11f00

def z519 : W := mkw 0x030ec3bc0335ada0 0x40061d8778066b5b 0x1f1fc7f007f39c61 0xa03e3f8fe00fe738

def z520 : W := mkw 0x00615855980ad690 0x0a00c2b0ab3015ad 0x80e1f87f800fffb8 0x7501c3f0ff001fff

def z521 : W := mkw 0x82d9800000000000 0x1105b30000000000 0x80ffc00000000000 0x0101ff8000000000

def z522 : W := mkw 0x80b6098adf0c6309 0x05016c1315be18c6 0x80fe000fff0c639f 0x5301fc001ffe18c7

def z523 : W := mkw 0x7d003e606cc05004 0x26fa007cc0d980a0 0x7f003ff078000062 0x0cfe007fe0f00000

def z524 : W := mkw 0x7c61000074ca0000 0x08f8c20000e99400 0xffe1c0007fff8007 0xcbffc38000ffff00

def z525 : W := mkw 0xfed9800064c00000 0x11fdb30000c98000 0xffffc0007ff00007 0x8bffff8000ffe000

def z526 : W := mkw 0x7d047fff6dd07804 0xe6fa08fffedba0f0 0x7f003ffffff07c7f 0xaefe007fffffe0f8

def z527 : W := mkw 0x550026a045502804 0x24aa004d408aa050 0x1f0007f007f07c65 0xae3e000fe00fe0f8

def z528 : W := mkw 0x010026a001102804 0x2402004d40022050 0x0000078000000040 0x0000000f00000000

def z529 : W := mkw 0xd3bec3bc573dada1 0x41a77d8778ae7b5b 0xffffc7fc7ffffff7 0xffffff8ff8ffffff

def z530 : W := mkw 0x80d1000300000000 0x9101a20006000000 0x00e0000380000008 0x0001c00007000000

def z531 : W := mkw 0x28610800b88a4200 0x0850c21001711484 0xe8e1f80ff88fe39e 0x5fd1c3f01ff11fc7

def z532 : W := mkw 0xfffdff7fb88a5210 0xfbfffbfeff7114a4 0xfffffffff800007a 0x0dfffffffff00000

def z533 : W := mkw 0x2d0012e021d03804 0x225a0025c043a070 0x1f0007f007f07c65 0xae3e000fe00fe0f8

def z534 : W := mkw 0xfdf77fffffdeff9d 0x2ffbeeffffffbdff 0xffffffffffffffff 0xffffffffffffffff

def z535 : W := mkw 0xffffffff7fff7807 0xfffffffffefffef0 0xfffffffffffffc7f 0xeffffffffffffff8

def z536 : W := mkw 0x286759ddbb8ef790 0x0a50ceb3bb771def 0xf8ffffffff8fffff 0x7ff1ffffffff1fff

def z537 : W := mkw 0x28201840b8885200 0x02504030817110a4 0xe8e0387ff88c7fbe 0x7fd1c070fff118ff

def z538 : W := mkw 0x030e83a803352920 0x40061d0750066a52 0x1f1e07f007f07c65 0xae3e3c0fe00fe0f8

def z539 : W := mkw 0xd0962d8acf046309 0x05a12c5b159e08c6 0x101e3f8f870063d9 0x14203c7f1f0e00c7

def z540 : W := mkw 0xfed9800020e30002 0x19fdb3000041c600 0xffffc00000f38000 0x89ffff800001e700

def z541 : W := mkw 0x82dfc11f022585a0 0xd105bf823e044b0b 0x80ffc00f800f8398 0x5101ff801f001f07

def z542 : W := mkw 0xffddffff89006308 0xf5ffbbffff1200c6 0xffffffff800063f8 0x1dffffffff0000c7

def z543 : W := mkw 0xd490240200000000 0xb1a9204804000000 0x0000000000000000 0x0000000000000000

def z544 : W := mkw 0x7c00000064c00000 0x00f8000000c98000 0x6000000078000002 0x00c0000000f00000

def z545 : W := mkw 0xfefbc015f6ef8693 0x19fdf7802beddf0d 0xffffc00fffff839f 0xdbffff801fffff07

def z546 : W := mkw 0x0006419c0304a580 0x00000c833806094b 0x981fc7fc078ffff5 0x7f303f8ff80f1fff

def z547 : W := mkw 0xfcf13c43dc084209 0xb5f9e27887b81084 0x60e03803f800000a 0x00c1c07007f00000

def z548 : W := mkw 0xfcd13c436cc05004 0xb7f9a27886d980a0 0x60e03803f800000a 0x00c1c07007f00000

def z549 : W := mkw 0xd0b66d9edf0ce789 0x05a16cdb3dbe19cf 0xf8ffffffff8fffff 0x7ff1ffffffff1fff

def z550 : W := mkw 0xf8f73dcbff8e7319 0x0ff1ee7b97ff1ce6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z551 : W := mkw 0xfcf1000074ca0003 0x19f9e20000e99400 0x7fe000007ff00007 0x8affc00000ffe000

def z552 : W := mkw 0x0308c23400000000 0x4006118468000000 0x0f01c07000000020 0x001e0380e0000000

def z553 : W := mkw 0x28657ddfb98af798 0x0e50cafbbf7315ef 0xe8e1fffff88ffffe 0x7fd1c3fffff11fff

def z554 : W := mkw 0x010403a801102920 0x4002080750022052 0x0000078000000040 0x0000000f00000000

def z555 : W := mkw 0x2a6fd95dbaafd7b0 0x4a54dfb2bb755faf 0xe8fff87ff88fffbe 0x7fd1fff0fff11fff

def z556 : W := mkw 0x28611841b88a5210 0x0a50c230837114a4 0x68e03873f8807c2e 0x2ed1c070e7f100f8

def z557 : W := mkw 0xffffff7ffeefd693 0xfbfffffefffddfad 0xffffffffffffffff 0xffffffffffffffff

def z558 : W := mkw 0x284158558800d690 0x025082b0ab1001ad 0xe8e1f87f80007fb8 0x3dd1c3f0ff0000ff

def z559 : W := mkw 0x010603a803142900 0x00020c0750062852 0x9f1e07fc07fc7ff5 0xff3e3c0ff80ff8ff

def z560 : W := mkw 0x030ec3bc0335ada0 0x40061d8778066b5b 0x801fc7fc000ffff0 0x75003f8ff8001fff

def z561 : W := mkw 0xd2bead8adf2d6309 0x05a57d5b15be5ac6 0xffffff8fffffe3df 0xdfffffff1fffffc7

def z562 : W := mkw 0x7d223ee07fff7807 0x2efa447dc0fffef0 0x7f003ff07ffffc67 0xeefe007fe0fffff8

def z563 : W := mkw 0x0500022000500804 0x200a00044000a010 0x0700000000700000 0x800e00000000e000

def z564 : W := mkw 0xd2ffed9fdf0c6309 0xd5a5ffdb3fbe18c6 0xf0ffff8fff0c63df 0x5fe1ffff1ffe18c7

def z565 : W := mkw 0x0100527500000000 0xe00200a4ea000000 0x0000007000000020 0x00000000e0000000

def z566 : W := mkw 0x00002c0288004208 0x0400005805100084 0x0000380380000008 0x0000007007000000

def z567 : W := mkw 0xd698800000000000 0x11ad310000000000 0x171e000000000000 0x002e3c0000000000

def z568 : W := mkw 0xffddffff09107804 0xf7ffbbfffe1220f0 0xffffffff80007c78 0x2dffffffff0000f8

def z569 : W := mkw 0x7d007ef46dd0fc84 0x26fa00fde8dba1f9 0xff01fffc7ffffff7 0xfffe03fff8ffffff

def z570 : W := mkw 0x0000000000000000 0x0000000000000000 0x8801c000008f8004 0x4b10038000011f00

def z571 : W := mkw 0x0000008045502804 0x04000001008aa050 0x0000000007700001 0x80000000000ee000

def z572 : W := mkw 0x00220800feefd693 0x0a00441001fddfad 0x000000007fffff87 0xf200000000ffffff

def z573 : W := mkw 0x2b4fd3fd0335ada0 0x40569fa7fa066b5b 0xffffffff87fffffd 0xffffffffff0fffff

def z574 : W := mkw 0x0100366000000000 0x2002006cc0000000 0x00003ff000000060 0x0400007fe0000000

def z575 : W := mkw 0xd7dde73f00000000 0xf1afbbce7e000000 0x97ffc78f80000058 0x012fff8f1f000000

def z576 : W := mkw 0xd096258a47042109 0x05a12c4b148e0842 0xf0fe3f8f87000059 0x0de1fc7f1f0e0000

def z577 : W := mkw 0x0000080028805000 0x02000010005100a0 0x0000000078807c06 0x2200000000f100f8

def z578 : W := mkw 0xaefb800032ef0003 0x195df7000065de00 0x8fffc00000ff8000 0xc11fff800001ff00

def z579 : W := mkw 0x0000401400008480 0x0000008028000109 0x0000007c00007fb0 0x34000000f80000ff

def z580 : W := mkw 0x28615055308a0000 0x0850c2a0aa611400 0xe8e1f87ff88f803e 0x4fd1c3f0fff11f00

def z581 : W := mkw 0xffddff7f8800d690 0xf3ffbbfeff1001ad 0xffffffff80007ff8 0x3dffffffff0000ff

def z582 : W := mkw 0xd090240244000009 0x05a1204804880000 0x0000000000000000 0x0000000000000000

def z583 : W := mkw 0xfffdff7fdc084209 0xf5fffbfeffb81084 0xfffffffff800007a 0x0dfffffffff00000

def z584 : W := mkw 0xfcf15855fccad693 0x1bf9e2b0abf995ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z585 : W := mkw 0x829a800002250003 0x1105350000044a00 0x001e000000000000 0x00003c0000000000

def z586 : W := mkw 0x0249c01500000000 0xd00493802a000000 0x0001c00000000000 0x0000038000000000

def z587 : W := mkw 0x80b62d8a9b0c6309 0x05016c5b153618c6 0x80fe3f8f800c63d8 0x5501fc7f1f0018c7

def z588 : W := mkw 0xd0b6250a560c0001 0x01a16c4a14ac1800 0xf0fe3f8fff0c005f 0x4fe1fc7f1ffe1800

def z589 : W := mkw 0xfcf3000076ce0003 0x19f9e60000ed9c00 0xf0fe00007f0c0007 0x4be1fc0000fe1800

def z590 : W := mkw 0x80f7411f920e8799 0x0901ee823f241d0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z591 : W := mkw 0x0308c23400318ca0 0x4006118468006319 0x8f01c07c00ffffb4 0xff1e0380f801ffff

def z592 : W := mkw 0x0006018803042100 0x00000c0310060842 0x101e078007000041 0x00203c0f000e0000

def z593 : W := mkw 0xfefb800076ef0003 0x19fdf70000edde00 0x77fe00007f700003 0x80effc0000fee000

def z594 : W := mkw 0x0020000010080000 0x0000400000201000 0xe0e00000780c0006 0x4bc1c00000f01800

def z595 : W := mkw 0x55003ee04d507804 0x26aa007dc09aa0f0 0x17003ff007707c61 0xa42e007fe00ee0f8

def z596 : W := mkw 0xd69ea58a4765210b 0x15ad3d4b148eca42 0x171e078007700041 0x802e3c0f000ee000

def z597 : W := mkw 0x50202c80dd086200 0x04a0405901ba10c4 0xf0e03f8fff0c63df 0x5fe1c07f1ffe18c7

def z598 : W := mkw 0xd39ee7be4735ada9 0x45a73dcf7c8e6b5b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z599 : W := mkw 0x0004411f00000000 0xc00008823e000000 0x0000000f80000018 0x000000001f000000

def z600 : W := mkw 0x2841505520829490 0x0a5082a0aa410529 0x8801c07c008fffb4 0x7f100380f8011fff

def z601 : W := mkw 0x030e83a803352920 0x40061d0750066a52 0x9f1fc78007ff8045 0xcb3e3f8f000fff00

def z602 : W := mkw 0xd1b63feadf1c7b0d 0x27a36c7fd5be38f6 0xf0fe3fffff0c7fff 0x7fe1fc7ffffe18ff

def z603 : W := mkw 0xd0b62d8affdc7b0d 0x07a16c5b15ffb8f6 0xf0fe3f8ffffc7fdf 0xffe1fc7f1ffff8ff

def z604 : W := mkw 0x80b0000290080209 0x0101600005201004 0x00e0000380000008 0x0001c00007000000

def z605 : W := mkw 0xffffefbeffffefab 0x5dffffdf7dffffdf 0xffffffffffffffff 0xffffffffffffffff

def z606 : W := mkw 0x0041401500000000 0x000082802a000000 0x80e1c00f80000018 0x0101c3801f000000

def z607 : W := mkw 0x00002c8009006000 0x04000059001200c0 0x00003f8000006040 0x0400007f000000c0

def z608 : W := mkw 0x55002ea06dd07804 0x26aa005d40dba0f0 0x170007807ff07c47 0xa22e000f00ffe0f8

def z609 : W := mkw 0x030ec3bc03042100 0x40061d8778060842 0x9f1fc7fc070c63f5 0x5f3e3f8ff80e18c7

def z610 : W := mkw 0x2841104120821010 0x0a50822082410420 0x0000000000000000 0x0000000000000000

def z611 : W := mkw 0x2e49d05520e39492 0x1a5c93a0aa41c729 0x0f01c07000f39c20 0xa01e0380e001e738

def z612 : W := mkw 0x2841505500008480 0x005082a0aa000109 0xe8e1f87f808fffbc 0x7fd1c3f0ff011fff

def z613 : W := mkw 0xff9cb76a00000000 0xf1ff396ed4000000 0x7f1e3ff000000060 0x0cfe3c7fe0000000

def z614 : W := mkw 0x030ec3bc0335ada0 0x40061d8778066b5b 0x171e07fc07707ff1 0xb42e3c0ff80ee0ff

def z615 : W := mkw 0xffdff77f46650003 0xf1ffbfeefe8cca00 0xffffffff87700079 0x8dffffffff0ee000

def z616 : W := mkw 0x002208807fff7807 0x0e00441100fffef0 0x000000007ffffc07 0xe200000000fffff8

def z617 : W := mkw 0xfeff818877ef2103 0x19fdff0310efde42 0xffffc78c7fffe3d7 0xdfffff8f18ffffc7

def z618 : W := mkw 0xffffffffdf3defa9 0xf5ffffffffbe7bdf 0xffffffffffffffff 0xffffffffffffffff

def z619 : W := mkw 0x2b6fc3bc33bfada0 0x4856df8778677f5b 0xffffc7fc7ffffff7 0xffffff8ff8ffffff

def z620 : W := mkw 0x030efffc0b35fda4 0x66061dfff8166bfb 0x9f1ffffc07fffff5 0xff3e3ffff80fffff

def z621 : W := mkw 0x2841104100000000 0x0050822082000000 0x60e0380380000008 0x00c1c07007000000

def z622 : W := mkw 0xffdff77f022585a0 0xf1ffbfeefe044b0b 0xffffffff800f83f8 0x5dffffffff001f07

def z623 : W := mkw 0x50002c004c004000 0x04a0005800980080 0x6000380078000002 0x00c0007000f00000

def z624 : W := mkw 0x00062d8a8b046308 0x04000c5b151608c6 0x901e3f8f870c63dd 0x5f203c7f1f0e18c7

def z625 : W := mkw 0xf8b63dcaff8c7309 0x07f16c7b95ff18e6 0xf8fe3fffff8c7fff 0x7ff1fc7fffff18ff

def z626 : W := mkw 0xd0b6258ad70c2309 0x05a16c4b15ae1846 0x90fe078f870c03d9 0x5121fc0f1f0e1807

def z627 : W := mkw 0xffdff7ff03352920 0xf1ffbfeffe066a52 0xffffffff87700079 0x8dffffffff0ee000

def z628 : W := mkw 0x0000000000000000 0x0000000000000000 0x1f00000007f00005 0x8a3e0000000fe000

def z629 : W := mkw 0x0208c014002184a0 0x4004118028004309 0x0001c00000038000 0x0000038000000700

def z630 : W := mkw 0xfe9a800066e50003 0x11fd350000cdca00 0x7f1e00007ff00007 0x8afe3c0000ffe000

def z631 : W := mkw 0x2861585598084200 0x0050c2b0ab301084 0xe8e1f87ff80c63be 0x5fd1c3f0fff018c7

def z632 : W := mkw 0x82fb8000122f0003 0x1905f70000245e00 0x9fffc00007ff8005 0xcb3fff80000fff00

def z633 : W := mkw 0xfcf13c43b88a5210 0xbbf9e278877114a4 0x60e03803f800000a 0x00c1c07007f00000

def z634 : W := mkw 0xd79ca7aa45502804 0xf5af394f548aa050 0x171e078007700041 0x802e3c0f000ee000

def z635 : W := mkw 0xfffdf77f900a8690 0xf9fffbeeff20150d 0xffffffff800f83f8 0x5dffffffff001f07

def z636 : W := mkw 0x570ee7bc4775ada4 0x64ae1dcf788eeb5b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z637 : W := mkw 0x020ac01402258480 0x0004158028044b09 0x9f1fc07c07ffffb5 0xff3e3f80f80fffff

def z638 : W := mkw 0x29655bfdb99affb0 0x4a52cab7fb7335ff 0xe8e1fffff88ffffe 0x7fd1c3fffff11fff

def z639 : W := mkw 0xd1b66fbedf1cefa9 0x45a36cdf7dbe39df 0xf0fe3fffff0c7fff 0x7fe1fc7ffffe18ff

def z640 : W := mkw 0x000601880335ada0 0x00000c0310066b5b 0x901e078c07ffffd5 0xff203c0f180fffff

def z641 : W := mkw 0x7d003e606cd05804 0x26fa007cc0d9a0b0 0x6f00387078f01c22 0xa0de0070e0f1e038

def z642 : W := mkw 0x2f0ed3fc23f5bda4 0x625e1da7f847eb7b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z643 : W := mkw 0x0308822000310820 0x4006110440006210 0x0700000000700000 0x800e00000000e000

def z644 : W := mkw 0x2f49d27520d01804 0xf25e93a4ea41a030 0x0f01c07000f01c20 0xa01e0380e001e038

def z645 : W := mkw 0x7f49fef56dd07804 0xf6fe93fdeadba0f0 0x7f01fff07ff07c67 0xaefe03ffe0ffe0f8

def z646 : W := mkw 0xfefffddfffeff79b 0x1ffdfffbbfffdfef 0xffffffffffffffff 0xffffffffffffffff

def z647 : W := mkw 0x55002ea04d506804 0x24aa005d409aa0d0 0x77003f807f706047 0x8eee007f00fee0c0

def z648 : W := mkw 0x82ffc11f122f0003 0xd905ff823e245e00 0x80ffc00f800f8018 0x4101ff801f001f00

def z649 : W := mkw 0x030ef7ff0335ada0 0xe0061deffe066b5b 0x9f1fffff87fffffd 0xff3e3fffff0fffff

def z650 : W := mkw 0x0000401400008480 0x0000008028000109 0x8001c00c000f8390 0x5100038018001f07

def z651 : W := mkw 0xfefbc01476ef8483 0x19fdf78028eddf09 0xffffc07c7fffffb7 0xffffff80f8ffffff

def z652 : W := mkw 0xd3beafaadf3d6b29 0x45a77d5f55be7ad6 0xf7fe3f8fff7c63df 0xdfeffc7f1ffef8c7

def z653 : W := mkw 0xfffff77f920c0309 0xf1ffffeeff241806 0xffffffff800c03f8 0x5dffffffff001807

def z654 : W := mkw 0x7c00000000000000 0x00f8000000000000 0x7f00000000000000 0x08fe000000000000

def z655 : W := mkw 0x00614815b88ad690 0x0a00c2902b7115ad 0x80e1c00ff88fff9e 0x7301c3801ff11fff

def z656 : W := mkw 0xf8f57d5fb88ad690 0x0bf1eafabf7115ad 0xf8fffffff88ffffe 0x7ff1fffffff11fff

def z657 : W := mkw 0xffdff7ff47042109 0xf5ffbfeffe8e0842 0xffffffff87000079 0x0dffffffff0e0000

def z658 : W := mkw 0x0020080098084200 0x0000401001301084 0x60e03803f800000a 0x00c1c07007f00000

def z659 : W := mkw 0x7d063fe86fd47904 0x26fa0c7fd0dfa8f2 0xff1e3ffc7ffc7ff7 0xfffe3c7ff8fff8ff

def z660 : W := mkw 0xd79ea7aa47042109 0xf5af3d4f548e0842 0x171e078007000041 0x002e3c0f000e0000

def z661 : W := mkw 0xffddff7f28805000 0xf3ffbbfefe5100a0 0xfffffffff8807c7e 0x2ffffffffff100f8

def z662 : W := mkw 0x0041401500028490 0x080082802a000509 0x0001c00000038000 0x0000038000000700

def z663 : W := mkw 0x2d003ee029d07804 0x265a007dc053a0f0 0x0f003ff000f07c60 0xa41e007fe001e0f8

def z664 : W := mkw 0x5000000044000000 0x00a0000000880000 0x700000007f000007 0x0ae0000000fe0000

def z665 : W := mkw 0xd79aa6a047752807 0x35af354d408eea50 0x171e078007700041 0x802e3c0f000ee000

def z666 : W := mkw 0x00200000900a8690 0x080040000120150d 0x00000000000f8380 0x5000000000001f07

def z667 : W := mkw 0xd0b20880df0c6309 0x05a1641101be18c6 0xf0fe00007f0c6387 0x5be1fc0000fe18c7

def z668 : W := mkw 0xd0b62d0ade0c4309 0x05a16c5a15bc1886 0xe0fe380ff80c039a 0x51c1fc701ff01807

def z669 : W := mkw 0x2f4dd37d00000000 0xf05e9ba6fa000000 0x9f1fc7fc00000070 0x0d3e3f8ff8000000

def z670 : W := mkw 0xd6fb8000566f0003 0x19adf70000acde00 0x97ffc000077f8001 0xc12fff80000eff00

def z671 : W := mkw 0x530eefbc4f35eda0 0x44a61ddf789e6bdb 0xff1ffffc7ffffff7 0xfffe3ffff8ffffff

def z672 : W := mkw 0x0000000000000000 0x0000000000000000 0x8000000c000c6394 0x5f000000180018c7

def z673 : W := mkw 0xd0b02c02dc084209 0x05a1605805b81084 0xe0e0380ff80c639e 0x5fc1c0701ff018c7

def z674 : W := mkw 0x7c003cc06dd07804 0x26f8007980dba0f0 0x600038007ff07c07 0xa2c0007000ffe0f8

def z675 : W := mkw 0xfefb8800feef4203 0x19fdf71001fdde84 0xfffff80fffffe39f 0xdffffff01fffffc7

def z676 : W := mkw 0xfffbd27576ef0003 0xf9fff7a4eaedde00 0xffffc0707fff8027 0xcbffff80e0ffff00

def z677 : W := mkw 0x2b0edbfc2bb5fda0 0x42561db7f8576bfb 0xff1ffffc7ffffff7 0xfffe3ffff8ffffff

def z678 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0x1f1fc7f000000060 0x003e3f8fe0000000

def z679 : W := mkw 0x28610800b88ad690 0x0a50c210017115ad 0xe8e1c000788fff86 0x7bd1c38000f11fff

def z680 : W := mkw 0xfedb800002250000 0x11fdb70000044a00 0xffffc00007ff8005 0xcbffff80000fff00

def z681 : W := mkw 0x2800104020801000 0x0250002080410020 0x0800007000801c20 0x20100000e0010038

def z682 : W := mkw 0x8096010a02040109 0x01012c0214040802 0x001e000000000000 0x00003c0000000000

def z683 : W := mkw 0x00220000122f0003 0x0800440000245e00 0x00000000000f8000 0x4000000000001f00

def z684 : W := mkw 0x030eefbe8b35efa8 0x44061ddf7d166bdf 0x9f1fffff87fffffd 0xff3e3fffff0fffff

def z685 : W := mkw 0xd1b67fffdf0c6309 0xe5a36cffffbe18c6 0xf0fe3fffff0c63ff 0x5fe1fc7ffffe18c7

def z686 : W := mkw 0xd0b0000054080001 0x01a1600000a81000 0x60e0000078000002 0x00c1c00000f00000

def z687 : W := mkw 0x00220880df0c6309 0x0400441101be18c6 0xe0e0380fff0c639f 0x5fc1c0701ffe18c7

def z688 : W := mkw 0xfefbd05576ef0003 0x19fdf7a0aaedde00 0xfffff87fffff803f 0xcffffff0ffffff00

def z689 : W := mkw 0x020a800002250000 0x0004150000044a00 0x171e000007700001 0x802e3c00000ee000

def z690 : W := mkw 0x030ec3bc0335ada0 0x40061d8778066b5b 0x971fc78c077f83d1 0xd12e3f8f180eff07

def z691 : W := mkw 0xfef98000308a0000 0x19fdf30000611400 0xffffc000788f8006 0x4bffff8000f11f00

def z692 : W := mkw 0x2863000076ef0003 0x0850c60000edde00 0xe8e1c0007fff8007 0xcbd1c38000ffff00

def z693 : W := mkw 0xfffbfef5fffffe97 0x3ffff7fdebfffffd 0xffffffffffffffff 0xffffffffffffffff

def z694 : W := mkw 0xfffba6a077ff2807 0x3dfff74d40effe50 0xffffc7807fff8047 0xcbffff8f00ffff00

def z695 : W := mkw 0x7d203ee0fddafe94 0x2efa407dc1fbb5fd 0x7f003ff07fffffe7 0xfefe007fe0ffffff

def z696 : W := mkw 0xfbffffffffbfffb9 0x4ff7ffffffff7fff 0xffffffffffffffff 0xffffffffffffffff

def z697 : W := mkw 0x000208806ff5fda4 0x0600041100dfebfb 0x000000007fffff87 0xf200000000ffffff

def z698 : W := mkw 0x020ec19c0325a5a0 0x40041d8338064b4b 0x901fc78c070fe3d5 0x5f203f8f180e1fc7

def z699 : W := mkw 0xfeffc11c76ef85a3 0x59fdff8238eddf0b 0xffffc00c7fff8397 0xdbffff8018ffff07

def z700 : W := mkw 0x000008006cc05004 0x0600001000d980a0 0x0000000078000002 0x0000000000f00000

def z701 : W := mkw 0x2b6ddb7db88ad690 0x4a56dbb6fb7115ad 0xfffffffff88ffffe 0x7ffffffffff11fff

def z702 : W := mkw 0x0002000046650003 0x00000400008cca00 0x0000000007700001 0x80000000000ee000

def z703 : W := mkw 0xffd9bee06dd07804 0x37ffb37dc0dba0f0 0xfffffff07ff07c67 0xafffffffe0ffe0f8

def z704 : W := mkw 0xfcf13c407cca5007 0x3ff9e27880f994a0 0x60e0380078000002 0x00c1c07000f00000

def z705 : W := mkw 0xd69a800046650003 0x11ad3500008cca00 0x9f1fc00007ff8005 0xcb3e3f80000fff00

def z706 : W := mkw 0xd0942d8a4d006000 0x05a1285b149a00c0 0xf0fe3f8fff00605f 0x0fe1fc7f1ffe00c0

def z707 : W := mkw 0x002058559808d690 0x020040b0ab3011ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z708 : W := mkw 0x01045bfc0910fda0 0x420208b7f81221fb 0x00003ffc00007ff0 0x3400007ff80000ff

def z709 : W := mkw 0x00220880ffbfffb9 0x0e00441101ff7fff 0x000000007fffff87 0xf200000000ffffff

def z710 : W := mkw 0x2f49d27520b39cb0 0xfa5e93a4ea416739 0x0f01c07000f39c20 0xa01e0380e001e738

def z711 : W := mkw 0xd29ca50a00000000 0x01a5394a14000000 0xffffff8f80000058 0x0dffffff1f000000

def z712 : W := mkw 0x2b49d27520829490 0x4a5693a4ea410529 0x0f01c07000839c20 0x201e0380e0010738

def z713 : W := mkw 0xfeddf55f00000000 0x11fdbbeabe000000 0xffffffff80000078 0x0dffffffff000000

def z714 : W := mkw 0xd094755f00000000 0x01a128eabe000000 0xf0fe3fff80000078 0x0de1fc7fff000000

def z715 : W := mkw 0x83fbbee01b3f7807 0x3f07f77dc0367ef0 0x80fffff0000ffc60 0x6501ffffe0001ff8

def z716 : W := mkw 0xfefb800076ef0003 0x19fdf70000edde00 0xffffc00c7fffe397 0xdfffff8018ffffc7

def z717 : W := mkw 0x7d003ee06dd07804 0x26fa007dc0dba0f0 0x7f003ff07ff01c63 0xa0fe007fe0ffe038

def z718 : W := mkw 0x28615855b88ad690 0x0a50c2b0ab7115ad 0xffe1f87fffffffbf 0xffffc3f0ffffffff

def z719 : W := mkw 0xff9cb76a00000000 0xf1ff396ed4000000 0xfffe3fff80000078 0x0dfffc7fff000000

def z720 : W := mkw 0xfefb800076ef0003 0x19fdf70000edde00 0xfffff80fffff801f 0xcffffff01fffff00

def z721 : W := mkw 0xadb6136ab2dc1b0d 0x235b6c26d565b836 0x8ffe007f80fc1fb8 0xf11ffc00ff01f83f

def z722 : W := mkw 0xd494250a00000000 0xb1a9284a14000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z723 : W := mkw 0xd79ea7aa47352929 0xf5af3d4f548e6a52 0x171e078007700041 0x802e3c0f000ee000

def z724 : W := mkw 0x556166b5d55aae94 0x2caac2cd6baab55d 0x97e1c78f877f83d9 0xd12fc38f1f0eff07

def z725 : W := mkw 0x022ec11c922d87a9 0x40045d8239245b0f 0x801fc00c000f8390 0x51003f8018001f07

def z726 : W := mkw 0xfefbb44076ef0003 0x39fdf76880edde00 0xfffff8007fff8007 0xcbfffff000ffff00

def z727 : W := mkw 0xd3b8ee36dc39cea9 0x45a771dc6db8739d 0x6fe1f873f8f39c2a 0xa0dfc3f0e7f1e738

def z728 : W := mkw 0xd594272a00000000 0x21ab284e54000000 0xf7fe3f8f80000058 0x0deffc7f1f000000

def z729 : W := mkw 0xd3ddf77f00000000 0xf1a7bbeefe000000 0xf0ffffff80000078 0x0de1ffffff000000

def z730 : W := mkw 0xfefb800376ef0003 0x99fdf70006edde00 0xffffc003ffff800f 0xcbffff8007ffff00

def z731 : W := mkw 0x2c615855b8cad694 0x2a58c2b0ab7195ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z732 : W := mkw 0xd7ddf77f00000000 0xf1afbbeefe000000 0x97ffffff80000078 0x052fffffff000000

def z733 : W := mkw 0x82bec11c122d85a1 0x41057d8238245b0b 0x80ffc00c000f8390 0x5101ff8018001f07

def z734 : W := mkw 0x7e6b800076ef0000 0x08fcd70000edde00 0xffffc0007fff8007 0xcbffff8000ffff00

def z735 : W := mkw 0x2e4dad8aa9e3630a 0x1c5c9b5b1553c6c6 0x0f01ff8f80f3e3d8 0x941e03ff1f01e7c7

def z736 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0xffffffff87f0007d 0x8fffffffff0fe000

def z737 : W := mkw 0xd2fb8000562f0003 0x19a5f70000ac5e00 0xffffc0007fff8007 0xcbffff8000ffff00

def z738 : W := mkw 0xd0b42d8add086200 0x05a1685b15ba10c4 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z739 : W := mkw 0x030a82a00335ada0 0x0006150540066b5b 0x9f1fc7f007ffffe5 0xff3e3f8fe00fffff

def z740 : W := mkw 0xfdf543bc75daada3 0x59fbea8778ebb55b 0x60e007fc78007ff2 0x34c1c00ff8f000ff

def z741 : W := mkw 0xffddf77f20800000 0xf1ffbbeefe410000 0xfffffffff880007e 0x0ffffffffff10000

def z742 : W := mkw 0x030ec3bc0335ada0 0x40061d8778066b5b 0xffffffff87fffffd 0xffffffffff0fffff

def z743 : W := mkw 0xfcd5354b00000000 0xb1f9aa6a96000000 0x70fe3f8380000048 0x00e1fc7f07000000

def z744 : W := mkw 0xd4b62d8adf4c6309 0x05a96c5b15be98c6 0xf7fe3f8fff7c63df 0xdfeffc7f1ffef8c7

def z745 : W := mkw 0x82ffc11f922f8693 0xd905ff823f245f0d 0x80ffc00f800f8398 0x5101ff801f001f07

def z746 : W := mkw 0xffddf77f00100800 0xf1ffbbeefe002010 0xffffffff80f01c78 0xadffffffff01e038

def z747 : W := mkw 0xfed9800064e30002 0x19fdb30000c9c600 0xffffc0007ff38007 0x8bffff8000ffe700

def z748 : W := mkw 0x7d003ee36dd07804 0xa6fa007dc6dba0f0 0x7f003ff3fff07c6f 0xaefe007fe7ffe0f8

def z749 : W := mkw 0x2d221ae0ffdc7b0d 0x265a4435c1ffb8f6 0x0f0000707ffc7fa7 0xf21e0000e0fff8ff

def z750 : W := mkw 0x7e2a800076ef0003 0x08fc550000edde00 0xff1fc0007fff8007 0xcbfe3f8000ffff00

def z751 : W := mkw 0x28615055308a8480 0x0850c2a0aa611509 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z752 : W := mkw 0x7d003ee0edd07b0c 0x26fa007dc1dba0f6 0x7f003ff07ff07fe7 0xbefe007fe0ffe0ff

def z753 : W := mkw 0x2b6f9be9bbbf7b30 0x4a56df37d3777ef6 0x77fe3f83ff70004b 0x80effc7f07fee000

def z754 : W := mkw 0x82ffc11f922f87b9 0x4905ff823f245f0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z755 : W := mkw 0xfdd13ee06dd07804 0x37fba27dc0dba0f0 0x7fe03ff07ff07c67 0xaeffc07fe0ffe0f8

def z756 : W := mkw 0x2f6bdaf5df0c6309 0xf45ed7b5ebbe18c6 0x0f01c0707f0c63a7 0x521e0380e0fe18c7

def z757 : W := mkw 0xd0b22c80df0c6201 0x05a1645901be18c4 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z758 : W := mkw 0xffddf77f44400003 0xf1ffbbeefe888000 0xffffffff80000078 0x0dffffffff000000

def z759 : W := mkw 0x7d003ee06dd07804 0x26fa007dc0dba0f0 0x77003ff07f707c63 0xa4ee007fe0fee0f8

def z760 : W := mkw 0xffddf77f20c20002 0xf9ffbbeefe418400 0xffffffff80000078 0x0dffffffff000000

def z761 : W := mkw 0xffddf77f00101804 0xf3ffbbeefe002030 0xffffffff80001c78 0x2dffffffff000038

def z762 : W := mkw 0x00260988df0c6309 0x04004c1311be18c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z763 : W := mkw 0x7d003ee1edd07a14 0x26fa007dc3dba0f4 0x7f003ff3fff07c6f 0xaefe007fe7ffe0f8

def z764 : W := mkw 0x28615855b88ad690 0x0a50c2b0ab7115ad 0xe0e1f87ff80fffba 0x75c1c3f0fff01fff

def z765 : W := mkw 0x00220880ffeff79b 0x0e00441101ffdfef 0x000000007fffff87 0xf200000000ffffff

def z766 : W := mkw 0x510002a045102800 0x00a20005408a2050 0x7f0007f07ff07c67 0xaefe000fe0ffe0f8

def z767 : W := mkw 0x00220880ffdeff9d 0x0e00441101ffbdff 0x000000007fffff87 0xf200000000ffffff

def z768 : W := mkw 0xfd903ee06dd07807 0x37fb207dc0dba0f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z769 : W := mkw 0x00262d8a9b0c6308 0x04004c5b153618c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z770 : W := mkw 0x030cc33c00000000 0x4006198678000000 0xffffffff80000078 0x0dffffffff000000

def z771 : W := mkw 0x82ddc99f6dd07804 0xd705bb933edba0f0 0x80ffc00ffff07c1f 0xa301ff801fffe0f8

def z772 : W := mkw 0xd39cf77f00000000 0xe1a739eefe000000 0xffffffff80000078 0x0dffffffff000000

def z773 : W := mkw 0xd79ea7aa4775290f 0x35af3d4f548eea52 0x171e078007700041 0x802e3c0f000ee000

def z774 : W := mkw 0x01044bbc0910fda4 0x46020897781221fb 0x000007fc00007ff0 0x3400000ff80000ff

def z775 : W := mkw 0xd79ea7aa4775292d 0x65af3d4f548eea52 0x171e078007700041 0x802e3c0f000ee000

def z776 : W := mkw 0xfd903ee06dd07804 0x27fb207dc0dba0f0 0xfffe3ff07ff07c67 0xaffffc7fe0ffe0f8

def z777 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0xe0ffffff80000078 0x05c1ffffff000000

def z778 : W := mkw 0xffddf77f20c00000 0xf1ffbbeefe418000 0xffffffff80f00078 0x8dffffffff01e000

def z779 : W := mkw 0xffddf77f20f38ca2 0xf9ffbbeefe41e719 0xffffffff80f39c78 0xadffffffff01e738

def z780 : W := mkw 0x2d001ae029d07804 0x225a0035c053a0f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z781 : W := mkw 0x00220880df2de7a9 0x0400441101be5bcf 0x000000007f0fe387 0x5200000000fe1fc7

def z782 : W := mkw 0x7f4df77d00000000 0x60fe9beefa000000 0xffffffff80000078 0x0dffffffff000000

def z783 : W := mkw 0xfdd5376b00000000 0xb1fbaa6ed6000000 0xfffe3fff80000078 0x0dfffc7fff000000

def z784 : W := mkw 0x2845515d00000000 0x00508aa2ba000000 0xf8ffffff80000078 0x0df1ffffff000000

def z785 : W := mkw 0x01047fff8910ffb8 0x460208ffff1221ff 0x00003fff80007ff8 0x3400007fff0000ff

def z786 : W := mkw 0xf8d5354b00000000 0x01f1aa6a96000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z787 : W := mkw 0xffddf77f20d29c94 0xfbffbbeefe41a539 0xffffffff80f39c78 0xadffffffff01e738

def z788 : W := mkw 0xfefba40276ef0003 0xb9fdf74804edde00 0xffffc0007fff8007 0xcbffff8000ffff00

def z789 : W := mkw 0xffddf77f20c01004 0xf3ffbbeefe418020 0xffffffff80000078 0x0dffffffff000000

def z790 : W := mkw 0x286158559808c680 0x0050c2b0ab30118d 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z791 : W := mkw 0xd79cf77f00000000 0xf1af39eefe000000 0xf7fe3fff80000078 0x0deffc7fff000000

def z792 : W := mkw 0x7d0012e065d03804 0x22fa0025c0cba070 0x7f0007f07ff07c67 0xaefe000fe0ffe0f8

def z793 : W := mkw 0xfedda50a20e30002 0x19fdbb4a1441c600 0xffffff8f80f38058 0x8dffffff1f01e700

def z794 : W := mkw 0x2d001ae06dd07804 0x265a0035c0dba0f0 0x1f0007f07ff07c67 0xae3e000fe0ffe0f8

def z795 : W := mkw 0xffddf77f20829490 0xfbffbbeefe410529 0xffffffff808ffffc 0x7fffffffff011fff

def z796 : W := mkw 0xf8d775df6786b599 0x0ff1aeebbecf0d6b 0x181fc7f007839c61 0x20303f8fe00f0738

def z797 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0xffffffff800c63fc 0x5fffffffff0018c7

def z798 : W := mkw 0x022a800032af0000 0x0804550000655e00 0x9f1fc0007fff8007 0xcb3e3f8000ffff00

def z799 : W := mkw 0xfcd334c30335ada0 0xb1f9a66986066b5b 0x60e0380387ffff8d 0xf2c1c070070fffff

def z800 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0xffffffff80807c7c 0x2fffffffff0100f8

def z801 : W := mkw 0x00220880ffffefab 0x0c00441101ffffdf 0x000000007fffff87 0xf200000000ffffff

def z802 : W := mkw 0x2b4dd37d20b39cb0 0x4a569ba6fa416739 0xffffffff80f39c78 0xadffffffff01e738

def z803 : W := mkw 0x01000aa029907800 0x02020015405320f0 0x1f0007f07ff07c67 0xae3e000fe0ffe0f8

def z804 : W := mkw 0xfefba40076ef0007 0x3dfdf74800edde00 0xffffc0007fff8007 0xcbffff8000ffff00

def z805 : W := mkw 0xd7bcaf2ab88ad690 0xfbaf795e557115ad 0x171e0780788fffc6 0x722e3c0f00f11fff

def z806 : W := mkw 0xffddb76b00000000 0xf1ffbb6ed6000000 0xffffff8380000048 0x09ffffff07000000

def z807 : W := mkw 0x00220880df3d6b29 0x0400441101be7ad6 0x000000007f7c6387 0xd200000000fef8c7

def z808 : W := mkw 0xd0b62d8adf0c6309 0x05a16c5b15be18c6 0xfffe3f8ffffc63df 0xdffffc7f1ffff8c7

def z809 : W := mkw 0xfeddf55f00000000 0xf1fdbbeabe000000 0xf0ffff8f80000058 0x0de1ffff1f000000

def z810 : W := mkw 0x7d413ee06dd27806 0x3efa827dc0dba4f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z811 : W := mkw 0xfefb8000f6ef0203 0x19fdf70001edde04 0xffffc00fffff839f 0xdbffff801fffff07

def z812 : W := mkw 0x7d003e606cc05000 0x22fa007cc0d980a0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z813 : W := mkw 0xfefba40276ef0003 0x19fdf74804edde00 0xfffff803ffff800f 0xcbfffff007ffff00

def z814 : W := mkw 0x00220880ffffffb3 0x0a00441101ffffff 0x000000007fffff87 0xf200000000ffffff

def z815 : W := mkw 0xffddf77f20f19ca4 0xf3ffbbeefe41e339 0xffffffff80f39c78 0xadffffffff01e738

def z816 : W := mkw 0xfd94376a20d01804 0x23fb286ed441a030 0xfffe3fff80f01c78 0xadfffc7fff01e038

def z817 : W := mkw 0x82ffc11f922d87a9 0xd105ff823f245b0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z818 : W := mkw 0xfedb800066e70003 0x19fdb70000cdce00 0x7f1fc0007ff38007 0x8afe3f8000ffe700

def z819 : W := mkw 0x0126777f76ef0003 0xe8024ceefeedde00 0x00003fffffff807f 0xc600007fffffff00

def z820 : W := mkw 0xd194272a00000000 0x01a3284e54000000 0xfffe3fff80000078 0x0dfffc7fff000000

def z821 : W := mkw 0xffd9f67500000000 0x31ffb3ecea000000 0xffffffff80000078 0x0dffffffff000000

def z822 : W := mkw 0x520a800046250000 0x00a41500008c4a00 0xff1fc0007fff8007 0xcbfe3f8000ffff00

def z823 : W := mkw 0x7d413ee16dd07804 0x26fa827dc2dba0f0 0x7fe03ff3fff07c6f 0xaeffc07fe7ffe0f8

def z824 : W := mkw 0xffddf77f00318ca0 0xf1ffbbeefe006319 0xffffffff80fffffc 0xffffffffff01ffff

def z825 : W := mkw 0xfd903ee26dd0780d 0x27fb207dc4dba0f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z826 : W := mkw 0x00614815980ac690 0x0800c2902b30158d 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z827 : W := mkw 0x022a8000562d0001 0x0004550000ac5a00 0x9f1fc0007fff8007 0xcb3e3f8000ffff00

def z828 : W := mkw 0x00220880df1c7b0d 0x0600441101be38f6 0x000000007f0c7f87 0x7200000000fe18ff

def z829 : W := mkw 0x79003ee06d907800 0x06f2007dc0db20f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z830 : W := mkw 0xd4b62d8adf0c6309 0xb5a96c5b15be18c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z831 : W := mkw 0xd79ea7aa4775292b 0x55af3d4f548eea52 0x171e078007700041 0x802e3c0f000ee000

def z832 : W := mkw 0x82fb800076ef0003 0x1905f70000edde00 0x9fffc0007fff8007 0xcb3fff8000ffff00

def z833 : W := mkw 0x00220880bb8ef790 0x0a00441101771def 0x000000007f8fff87 0x7200000000ff1fff

def z834 : W := mkw 0xffddf77f00108ca0 0xf1ffbbeefe002119 0xffffffff80001c78 0x2dffffffff000038

def z835 : W := mkw 0xfcf3000076ce0001 0x09f9e60000ed9c00 0xffffc0007fff8007 0xcbffff8000ffff00

def z836 : W := mkw 0x030cc3bc0110ac80 0x4006198778022159 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z837 : W := mkw 0x7d003ee04d106800 0x24fa007dc09a20d0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z838 : W := mkw 0xf8d5250a00000000 0x01f1aa4a14000000 0xf8ffff8f80000058 0x0df1ffff1f000000

def z839 : W := mkw 0x7d003ee06dd07804 0x26fa007dc0dba0f0 0x1f0007f07ff07c67 0xa23e000fe0ffe0f8

def z840 : W := mkw 0x01047fff8910ff9c 0x260208ffff1221ff 0x00003fff80007ff8 0x3400007fff0000ff

def z841 : W := mkw 0xd79ce73e00000000 0xf1af39ce7c000000 0xffffffff80000078 0x0dffffffff000000

def z842 : W := mkw 0xd29ce51e00000000 0x41a539ca3c000000 0xf0ffff8f80000058 0x0de1ffff1f000000

def z843 : W := mkw 0xabddf77f00000000 0xf157bbeefe000000 0xe8ffffff80000078 0x0dd1ffffff000000

def z844 : W := mkw 0xffddf77f44400004 0xf5ffbbeefe888000 0xffffffff80000078 0x0dffffffff000000

def z845 : W := mkw 0x55002ea04d506804 0x24aa005d409aa0d0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z846 : W := mkw 0x7d0026a065d02804 0x24fa004d40cba050 0x7f0007f07ff07c67 0xaefe000fe0ffe0f8

def z847 : W := mkw 0xfc94354a00000000 0x21f9286a94000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z848 : W := mkw 0xffddf77f20801000 0xf3ffbbeefe410020 0xffffffff80801c78 0x2dffffffff010038

def z849 : W := mkw 0xd69ca50a00000000 0x11ad394a14000000 0xf7fe3f8f80000058 0x0deffc7f1f000000

def z850 : W := mkw 0x00220880df6d630b 0x0400441101bedac6 0x000000007f7c6387 0xd200000000fef8c7

def z851 : W := mkw 0x00220880ffcc730d 0x0600441101ff98e6 0x000000007f0c6387 0x5200000000fe18c7

def z852 : W := mkw 0x00220880df5c6b0d 0x0400441101beb8d6 0x000000007f7c6387 0xd200000000fef8c7

def z853 : W := mkw 0xf8d5755f20829490 0x0bf1aaeabe410529 0xf8ffffff80839c78 0x2df1ffffff010738

def z854 : W := mkw 0x7d413ee16dd27814 0x2efa827dc2dba4f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z855 : W := mkw 0x55002ea06dd07804 0x26aa005d40dba0f0 0x1f0007f07ff07c67 0xae3e000fe0ffe0f8

def z856 : W := mkw 0x2f49d27520f39c96 0x3a5e93a4ea41e739 0x0f01c07000f39c20 0xa01e0380e001e738

def z857 : W := mkw 0x2f49d27520d29c94 0xfa5e93a4ea41a539 0x0f01c07000f39c20 0xa01e0380e001e738

def z858 : W := mkw 0x01047fff0910fda4 0xe60208fffe1221fb 0x00003fff80007ff8 0x3400007fff0000ff

def z859 : W := mkw 0xffdda72a00000000 0xf1ffbb4e54000000 0xffffff8f80000058 0x0dffffff1f000000

def z860 : W := mkw 0x00220880df0ce789 0x0400441101be19cf 0x000000007f8fff87 0x7200000000ff1fff

def z861 : W := mkw 0xffddf77f00008480 0xf1ffbbeefe000109 0xffffffff800f83f8 0x5dffffffff001f07

def z862 : W := mkw 0xfcd5250a00000000 0x11f9aa4a14000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z863 : W := mkw 0x83ddf77f00000000 0xf107bbeefe000000 0x9fffffff80000078 0x0d3fffffff000000

def z864 : W := mkw 0xffddf77f00008480 0xf1ffbbeefe000109 0xffffffff80839c78 0x2dffffffff010738

def z865 : W := mkw 0xd69ad855ce65d693 0x13ad35b0ab9ccbad 0x171e387f87707fb9 0xb42e3c70ff0ee0ff

def z866 : W := mkw 0xd0b62d8adf1c7b0d 0x07a16c5b15be38f6 0xf0fe3f8fff0c7fdf 0x7fe1fc7f1ffe18ff

def z867 : W := mkw 0xfefb800076ef0003 0x19fdf70000edde00 0xffffc0707ffffc27 0xefffff80e0fffff8

def z868 : W := mkw 0xd79ca72a00000000 0xf1af394e54000000 0x77fe3f8380000048 0x00effc7f07000000

def z869 : W := mkw 0x7d003ee2edd07a0c 0x26fa007dc5dba0f4 0x7f003ff3fff07c6f 0xaefe007fe7ffe0f8

def z870 : W := mkw 0xfcf13c43fcca5214 0xbff9e27887f994a4 0x60e03803f800000a 0x00c1c07007f00000

def z871 : W := mkw 0x7d00366064d01804 0x22fa006cc0c9a030 0x7f003ff07ff01c67 0xaefe007fe0ffe038

def z872 : W := mkw 0x2a6b800076ef0003 0x0854d70000edde00 0xffffc0007fff8007 0xcbffff8000ffff00

def z873 : W := mkw 0x28614814b88ac680 0x0850c2902971158d 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z874 : W := mkw 0xfefb800076ef0003 0x19fdf70000edde00 0xf7ffc0007f7f8003 0xc1efff8000feff00

def z875 : W := mkw 0x82ffc11f122f85a3 0xd905ff823e245f0b 0x80ffc00f800f8398 0x5101ff801f001f07

def z876 : W := mkw 0xfefb904076ef0003 0x19fdf72080edde00 0xfffff8707fff8027 0xcffffff0e0ffff00

def z877 : W := mkw 0x010643bc0314ad80 0x00020c877806295b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z878 : W := mkw 0xd4b62d8adf4c630d 0x25a96c5b15be98c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z879 : W := mkw 0xffddf77f44000009 0xf5ffbbeefe880000 0xffffffff80000078 0x0dffffffff000000

def z880 : W := mkw 0x7d0036e065d03804 0x26fa006dc0cba070 0x7f0007f07ff01c67 0xaafe000fe0ffe038

def z881 : W := mkw 0x00220880df0c6309 0x0400441101be18c6 0x000000007f000003 0x0000000000fe0000

def z882 : W := mkw 0x7d003ee06dd07804 0x26fa007dc0dba0f0 0xff01fff07ffffc67 0xeffe03ffe0fffff8

def z883 : W := mkw 0xf9d5777f00000000 0xe1f3aaeefe000000 0xf8ffffff80000078 0x0df1ffffff000000

def z884 : W := mkw 0xd3dde73f00000000 0xd1a7bbce7e000000 0xffffffff80000078 0x0dffffffff000000

def z885 : W := mkw 0x022a8000122d0000 0x0004550000245a00 0xffffc0007fff8007 0xcbffff8000ffff00

def z886 : W := mkw 0x00220880ff8e6309 0x0c00441101ff1cc6 0x000000007f8fe387 0x5200000000ff1fc7

def z887 : W := mkw 0x00220880df1c6b09 0x0400441101be38d6 0x000000007ffc7f87 0xf200000000fff8ff

def z888 : W := mkw 0x00220880ff8c7309 0x0600441101ff18e6 0x000000007f8c7f87 0x7200000000ff18ff

def z889 : W := mkw 0x01044bbc8910efa0 0x40020897791221df 0x00003fff80007ff8 0x3400007fff0000ff

def z890 : W := mkw 0x7c003cc06dc07000 0x06f8007980db80e0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z891 : W := mkw 0xd0b6258a570c2101 0x01a16c4b14ae1842 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z892 : W := mkw 0xfbddf77f00000000 0x41f7bbeefe000000 0xffffffff80000078 0x0dffffffff000000

def z893 : W := mkw 0xd0b62d8a9b0c6300 0x01a16c5b153618c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z894 : W := mkw 0xffddf77f000085a0 0xf1ffbbeefe00010b 0xffffffff800003f8 0x1dffffffff000007

def z895 : W := mkw 0xd6fb8000566f0003 0x19adf70000acde00 0xf7ffc0007f7f8007 0xcbefff8000feff00

def z896 : W := mkw 0xd094250a00000000 0x01a1284a14000000 0x70fe3f8380000048 0x00e1fc7f07000000

def z897 : W := mkw 0x2e6b800076ef0003 0x185cd70000edde00 0x9f1fc0007fff8007 0xcb3e3f8000ffff00

def z898 : W := mkw 0xfefba40276ef000b 0x1dfdf74804edde00 0xffffc0007fff8007 0xcbffff8000ffff00

def z899 : W := mkw 0xffddf77f00210000 0xf1ffbbeefe004200 0xffffffff80f38078 0x8dffffffff01e700

def z900 : W := mkw 0xffddb76a00000000 0x31ffbb6ed4000000 0xffffffff80000078 0x0dffffffff000000

def z901 : W := mkw 0xfaddf55f00000000 0xd1f5bbeabe000000 0xf8ffffff80000078 0x0df1ffffff000000

def z902 : W := mkw 0x7c220880ffcc6309 0x04f8441101ff98c6 0x7f0000007ffc6387 0xdafe000000fff8c7

def z903 : W := mkw 0x2c615855b8cad692 0x1a58c2b0ab7195ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z904 : W := mkw 0x80b6098a9b0c6309 0x01016c13153618c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z905 : W := mkw 0x7d0036e065d02800 0x20fa006dc0cba050 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z906 : W := mkw 0x01000aa04d106800 0x04020015409a20d0 0x1f0007f07ff07c67 0xae3e000fe0ffe0f8

def z907 : W := mkw 0x00204814b88ad690 0x0a004090297115ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z908 : W := mkw 0xd0b42d8a99086308 0x05a1685b153210c6 0xf0fe3f8ff80c63de 0x5fe1fc7f1ff018c7

def z909 : W := mkw 0xfefb8001f6ef0213 0x19fdf70003edde04 0xffffc003ffff800f 0xcbffff8007ffff00

def z910 : W := mkw 0xfdd5777f00000000 0xf1fbaaeefe000000 0xf0fe3fff80000078 0x0de1fc7fff000000

def z911 : W := mkw 0xd194272a00000000 0xe1a3284e54000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z912 : W := mkw 0xd094651e00000000 0x01a128ca3c000000 0xf8ffffff80000078 0x0df1ffffff000000

def z913 : W := mkw 0xd0b42d8add086309 0x05a1685b15ba10c6 0xf0fe3f8ff80063da 0x1de1fc7f1ff000c7

def z914 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0x77fe3fff80000078 0x04effc7fff000000

def z915 : W := mkw 0xd0b62d0ade0c4201 0x01a16c5a15bc1884 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z916 : W := mkw 0x01047ffe8910ffac 0x660208fffd1221ff 0x00003fff80007ff8 0x3400007fff0000ff

def z917 : W := mkw 0x0024090898084200 0x0000481211301084 0xf0fe3f8ff80c63de 0x5fe1fc7f1ff018c7

def z918 : W := mkw 0xffddd37d00000000 0x51ffbba6fa000000 0xffffffff80000078 0x0dffffffff000000

def z919 : W := mkw 0xfefba40076ef0003 0x19fdf74800edde00 0xffffff807fff8047 0xcfffffff00ffff00

def z920 : W := mkw 0xd0b62d8adf3d6b29 0x05a16c5b15be7ad6 0xf0fe3f8fff7c63df 0xdfe1fc7f1ffef8c7

def z921 : W := mkw 0xfeba800076ed0001 0x01fd750000edda00 0xffffc0007fff8007 0xcbffff8000ffff00

def z922 : W := mkw 0x00220880ffcc6309 0x0400441101ff98c6 0x000000007ffc6387 0xd200000000fff8c7

def z923 : W := mkw 0xd0942d8acd006308 0x05a1285b159a00c6 0xf0fe3f8fff0063df 0x1fe1fc7f1ffe00c7

def z924 : W := mkw 0xd0b22c82df0c6309 0x05a1645905be18c6 0x000000007f0c6387 0x5200000000fe18c7

def z925 : W := mkw 0x2c615855b8cad690 0x0a58c2b0ab7195ad 0xefe1f87ff8ffffbe 0xffdfc3f0fff1ffff

def z926 : W := mkw 0x002208809b0c6300 0x00004411013618c6 0x000000007f0c6387 0x5200000000fe18c7

def z927 : W := mkw 0x82dde51f00000000 0xd105bbca3e000000 0x80ffff8f80000058 0x0501ffff1f000000

def z928 : W := mkw 0xd0b62d8adf6d630b 0x05a16c5b15bedac6 0xf0fe3f8fff7c63df 0xdfe1fc7f1ffef8c7

def z929 : W := mkw 0x01047ffd8910ffb4 0x660208fffb1221ff 0x00003fff80007ff8 0x3400007fff0000ff

def z930 : W := mkw 0x82ffc11f922f87b0 0xd905ff823f245f0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z931 : W := mkw 0x7d413ee16dd07804 0xb6fa827dc2dba0f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z932 : W := mkw 0xfedb800066e50000 0x11fdb70000cdca00 0xffffc0007fff8007 0xcbffff8000ffff00

def z933 : W := mkw 0xd0b42d0adc084209 0x05a1685a15b81084 0xf0fe3f8ff80c63de 0x5fe1fc7f1ff018c7

def z934 : W := mkw 0x7d000aa06dd07804 0x06fa001540dba0f0 0x7f0007f07ff07c67 0xaefe000fe0ffe0f8

def z935 : W := mkw 0xaefb800076ef0003 0x195df70000edde00 0x8fffc0007fff8007 0xc31fff8000ffff00

def z936 : W := mkw 0xffddb76b00000000 0xf1ffbb6ed6000000 0xf7fe3f8f80000058 0x0deffc7f1f000000

def z937 : W := mkw 0x01003ee06dd07804 0x2602007dc0dba0f0 0x1f003ff07ff07c67 0xae3e007fe0ffe0f8

def z938 : W := mkw 0xd094651f00000000 0xc1a128ca3e000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z939 : W := mkw 0x284158552880d480 0x025082b0aa5101a9 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z940 : W := mkw 0x2d003ee06dd07804 0x265a007dc0dba0f0 0x0f003ff07ff07c67 0xa61e007fe0ffe0f8

def z941 : W := mkw 0xd0b62d8adf2f630b 0x0da16c5b15be5ec6 0xf0fe3f8fff0fe3df 0x5fe1fc7f1ffe1fc7

def z942 : W := mkw 0x50262d88df0c6300 0x04a04c5b11be18c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z943 : W := mkw 0xd4b62d8adf4c630b 0x15a96c5b15be98c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z944 : W := mkw 0x28611840b88a5200 0x0a50c230817114a4 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z945 : W := mkw 0x030ec3bc0335ada0 0x40061d8778066b5b 0x1f1fc7f007ffffe5 0xf23e3f8fe00fffff

def z946 : W := mkw 0x7d003ee06dd07804 0x26fa007dc0dba0f0 0xff003ffc7ffc7ff7 0xfffe007ff8fff8ff

def z947 : W := mkw 0xd79ea7aa47752923 0xf1af3d4f548eea52 0x171e078007700041 0x802e3c0f000ee000

def z948 : W := mkw 0xaafb800032af0003 0x1955f70000655e00 0xffffc0007fff8007 0xcbffff8000ffff00

def z949 : W := mkw 0xd6ba8000566d0003 0x11ad750000acda00 0xffffc0007fff8007 0xcbffff8000ffff00

def z950 : W := mkw 0xd6fb800076ef0003 0x19adf70000edde00 0x97ffc0007fff8007 0xc32fff8000ffff00

def z951 : W := mkw 0x022ec11c922d87a0 0x40045d8239245b0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z952 : W := mkw 0xfefb904176ef0003 0xb9fdf72082edde00 0xffffc0007fff8007 0xcbffff8000ffff00

def z953 : W := mkw 0xf894354a00000000 0x01f1286a94000000 0xf8fe3fff80000078 0x0df1fc7fff000000

def z954 : W := mkw 0xffddf77f64e30002 0xf9ffbbeefec9c600 0xfffffffffff3807f 0x8fffffffffffe700

def z955 : W := mkw 0xd194673e00000000 0x41a328ce7c000000 0xf0fe3fff80000078 0x0de1fc7fff000000

def z956 : W := mkw 0xffddf77f20821010 0xfbffbbeefe410420 0xffffffff80000078 0x0dffffffff000000

def z957 : W := mkw 0xffdde73e00000000 0x51ffbbce7c000000 0xffffffff80000078 0x0dffffffff000000

def z958 : W := mkw 0xffd9b66300000000 0xb1ffb36cc6000000 0xfffffff380000068 0x0dffffffe7000000

def z959 : W := mkw 0x51002ea06dd07804 0x06a2005d40dba0f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z960 : W := mkw 0xfd94777f00000000 0xe1fb28eefe000000 0xfffe3fff80000078 0x0dfffc7fff000000

def z961 : W := mkw 0x030ec3bf0335ada0 0xc0061d877e066b5b 0x9f1fc7ff87fffffd 0xff3e3f8fff0fffff

def z962 : W := mkw 0x8094250a00000000 0x0101284a14000000 0x80fe3f8f80000058 0x0501fc7f1f000000

def z963 : W := mkw 0x7d003ee029907800 0x22fa007dc05320f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z964 : W := mkw 0xffddf77f20b39cb0 0xfbffbbeefe416739 0xffffffff80f39c78 0xadffffffff01e738

def z965 : W := mkw 0xd0b62d8adf1c6b09 0x05a16c5b15be38d6 0xf0fe3f8ffffc7fdf 0xffe1fc7f1ffff8ff

def z966 : W := mkw 0x010002a065d02800 0x0002000540cba050 0x1f0007f07ff07c67 0xae3e000fe0ffe0f8

def z967 : W := mkw 0x2f4dd37d00000000 0xf05e9ba6fa000000 0xffffffff80000078 0x0dffffffff000000

def z968 : W := mkw 0xd0962d8a4f046100 0x05a12c5b149e08c2 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z969 : W := mkw 0xfefb800032af0000 0x19fdf70000655e00 0xffffc0007fff8007 0xcbffff8000ffff00

def z970 : W := mkw 0xd0b62d0ade0c4309 0x05a16c5a15bc1886 0xf0fe3f8ff80c03da 0x5de1fc7f1ff01807

def z971 : W := mkw 0xffddf77f00008480 0xf1ffbbeefe000109 0xffffffff80007ff8 0x3dffffffff0000ff

def z972 : W := mkw 0x7e4b800066e70002 0x18fc970000cdce00 0xff1fc0007fff8007 0xcbfe3f8000ffff00

def z973 : W := mkw 0xd0b62d8adf5c6b0d 0x05a16c5b15beb8d6 0xf0fe3f8fff7c63df 0xdfe1fc7f1ffef8c7

def z974 : W := mkw 0xafddf77f00000000 0xf15fbbeefe000000 0x8fffffff80000078 0x051fffffff000000

def z975 : W := mkw 0xfefb8002f6ef020b 0x19fdf70005edde04 0xffffc003ffff800f 0xcbffff8007ffff00

def z976 : W := mkw 0xffddf77f00028490 0xf9ffbbeefe000509 0xffffffff80038078 0x0dffffffff000700

def z977 : W := mkw 0x7e0efd5c6ee5d5a4 0x66fc1dfab8ddcbab 0xe01ff80c780f8392 0x51c03ff018f01f07

def z978 : W := mkw 0x020ec19c0325a580 0x00041d8338064b4b 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z979 : W := mkw 0x2b4df77f00000000 0xe0569beefe000000 0xffffffff80000078 0x0dffffffff000000

def z980 : W := mkw 0xd6ba800076ef0003 0x19ad750000edde00 0x9f1fc0007fff8007 0xcb3e3f8000ffff00

def z981 : W := mkw 0xffddf77f00310820 0xf1ffbbeefe006210 0xffffffff80700078 0x8dffffffff00e000

def z982 : W := mkw 0xfedde51f00000000 0xd1fdbbca3e000000 0xffffff8f80000058 0x0dffffff1f000000

def z983 : W := mkw 0x00220880df0c6309 0x0400441101be18c6 0x8000000c7f0c6397 0x5f00000018fe18c7

def z984 : W := mkw 0xd2ba800076ef0003 0x09a5750000edde00 0xffffc0007fff8007 0xcbffff8000ffff00

def z985 : W := mkw 0x00220880df0ee799 0x0c00441101be1dcf 0x000000007f0fe387 0x5200000000fe1fc7

def z986 : W := mkw 0x7d003ee06dd07804 0x26fa007dc0dba0f0 0xffe03ffffff07c7f 0xafffc07fffffe0f8

def z987 : W := mkw 0x00220880df0cf799 0x0600441101be19ef 0x000000007f0c7f87 0x7200000000fe18ff

def z988 : W := mkw 0x2f49d27520f39cb4 0x6a5e93a4ea41e739 0x0f01c07000f39c20 0xa01e0380e001e738

def z989 : W := mkw 0x026fc11c122f85a0 0x4804df8238245f0b 0x80ffc00c000f8390 0x5101ff8018001f07

def z990 : W := mkw 0x030ec33c02258480 0x40061d8678044b09 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z991 : W := mkw 0x00220880fffdffad 0x0600441101fffbff 0x000000007fffff87 0xf200000000ffffff

def z992 : W := mkw 0xd0b62d8adf0c6309 0x05a16c5b15be18c6 0xf0fe3f8fff0c03db 0x51e1fc7f1ffe1807

def z993 : W := mkw 0x00224894df0ce789 0x0400449129be19cf 0x8801c07c7f8fffb7 0x7f100380f8ff1fff

def z994 : W := mkw 0x28205854b888d680 0x025040b0a97111ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z995 : W := mkw 0xffddf77f00230002 0xf9ffbbeefe004600 0xffffffff80038078 0x0dffffffff000700

def z996 : W := mkw 0x01047fff8910fe94 0xe60208ffff1221fd 0x00003fff80007ff8 0x3400007fff0000ff

def z997 : W := mkw 0x7d003ee0edd07a04 0x26fa007dc1dba0f4 0x7f003ffffff07fff 0xbefe007fffffe0ff

def z998 : W := mkw 0xd0b60988df0c6301 0x01a16c1311be18c6 0xf0fe3f8fff0c63df 0x5fe1fc7f1ffe18c7

def z999 : W := mkw 0xfefb904076ef1007 0x3bfdf72080edde20 0xffffc0007fff8007 0xcbffff8000ffff00

def z1000 : W := mkw 0xfef9800074ca0000 0x19fdf30000e99400 0xffffc0007fff8007 0xcbffff8000ffff00

def z1001 : W := mkw 0xfcf13c41fcca5217 0x3ff9e27883f994a4 0x60e03803f800000a 0x00c1c07007f00000

def z1002 : W := mkw 0xffddf77f44000000 0xf1ffbbeefe880000 0xffffffffff00007f 0x0ffffffffffe0000

def z1003 : W := mkw 0xd0d5651f00000000 0x01a1aaca3e000000 0xf0ffff8f80000058 0x0de1ffff1f000000

def z1004 : W := mkw 0x8194777f00000000 0xe10328eefe000000 0x80fe3fff80000078 0x0501fc7fff000000

def z1005 : W := mkw 0xd79ea7aa47752924 0xf5af3d4f548eea52 0x171e078007700041 0x802e3c0f000ee000

def z1006 : W := mkw 0x00615855980ad690 0x0a00c2b0ab3015ad 0xe0e1f87ff80fffbe 0x7fc1c3f0fff01fff

def z1007 : W := mkw 0x82ffc11d922f87b3 0x5905ff823b245f0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z1008 : W := mkw 0x00220880ff8e7319 0x0e00441101ff1ce6 0x000000007f0c6387 0x5200000000fe18c7

def z1009 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0xffffffff808f807c 0x4fffffffff011f00

def z1010 : W := mkw 0xd0b6250ad60c0309 0x01a16c4a15ac1806 0xf0fe3f8fff0c03df 0x5fe1fc7f1ffe1807

def z1011 : W := mkw 0xd39ce73e00318ca0 0x41a739ce7c006319 0xffffffff80f39c78 0xadffffffff01e738

def z1012 : W := mkw 0xfc94250a00000000 0x01f9284a14000000 0xfffe3f8f80000058 0x0dfffc7f1f000000

def z1013 : W := mkw 0x01044bbc8910efa8 0x44020897791221df 0x000007fc00007ff0 0x3400000ff80000ff

def z1014 : W := mkw 0xfefb8000f6ef030b 0x19fdf70001edde06 0xffffc0007fff8387 0xdbffff8000ffff07

def z1015 : W := mkw 0xd0b62d8adf0c6309 0x05a16c5b15be18c6 0xe0fe3f8ff80c63da 0x55c1fc7f1ff018c7

def z1016 : W := mkw 0x032ccb3cb88ad690 0x4a065996797115ad 0x9f1fc7fc788ffff6 0x7f3e3f8ff8f11fff

def z1017 : W := mkw 0x284350d50335ada0 0x005086a1aa066b5b 0xe8e1f87f87ffffbd 0xffd1c3f0ff0fffff

def z1018 : W := mkw 0x55003ee04d507804 0x26aa007dc09aa0f0 0x77003ff07f707c67 0xaeee007fe0fee0f8

def z1019 : W := mkw 0x00220880ffff7b0f 0x0e00441101fffef6 0x000000007fffff87 0xf200000000ffffff

def z1020 : W := mkw 0xfd903ee26dd07804 0x27fb207dc4dba0f0 0x7fe03ff3fff07c6f 0xaeffc07fe7ffe0f8

def z1021 : W := mkw 0x00220880df1cefa9 0x0400441101be39df 0x000000007f0c7f87 0x7200000000fe18ff

def z1022 : W := mkw 0x286358d5ff8ef799 0x0e50c6b1abff1def 0x0801c0707f8fffa7 0x72100380e0ff1fff

def z1023 : W := mkw 0x030ac2b40335ac80 0x0006158568066b59 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z1024 : W := mkw 0xd39ca72a00000000 0x41a7394e54000000 0xf7fe3f8f80000058 0x0deffc7f1f000000

def z1025 : W := mkw 0xfefb904176ef1013 0x1bfdf72082edde20 0xffffc0007fff8007 0xcbffff8000ffff00

def z1026 : W := mkw 0xfefb800076ef0003 0x19fdf70000edde00 0x1f1fc0007fff8007 0xc23e3f8000ffff00

def z1027 : W := mkw 0x55003ee06dd07804 0x26aa007dc0dba0f0 0x17003ff07ff07c67 0xa62e007fe0ffe0f8

def z1028 : W := mkw 0x29003ee029907804 0x2652007dc05320f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z1029 : W := mkw 0x7d413ee06dd27804 0x2efa827dc0dba4f0 0x7f01fff07ff3fc67 0xaefe03ffe0ffe7f8

def z1030 : W := mkw 0xd29ca50a00000000 0xd1a5394a14000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z1031 : W := mkw 0xffddf77f44400000 0xf1ffbbeefe888000 0xffffffff87700079 0x8dffffffff0ee000

def z1032 : W := mkw 0xd0b62d8adf0c6309 0x05a16c5b15be18c6 0x70fe3f8fff0063db 0x14e1fc7f1ffe00c7

def z1033 : W := mkw 0xffddf77f64c00000 0xf1ffbbeefec98000 0xfffffffff800007a 0x0dfffffffff00000

def z1034 : W := mkw 0x00220880fffffe97 0x0e00441101fffffd 0x000000007fffff87 0xf200000000ffffff

def z1035 : W := mkw 0x82ffc11f922f879b 0x1905ff823f245f0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z1036 : W := mkw 0xd094250a44000009 0x05a1284a14880000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z1037 : W := mkw 0x032acab4df3defa9 0x4406559569be7bdf 0x0f01c0707fffffa7 0xf21e0380e0ffffff

def z1038 : W := mkw 0x7d002ea06dd06800 0x04fa005d40dba0d0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z1039 : W := mkw 0xd094354b00000000 0xa1a1286a96000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z1040 : W := mkw 0x2f49d27520f38ca2 0xf85e93a4ea41e719 0x0f01c07000f39c20 0xa01e0380e001e738

def z1041 : W := mkw 0x2f49d27520f19ca4 0xf25e93a4ea41e339 0x0f01c07000f39c20 0xa01e0380e001e738

def z1042 : W := mkw 0xffddf77f20e39492 0xfbffbbeefe41c729 0xffffffff80f39c78 0xadffffffff01e738

def z1043 : W := mkw 0x00220880ffffffb4 0x0e00441101ffffff 0x000000007fffff87 0xf200000000ffffff

def z1044 : W := mkw 0xfe9a800066e50003 0x11fd350000cdca00 0xff1fc0007fff8007 0xcbfe3f8000ffff00

def z1045 : W := mkw 0x51003ee04d107804 0x26a2007dc09a20f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z1046 : W := mkw 0x002208809b3defa0 0x0000441101367bdf 0x000000007fffff87 0xf200000000ffffff

def z1047 : W := mkw 0xffddf77f00610002 0xf1ffbbeefe00c200 0xffffffff80700078 0x8dffffffff00e000

def z1048 : W := mkw 0xfd903ee26dd07804 0xb7fb207dc4dba0f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z1049 : W := mkw 0x290002a021902800 0x0052000540432050 0x7f0007f07ff07c67 0xaefe000fe0ffe0f8

def z1050 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0xf7ffff8f80000058 0x01efffff1f000000

def z1051 : W := mkw 0xabddd37f00000000 0xd157bba6fe000000 0xffffffff80000078 0x0dffffffff000000

def z1052 : W := mkw 0xfc94250a64c00000 0x01f9284a14c98000 0xfffe3f8ffff0005f 0x8ffffc7f1fffe000

def z1053 : W := mkw 0x2f49d27520e39492 0xfa5e93a4ea41c729 0x0f01c07000f39c20 0xa01e0380e001e738

def z1054 : W := mkw 0x2f49d27520f39cb2 0x5a5e93a4ea41e739 0x0f01c07000f39c20 0xa01e0380e001e738

def z1055 : W := mkw 0xfcf13c43fcca521d 0x2ff9e27887f994a4 0x60e03803f800000a 0x00c1c07007f00000

def z1056 : W := mkw 0x01047fff8910efa8 0xe40208ffff1221df 0x00003fff80007ff8 0x3400007fff0000ff

def z1057 : W := mkw 0x020a800066e50000 0x0004150000cdca00 0x9f1fc0007fff8007 0xcb3e3f8000ffff00

def z1058 : W := mkw 0x00220880df2d6309 0x0400441101be5ac6 0x000000007fffe387 0xd200000000ffffc7

def z1059 : W := mkw 0x01046fbc0910eda0 0x440208df781221db 0x00003ffc00007ff0 0x3400007ff80000ff

def z1060 : W := mkw 0xfcf13c42fcca520f 0x3ff9e27885f994a4 0x60e03803f800000a 0x00c1c07007f00000

def z1061 : W := mkw 0x29001ae06dd07804 0x06520035c0dba0f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z1062 : W := mkw 0x022ec11c122f85a3 0x48045d8238245f0b 0x801fc00c000f8390 0x51003f8018001f07

def z1063 : W := mkw 0x01047fff8910ffb0 0xe20208ffff1221ff 0x00003fff80007ff8 0x3400007fff0000ff

def z1064 : W := mkw 0xd194376a00000000 0x21a3286ed4000000 0xf0fe3fff80000078 0x0de1fc7fff000000

def z1065 : W := mkw 0xfefb904176ef0003 0x19fdf72082edde00 0xfffff803ffff800f 0xcbfffff007ffff00

def z1066 : W := mkw 0xd094651e00008480 0x01a128ca3c000109 0xf8ffffff808ffffc 0x7ff1ffffff011fff

def z1067 : W := mkw 0x01000aa009106800 0x00020015401220d0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z1068 : W := mkw 0xffddb76b00000000 0xf1ffbb6ed6000000 0x7ffe3ff380000068 0x0cfffc7fe7000000

def z1069 : W := mkw 0x0004010800000000 0x0000080210000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z1070 : W := mkw 0xd0d5250b00000000 0x91a1aa4a16000000 0xf0fe3f8f80000058 0x0de1fc7f1f000000

def z1071 : W := mkw 0x01044bbc8910ffb0 0x42020897791221ff 0x000007fc00007ff0 0x3400000ff80000ff

def z1072 : W := mkw 0xfefb904076ef1003 0x1bfdf72080edde20 0xffffc0707fff9c27 0xebffff80e0ffff38

def z1073 : W := mkw 0xd0b62d8adf0c6309 0x05a16c5b15be18c6 0xf8fe3fffff8c7fff 0x7ff1fc7fffff18ff

def z1074 : W := mkw 0xfefb8000562d0001 0x11fdf70000ac5a00 0xffffc0007fff8007 0xcbffff8000ffff00

def z1075 : W := mkw 0x00220880ffce630b 0x0c00441101ff9cc6 0x000000007f0c6387 0x5200000000fe18c7

def z1076 : W := mkw 0xd0b62d0a9a0c4309 0x01a16c5a15341886 0xf0fe3f8ff80c63de 0x5fe1fc7f1ff018c7

def z1077 : W := mkw 0xd094250a44000000 0x01a1284a14880000 0xf0fe3f8fff00005f 0x0fe1fc7f1ffe0000

def z1078 : W := mkw 0xd2dda50a00000000 0x11a5bb4a14000000 0xf0ffff8f80000058 0x0de1ffff1f000000

def z1079 : W := mkw 0x7d001ae06dd07800 0x02fa0035c0dba0f0 0x7f003ff07ff07c67 0xaefe007fe0ffe0f8

def z1080 : W := mkw 0xffddf77f00500804 0xf1ffbbeefe00a010 0xffffffff80700078 0x8dffffffff00e000

def z1081 : W := mkw 0x022ec11c922f87b0 0x48045d8239245f0f 0x801fc00c000f8390 0x51003f8018001f07

def z1082 : W := mkw 0x2b6bdaf5bbbfffb0 0x4a56d7b5eb777fff 0x0f01c0707fffffa7 0xf21e0380e0ffffff

def z1083 : W := mkw 0xfeddb54b00000000 0xb1fdbb6a96000000 0xffffff8f80000058 0x0dffffff1f000000

def z1084 : W := mkw 0x2e6b8880ffef630b 0x1c5cd71101ffdec6 0x0f01c0007fffe387 0xd21e038000ffffc7

def z1085 : W := mkw 0xffddf77f00000000 0xf1ffbbeefe000000 0x7ffffff380000068 0x00ffffffe7000000

def z1086 : W := mkw 0x2e6b800032ef0002 0x185cd7000065de00 0xffffc0007fff8007 0xcbffff8000ffff00

def z1087 : W := mkw 0xd7dde73f00000000 0xf1afbbce7e000000 0xf7ffff8f80000058 0x0defffff1f000000

def z1088 : W := mkw 0xfefb800076ef0003 0x19fdf70000edde00 0x7fffc0007ff38003 0x80ffff8000ffe700

def z1089 : W := mkw 0xffddf77f002184a0 0xf1ffbbeefe004309 0xffffffff80038078 0x0dffffffff000700

def z1090 : W := mkw 0xffddf77f00009490 0xf3ffbbeefe000129 0xffffffff80001c78 0x2dffffffff000038

def z1091 : W := mkw 0x80b62d8a9b0c6309 0x05016c5b153618c6 0xe0fe3f8ff80c63de 0x5fc1fc7f1ff018c7

def z1092 : W := mkw 0x002208809b0c6309 0x04004411013618c6 0x00000000000c6380 0x50000000000018c7

def z1093 : W := mkw 0x2c615855b88ad690 0xba58c2b0ab7115ad 0xe8e1f87ff88fffbe 0x7fd1c3f0fff11fff

def z1094 : W := mkw 0x2a0a800022a50000 0x0054150000454a00 0xff1fc0007fff8007 0xcbfe3f8000ffff00

def z1095 : W := mkw 0xd0b62d8adf0c6309 0x05a16c5b15be18c6 0xf8ffff8fff8fe3df 0x5ff1ffff1fff1fc7

def z1096 : W := mkw 0xfdd5777f00000000 0x21fbaaeefe000000 0xffffffff80000078 0x0dffffffff000000

def z1097 : W := mkw 0xffddf77f20f31806 0xfbffbbeefe41e630 0xffffffff80f39c78 0xadffffffff01e738

def z1098 : W := mkw 0x82ffc11e922f87ab 0x5905ff823d245f0f 0x80ffc00f800f8398 0x5101ff801f001f07

def z1099 : W := mkw 0xd0b62d8adf2d6309 0x05a16c5b15be5ac6 0xf0fe3f8fffffe3df 0xdfe1fc7f1fffffc7

def z1100 : W := mkw 0xfcf13c43fcca521b 0x1ff9e27887f994a4 0x60e03803f800000a 0x00c1c07007f00000

def z1101 : W := mkw 0xfcf13c43fcca5213 0xbbf9e27887f994a4 0x60e03803f800000a 0x00c1c07007f00000

def z1102 : W := mkw 0x030e83a803352900 0x00061d0750066a52 0x9f1fc7fc07fffff5 0xff3e3f8ff80fffff

def z1103 : W := mkw 0x7d413ee06dd07804 0x26fa827dc0dba0f0 0xffe1fff07ff07c67 0xafffc3ffe0ffe0f8

def z1104 : W := mkw 0xd094250a00000000 0x01a1284a14000000 0xf0fe3f8f800c63dc 0x5fe1fc7f1f0018c7

def z1105 : W := mkw 0xfcd5755f00000000 0xb1f9aaeabe000000 0xf8ffffff80000078 0x0df1ffffff000000

def z1106 : W := mkw 0xffddf77f64d01804 0xf3ffbbeefec9a030 0xfffffffffff01c7f 0xafffffffffffe038

def z1107 : W := mkw 0x50220880df0c6309 0x04a0441101be18c6 0x700000007f0c6387 0x5ae0000000fe18c7

def z1108 : W := mkw 0xfafb800076af0001 0x09f5f70000ed5e00 0xffffc0007fff8007 0xcbffff8000ffff00

def z1109 : W := mkw 0xff9cf77e00000000 0x61ff39eefc000000 0xffffffff80000078 0x0dffffffff000000

def z1110 : W := mkw 0x00220880df2f630b 0x0c00441101be5ec6 0x000000007f0fe387 0x5200000000fe1fc7

def z1111 : W := mkw 0xffddf77f20820000 0xf9ffbbeefe410400 0xffffffff80838078 0x0dffffffff010700

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z4,z7,z5,z6]),(0,[z1,z2,z8,z4,z5,z6,z9]),(0,[z10,z1,z2,z4,z5,z11,z6]),(0,[z1,z2,z4,z5,z6,z9,z12]),(0,[z1,z2,z4,z5,z13,z6,z9]),(0,[z1,z2,z4,z14,z5,z6,z9]),(0,[z0,z15,z1,z2,z4,z5,z6])],[(0,[z16,z1,z2,z4,z5,z6,z17]),(0,[z2,z4,z5,z11,z6,z9,z17]),(0,[z18,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z6,z6,z9]),(0,[z1,z2,z4,z5,z19,z6,z9]),(0,[z20,z1,z2,z4,z5,z6,z9]),(0,[z21,z1,z2,z4,z5,z11,z9]),(0,[z1,z2,z4,z22,z5,z6,z9]),(1,[z23,z1,z2,z24,z5,z9]),(0,[z1,z2,z4,z5,z6,z25,z9])],[(0,[z26,z1,z2,z4,z5,z6,z9]),(0,[z27,z15,z1,z2,z4,z5,z9])],[(0,[z1,z2,z4,z28,z5,z6,z29])],[(0,[z30,z1,z2,z4,z5,z6,z9]),(0,[z10,z1,z2,z4,z5,z6,z17]),(0,[z0,z1,z2,z31,z4,z5,z6])],[(0,[z30,z1,z2,z32,z4,z6,z9]),(0,[z33,z34,z1,z2,z4,z5,z9]),(0,[z1,z35,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z36])],[(0,[z37,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z38,z4,z5,z6,z9]),(0,[z1,z2,z39,z4,z6,z9,z29])]],
   [[(0,[z1,z2,z40,z32,z4,z5,z9]),(0,[z1,z2,z4,z5,z6,z9,z41]),(0,[z42,z1,z2,z4,z43,z6,z9]),(0,[z1,z2,z44,z4,z28,z5,z6]),(0,[z1,z2,z45,z4,z5,z6,z9])],[(0,[z46,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z5,z47,z6]),(0,[z48,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z49,z6,z9]),(0,[z1,z2,z4,z5,z50,z6,z9]),(0,[z1,z2,z4,z28,z5,z51,z6]),(0,[z15,z1,z2,z4,z5,z51,z6])],[(0,[z1,z2,z4,z5,z6,z9,z52]),(0,[z53,z1,z54,z2,z5,z6,z9]),(0,[z55,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z56,z5,z6,z9]),(0,[z0,z1,z2,z4,z5,z6,z57]),(0,[z1,z2,z4,z5,z6,z58,z9]),(0,[z59,z1,z2,z4,z5,z6,z9])],[(1,[z1,z2,z4,z5,z60,z6]),(0,[z1,z2,z44,z4,z5,z6,z61]),(0,[z0,z1,z2,z4,z62,z5,z6]),(0,[z1,z2,z31,z4,z6,z63,z9]),(0,[z0,z1,z2,z4,z5,z6,z63]),(0,[z64,z1,z2,z4,z28,z5,z6])],[(0,[z1,z2,z32,z4,z28,z5,z6]),(0,[z1,z2,z65,z4,z5,z6,z9]),(0,[z1,z66,z4,z5,z6,z57,z9]),(0,[z67,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z68,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z69,z6,z9]),(0,[z0,z1,z2,z70,z4,z5,z6])],[(1,[z1,z2,z71,z4,z6,z9]),(0,[z34,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z72,z9]),(0,[z27,z1,z2,z4,z5,z6,z9])],[(1,[z73,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z74,z6,z9]),(0,[z1,z2,z75,z4,z5,z6,z9]),(0,[z1,z2,z4,z76,z5,z6,z9]),(0,[z15,z1,z2,z4,z5,z9,z77])],[(0,[z78,z1,z2,z4,z5,z6,z9]),(0,[z10,z1,z79,z2,z4,z5,z6]),(0,[z80,z1,z2,z4,z5,z6,z9]),(0,[z1,z81,z2,z4,z28,z6,z9])]],
   [[(0,[z37,z1,z82,z4,z5,z6,z9]),(1,[z1,z54,z22,z5,z6,z9]),(0,[z1,z2,z83,z4,z5,z6,z9]),(1,[z1,z2,z4,z5,z84,z6]),(0,[z85,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z86,z28,z5,z6])],[(0,[z1,z2,z4,z87,z5,z6,z9]),(0,[z42,z1,z2,z4,z5,z6,z9]),(0,[z1,z79,z2,z4,z5,z6,z88])],[(0,[z1,z2,z4,z89,z5,z6,z9]),(0,[z42,z90,z1,z2,z4,z6,z9]),(0,[z1,z2,z4,z5,z6,z91,z9]),(1,[z1,z2,z4,z5,z6,z92]),(0,[z1,z2,z4,z5,z6,z93,z9])],[(0,[z94,z1,z2,z4,z43,z6,z9]),(0,[z0,z1,z2,z4,z5,z43,z6]),(0,[z95,z34,z1,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z6,z9,z96]),(0,[z97,z1,z2,z4,z5,z98,z6]),(0,[z99,z1,z2,z100,z5,z6,z9])],[(0,[z53,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z101,z5,z6,z9]),(0,[z1,z2,z4,z5,z102,z6,z9])],[(0,[z1,z54,z2,z22,z5,z6,z9]),(0,[z99,z1,z2,z4,z5,z6,z103]),(0,[z1,z2,z39,z4,z28,z5,z6])],[(0,[z1,z2,z104,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z105,z9]),(0,[z1,z2,z106,z4,z5,z6,z9]),(1,[z1,z2,z4,z107,z6,z9]),(0,[z1,z2,z100,z4,z62,z5,z6]),(0,[z33,z1,z2,z4,z108,z6,z9])]],
   [[(0,[z1,z2,z4,z5,z6,z9,z109]),(0,[z1,z2,z110,z4,z6,z9,z88])],[(0,[z1,z2,z4,z5,z6,z9,z111]),(0,[z1,z2,z112,z4,z5,z6,z9]),(1,[z34,z2,z4,z5,z9,z113]),(0,[z1,z2,z100,z5,z6,z9,z103])],[(0,[z114,z1,z2,z5,z6,z9,z103]),(0,[z23,z34,z1,z2,z4,z5,z9]),(0,[z115,z1,z2,z4,z5,z6,z9]),(1,[z1,z2,z116,z117,z6,z9]),(0,[z0,z1,z2,z100,z4,z5,z6]),(0,[z1,z2,z118,z4,z5,z6,z9]),(1,[z0,z1,z2,z39,z4,z6])],[(0,[z119,z1,z2,z4,z5,z6,z9]),(0,[z1,z120,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z121,z6,z9])],[(0,[z1,z2,z4,z5,z6,z9,z122]),(0,[z1,z2,z4,z5,z6,z9,z123]),(0,[z1,z2,z124,z4,z5,z6,z9])],[(0,[z1,z2,z125,z4,z5,z6,z9]),(0,[z42,z94,z2,z4,z5,z6,z9]),(0,[z1,z2,z126,z4,z5,z6,z9])],[(0,[z1,z127,z2,z4,z5,z6,z9]),(1,[z1,z2,z128,z5,z6,z9]),(0,[z0,z1,z2,z4,z5,z6,z113]),(0,[z1,z2,z4,z5,z6,z129,z9]),(0,[z1,z2,z4,z5,z130,z6,z9])],[(0,[z131,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z132,z6,z9]),(0,[z1,z2,z116,z4,z5,z6,z9]),(0,[z133,z1,z2,z4,z5,z6,z9]),(0,[z1,z134,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z135,z5,z6,z9])]],
   [[(0,[z37,z1,z32,z4,z5,z6,z9]),(0,[z114,z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z136,z4,z5,z6,z9]),(0,[z15,z1,z2,z4,z5,z6,z103]),(0,[z137,z0,z1,z2,z4,z5,z6])],[(0,[z138,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z139,z4,z5,z6,z9])],[(0,[z1,z140,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z7,z5,z6]),(0,[z1,z2,z141,z4,z5,z6,z9])],[(0,[z99,z53,z1,z2,z5,z6,z9]),(0,[z142,z1,z2,z4,z5,z6,z9]),(0,[z94,z1,z2,z4,z28,z5,z6]),(0,[z0,z94,z1,z2,z4,z5,z6]),(0,[z1,z2,z143,z4,z5,z6,z9]),(0,[z1,z144,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z145,z5,z6,z9]),(0,[z1,z2,z4,z5,z146,z6,z9]),(0,[z147,z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z4,z148,z5,z6,z9])],[(0,[z1,z2,z4,z4,z5,z6,z9]),(0,[z149,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z150,z4,z5,z6,z9]),(0,[z1,z2,z4,z151,z5,z6,z9]),(0,[z152,z1,z2,z4,z5,z6,z9])],[(0,[z114,z2,z3,z4,z5,z6,z9]),(0,[z153,z1,z2,z4,z5,z6,z9]),(0,[z34,z1,z66,z2,z4,z5,z9]),(0,[z1,z154,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z155,z5,z6,z9]),(0,[z1,z156,z2,z4,z5,z6,z9]),(0,[z1,z157,z2,z4,z28,z5,z6])],[(0,[z158,z1,z2,z159,z4,z5,z9]),(1,[z160,z1,z161,z5,z6,z9]),(1,[z95,z1,z4,z5,z162,z9]),(0,[z1,z2,z4,z5,z163,z6,z9]),(0,[z0,z1,z164,z2,z4,z5,z6])],[(0,[z1,z2,z165,z4,z5,z6,z9]),(0,[z158,z1,z2,z4,z28,z5,z6])]],
   [[(0,[z1,z2,z4,z166,z5,z6,z9]),(0,[z90,z1,z4,z5,z47,z6,z9]),(0,[z1,z2,z167,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z5,z6,z25])],[(0,[z168,z1,z2,z4,z5,z6,z9]),(0,[z169,z1,z2,z4,z5,z6,z9]),(0,[z158,z1,z2,z4,z5,z170,z9])],[(0,[z1,z2,z4,z5,z171,z6,z9]),(0,[z172,z1,z2,z4,z5,z6,z9]),(0,[z0,z53,z1,z2,z4,z5,z6]),(0,[z73,z1,z2,z4,z5,z43,z6]),(0,[z1,z2,z4,z5,z173,z6,z9]),(0,[z0,z1,z2,z44,z4,z5,z6])],[(0,[z1,z2,z4,z174,z5,z6,z9]),(0,[z99,z1,z2,z4,z28,z5,z6])],[(0,[z158,z1,z2,z4,z5,z9,z113]),(0,[z1,z2,z4,z5,z175,z6,z9]),(0,[z1,z2,z4,z5,z176,z6,z9]),(0,[z1,z81,z2,z4,z28,z5,z6]),(0,[z1,z2,z4,z177,z5,z6,z9]),(0,[z1,z2,z4,z28,z5,z6,z178]),(0,[z179,z1,z2,z4,z5,z6,z9])],[(0,[z180,z1,z2,z4,z28,z5,z6]),(1,[z53,z2,z181,z5,z6,z9]),(1,[z158,z2,z4,z5,z170,z9]),(0,[z1,z2,z4,z182,z5,z6,z9]),(1,[z1,z81,z2,z4,z28,z6]),(1,[z1,z2,z110,z4,z6,z9])],[],[(0,[z1,z2,z4,z5,z6,z9,z183])]],
   [[(0,[z82,z2,z32,z4,z5,z6,z9]),(0,[z1,z2,z184,z4,z5,z6,z9]),(1,[z1,z2,z4,z5,z129,z9])],[(0,[z23,z158,z1,z2,z4,z5,z9]),(0,[z1,z2,z185,z4,z5,z6,z9])],[(0,[z186,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z98,z6,z9]),(0,[z1,z2,z4,z5,z187,z6,z9]),(1,[z1,z2,z4,z5,z188,z6])],[(0,[z42,z2,z4,z5,z43,z6,z9]),(0,[z1,z189,z2,z4,z5,z6,z9]),(0,[z1,z2,z190,z4,z5,z6,z9])],[(0,[z10,z16,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z191]),(0,[z1,z2,z159,z4,z28,z5,z6]),(0,[z0,z1,z2,z4,z108,z5,z6]),(0,[z192,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z193,z4,z5,z6,z9])],[(0,[z1,z2,z4,z28,z5,z43,z6]),(0,[z1,z2,z4,z5,z6,z194,z9]),(0,[z195,z1,z2,z4,z5,z6,z9]),(0,[z15,z1,z2,z4,z28,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z77]),(0,[z1,z2,z4,z5,z51,z6,z9])],[(0,[z196,z1,z2,z4,z5,z6,z9]),(0,[z94,z1,z2,z4,z7,z6,z9]),(0,[z1,z2,z4,z5,z84,z6,z9]),(0,[z1,z2,z197,z4,z28,z5,z6])],[(0,[z198,z1,z2,z32,z5,z6,z9]),(0,[z1,z199,z2,z4,z5,z6,z9]),(0,[z1,z79,z2,z4,z5,z98,z6]),(0,[z1,z2,z4,z107,z6,z9,z88]),(0,[z1,z2,z4,z5,z200,z6,z9])]],
   [[(0,[z198,z1,z2,z4,z5,z6,z9]),(0,[z1,z54,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z201,z9]),(0,[z202,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z116,z4,z117,z6,z9]),(0,[z203,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z62,z5,z6,z77])],[(0,[z1,z204,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z205,z6,z9]),(1,[z206,z1,z2,z4,z5,z6]),(0,[z1,z2,z207,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z208,z6,z9])],[(0,[z1,z2,z209,z4,z5,z6,z9]),(0,[z1,z2,z210,z4,z5,z6,z9])],[(0,[z16,z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z5,z11,z211,z6,z9]),(0,[z1,z212,z2,z4,z5,z6,z9]),(1,[z1,z2,z4,z5,z146,z6])],[(0,[z1,z2,z4,z5,z213,z6,z9]),(0,[z1,z2,z4,z214,z5,z6,z9]),(0,[z1,z2,z4,z5,z215,z6,z9])],[(0,[z16,z1,z2,z4,z5,z11,z6]),(0,[z90,z1,z2,z39,z4,z6,z9]),(0,[z216,z1,z2,z4,z5,z6,z9]),(0,[z217,z1,z2,z4,z5,z6,z9]),(0,[z218,z1,z2,z4,z5,z6,z9]),(0,[z219,z1,z2,z4,z5,z6,z9])]],
   [[(0,[z1,z2,z220,z4,z5,z6,z9]),(0,[z1,z2,z4,z221,z5,z6,z9]),(0,[z222,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z98,z6,z17]),(0,[z1,z2,z4,z5,z6,z63,z9]),(0,[z1,z2,z31,z4,z5,z6,z223]),(0,[z1,z2,z4,z5,z6,z224,z9])],[(0,[z1,z2,z4,z225,z5,z6,z9]),(0,[z10,z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z4,z5,z226,z6,z9]),(0,[z1,z4,z5,z98,z6,z9,z88]),(0,[z227,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z228,z5,z6,z9])],[(0,[z1,z2,z229,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z230,z6,z9]),(0,[z1,z2,z4,z5,z231,z6,z9]),(0,[z1,z2,z4,z28,z232,z5,z6]),(0,[z1,z2,z4,z233,z5,z6,z9]),(0,[z234,z1,z2,z4,z28,z5,z6])],[(0,[z0,z1,z82,z2,z4,z5,z6]),(0,[z1,z2,z235,z4,z5,z6,z9]),(0,[z158,z1,z2,z4,z5,z9,z77]),(0,[z1,z2,z4,z5,z236,z6,z9]),(0,[z33,z1,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z237,z6,z9])],[(0,[z53,z1,z2,z116,z5,z6,z9]),(1,[z238,z1,z2,z5,z6,z9])],[(0,[z239,z1,z2,z4,z5,z6,z9])],[(0,[z114,z1,z54,z2,z5,z6,z9])],[(0,[z53,z1,z2,z24,z5,z6,z9]),(0,[z1,z2,z4,z62,z5,z6,z9])]],
   [[(0,[z53,z1,z2,z159,z5,z6,z9]),(0,[z1,z2,z4,z240,z5,z6,z9]),(0,[z1,z2,z241,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z5,z242,z6])],[(0,[z1,z2,z4,z243,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z244]),(0,[z245,z1,z2,z4,z5,z6,z9]),(0,[z246,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z247,z4,z5,z6,z9]),(0,[z99,z0,z1,z2,z4,z5,z6]),(0,[z248,z0,z1,z2,z4,z5,z6])],[],[(1,[z1,z2,z4,z5,z200,z6]),(0,[z1,z2,z159,z4,z249,z5,z6]),(0,[z1,z2,z4,z250,z28,z5,z6])],[(0,[z1,z2,z251,z4,z5,z6,z9])],[(0,[z180,z90,z1,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z211,z6,z9]),(0,[z252,z1,z2,z4,z5,z6,z9])],[(0,[z16,z1,z79,z2,z4,z5,z6]),(0,[z0,z160,z1,z2,z4,z5,z6]),(0,[z1,z253,z2,z4,z5,z6,z9])],[(0,[z53,z1,z2,z254,z5,z6,z9]),(0,[z1,z2,z255,z4,z5,z6,z9])]],
   [[(0,[z1,z2,z4,z5,z6,z256,z9]),(0,[z95,z1,z2,z4,z5,z6,z9]),(0,[z257,z1,z2,z4,z5,z6,z9]),(0,[z258,z0,z1,z2,z4,z5,z6])],[(0,[z37,z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z4,z5,z6,z9,z113]),(0,[z0,z1,z2,z4,z5,z6,z17]),(0,[z1,z2,z4,z259,z5,z6,z9]),(0,[z1,z2,z4,z260,z5,z6,z9])],[(0,[z261,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z262,z6,z9]),(0,[z97,z1,z2,z4,z28,z5,z6]),(0,[z1,z263,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z103,z77]),(0,[z1,z2,z264,z4,z5,z6,z9])],[(0,[z265,z1,z2,z4,z5,z6,z9]),(0,[z94,z2,z4,z7,z5,z6,z9]),(0,[z1,z2,z4,z5,z266,z6,z9]),(0,[z1,z2,z4,z267,z5,z6,z9])],[(0,[z0,z16,z1,z2,z4,z5,z6]),(0,[z1,z2,z110,z4,z5,z6,z9]),(0,[z268,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z223])],[(0,[z269,z1,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z5,z117,z6]),(0,[z270,z1,z2,z4,z5,z6,z9]),(0,[z271,z1,z2,z4,z5,z6,z9]),(0,[z272,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z273,z43,z6]),(0,[z90,z1,z2,z4,z28,z6,z9]),(0,[z1,z2,z4,z5,z274,z6,z9]),(0,[z1,z2,z4,z5,z275,z6,z9])],[(0,[z160,z53,z1,z2,z5,z6,z9]),(0,[z34,z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z276,z4,z5,z6,z9]),(0,[z1,z2,z4,z24,z5,z6,z9])]],
   [[(0,[z0,z1,z54,z2,z4,z5,z6]),(0,[z1,z2,z277,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z57,z9]),(0,[z1,z2,z4,z278,z5,z6,z9]),(0,[z1,z2,z4,z279,z5,z6,z9])],[(0,[z1,z2,z4,z5,z6,z9,z280]),(0,[z34,z1,z2,z4,z5,z170,z9]),(0,[z1,z2,z4,z5,z281,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z282])],[(0,[z73,z1,z2,z4,z5,z6,z9]),(0,[z283,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z284,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z24,z5,z6])],[(0,[z42,z1,z2,z4,z28,z5,z6]),(0,[z248,z1,z2,z4,z5,z6,z9]),(0,[z285,z1,z2,z4,z5,z6,z9]),(0,[z238,z1,z2,z4,z5,z6,z9])],[(0,[z34,z1,z2,z4,z5,z9,z113]),(0,[z1,z2,z4,z5,z6,z9,z286]),(0,[z90,z1,z81,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z287,z6,z9])],[(0,[z1,z2,z4,z288,z5,z6,z9]),(0,[z53,z1,z2,z181,z5,z6,z9]),(0,[z1,z2,z4,z289,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z290]),(0,[z1,z66,z2,z4,z5,z6,z9]),(1,[z1,z79,z4,z5,z6,z88]),(0,[z1,z2,z4,z291,z5,z6,z9]),(1,[z1,z2,z4,z5,z51,z77])],[(0,[z292,z1,z2,z4,z5,z6,z9]),(0,[z293,z1,z2,z4,z5,z6,z9]),(0,[z1,z294,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z295]),(1,[z1,z2,z4,z28,z5,z6]),(0,[z0,z1,z2,z126,z4,z5,z6])],[(1,[z16,z2,z4,z5,z6,z17]),(0,[z160,z1,z2,z4,z28,z5,z6]),(1,[z1,z2,z4,z5,z296,z6]),(0,[z1,z81,z2,z4,z232,z6,z9]),(0,[z1,z2,z4,z254,z5,z6,z9]),(0,[z1,z2,z297,z4,z5,z6,z9]),(0,[z1,z2,z4,z298,z5,z6,z9])]],
   [[(0,[z1,z2,z299,z4,z5,z6,z9]),(0,[z300,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z301,z6,z9]),(0,[z1,z2,z4,z5,z302,z43,z9]),(0,[z303,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z161,z4,z28,z5,z6]),(0,[z1,z2,z4,z304,z5,z6,z9]),(0,[z1,z2,z4,z305,z5,z6,z9]),(0,[z0,z1,z2,z4,z5,z5,z6])],[(1,[z1,z2,z299,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z61]),(0,[z306,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z307,z5,z6,z9])],[(0,[z1,z2,z4,z5,z6,z308,z9]),(0,[z1,z2,z4,z5,z6,z9,z309]),(0,[z1,z2,z4,z5,z310,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z311]),(0,[z1,z2,z31,z4,z5,z6,z9]),(0,[z258,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z312,z5,z6,z9]),(0,[z1,z2,z313,z5,z6,z9,z113]),(0,[z90,z1,z2,z4,z232,z6,z9]),(0,[z1,z4,z232,z5,z47,z6,z9]),(0,[z314,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z315,z5,z6,z9])],[(1,[z1,z2,z4,z5,z273,z6]),(1,[z90,z1,z2,z4,z28,z6]),(0,[z316,z1,z2,z4,z5,z6,z9])],[(0,[z180,z1,z2,z4,z5,z6,z317]),(0,[z1,z2,z318,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z319,z6,z9]),(0,[z1,z2,z4,z320,z5,z6,z9]),(0,[z0,z1,z66,z2,z4,z5,z6]),(0,[z1,z2,z321,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z322]),(0,[z1,z2,z323,z4,z5,z6,z9])],[(0,[z99,z1,z2,z4,z62,z5,z6]),(0,[z1,z2,z4,z5,z6,z324,z9])],[(0,[z1,z2,z4,z5,z325,z6,z9]),(1,[z1,z2,z313,z5,z6,z9]),(0,[z326,z1,z2,z4,z5,z6,z9]),(1,[z1,z2,z4,z5,z327,z6]),(0,[z1,z2,z328,z4,z5,z6,z9]),(0,[z329,z1,z2,z4,z5,z6,z9])]],
   [[(0,[z1,z2,z330,z4,z5,z6,z9]),(0,[z331,z1,z2,z4,z5,z6,z9]),(0,[z332,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z333,z9]),(0,[z1,z2,z4,z5,z6,z9,z77])],[(0,[z1,z2,z4,z108,z5,z63,z9])],[(0,[z2,z3,z4,z181,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z334,z9]),(1,[z21,z1,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z6,z335,z9]),(0,[z1,z2,z4,z5,z51,z6,z77])],[(0,[z0,z1,z2,z4,z5,z6,z88])],[(0,[z1,z2,z4,z7,z5,z6,z9]),(0,[z2,z4,z7,z5,z43,z6,z9]),(0,[z34,z2,z4,z5,z6,z9,z113]),(0,[z1,z2,z336,z4,z5,z6,z9]),(0,[z97,z1,z79,z4,z5,z6,z9]),(1,[z99,z1,z2,z62,z5,z6]),(0,[z1,z2,z337,z4,z5,z6,z9])],[(0,[z1,z2,z4,z181,z5,z6,z9]),(0,[z338,z1,z2,z4,z5,z6,z9]),(0,[z0,z1,z81,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z339,z6,z9]),(0,[z1,z2,z4,z340,z5,z6,z9])],[(0,[z180,z1,z4,z232,z5,z6,z9]),(0,[z42,z1,z2,z4,z7,z6,z9]),(0,[z341,z1,z2,z4,z5,z6,z9]),(0,[z1,z342,z2,z4,z5,z6,z9])],[(0,[z343,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z344,z6,z9]),(0,[z55,z1,z2,z4,z181,z5,z9]),(0,[z345,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z346,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z5,z6,z57]),(0,[z1,z2,z4,z5,z347,z6,z9]),(0,[z1,z2,z4,z348,z5,z6,z9]),(0,[z349,z1,z2,z4,z5,z6,z9])]],
   [[(0,[z1,z350,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z351]),(0,[z158,z2,z4,z5,z170,z6,z9]),(0,[z1,z81,z2,z4,z5,z296,z6]),(0,[z0,z1,z2,z4,z5,z162,z6]),(0,[z15,z1,z2,z4,z62,z5,z6]),(0,[z1,z2,z4,z28,z5,z6,z63]),(0,[z352,z1,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z28,z6,z9])],[(0,[z1,z2,z4,z353,z5,z6,z9]),(0,[z1,z2,z4,z5,z354,z6,z9]),(0,[z1,z2,z355,z5,z43,z6,z9]),(0,[z1,z2,z4,z356,z5,z6,z9]),(0,[z1,z2,z357,z4,z5,z6,z9]),(0,[z358,z1,z2,z4,z5,z6,z9])],[(0,[z119,z1,z2,z32,z4,z5,z9])],[(0,[z1,z2,z4,z5,z6,z359,z9]),(0,[z360,z1,z2,z4,z5,z6,z9]),(0,[z361,z1,z2,z4,z5,z43,z9]),(0,[z34,z1,z2,z4,z5,z9,z77]),(0,[z1,z2,z4,z362,z5,z6,z9]),(0,[z1,z161,z4,z22,z5,z6,z9]),(0,[z90,z1,z2,z4,z28,z5,z6]),(0,[z95,z1,z2,z4,z5,z162,z9]),(0,[z1,z2,z4,z107,z5,z6,z9]),(0,[z1,z2,z363,z4,z5,z6,z9]),(0,[z1,z364,z2,z4,z5,z6,z9]),(0,[z169,z1,z2,z4,z28,z5,z6])],[(0,[z365,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z92])],[(0,[z137,z1,z2,z4,z5,z6,z9]),(0,[z1,z366,z2,z4,z5,z6,z9]),(0,[z367,z1,z2,z4,z5,z6,z9]),(1,[z1,z2,z4,z249,z5,z6])],[(0,[z1,z2,z4,z5,z6,z9,z368]),(0,[z1,z2,z4,z5,z6,z9,z9]),(0,[z1,z79,z2,z4,z28,z5,z6]),(0,[z1,z2,z4,z5,z6,z369,z9])],[(0,[z1,z2,z4,z232,z5,z6,z9]),(0,[z1,z370,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z371,z5,z6,z9]),(0,[z1,z372,z2,z4,z5,z6,z9])]],
   [[(0,[z1,z2,z4,z5,z373,z6,z9]),(0,[z95,z1,z4,z5,z162,z6,z9]),(0,[z1,z2,z374,z4,z5,z6,z9])],[(0,[z375,z1,z2,z4,z5,z6,z9]),(0,[z1,z54,z2,z161,z5,z6,z9]),(0,[z1,z2,z4,z5,z376,z6,z9]),(0,[z377,z1,z2,z4,z5,z6,z9]),(0,[z378,z1,z2,z4,z5,z6,z9])],[(0,[z379,z1,z2,z4,z5,z47,z6]),(0,[z1,z2,z380,z4,z5,z6,z9])],[(0,[z1,z381,z2,z4,z5,z6,z9]),(0,[z1,z2,z44,z4,z5,z6,z9])],[(0,[z382,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z383]),(0,[z1,z2,z384,z4,z5,z6,z9])],[(1,[z94,z2,z4,z7,z6,z9]),(0,[z0,z1,z2,z4,z22,z5,z6]),(0,[z1,z2,z4,z385,z5,z6,z9]),(0,[z1,z2,z159,z5,z6,z9,z178]),(0,[z386,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z299,z32,z4,z5,z6]),(0,[z1,z2,z4,z5,z387,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z388]),(0,[z1,z2,z4,z5,z98,z11,z6]),(0,[z389,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z193,z4,z28,z5,z6]),(0,[z64,z1,z2,z4,z5,z6,z9]),(0,[z0,z1,z390,z2,z4,z5,z6])],[(0,[z1,z2,z391,z4,z5,z6,z9]),(0,[z392,z1,z2,z4,z5,z6,z9])]],
   [[(0,[z1,z393,z2,z4,z5,z6,z9]),(0,[z1,z66,z2,z4,z5,z162,z9]),(0,[z1,z2,z4,z5,z6,z394,z9])],[(1,[z198,z1,z2,z5,z6,z9]),(0,[z1,z2,z4,z5,z395,z6,z9]),(1,[z1,z81,z4,z232,z6,z9]),(0,[z1,z2,z4,z5,z396,z6,z9])],[(0,[z1,z2,z4,z397,z5,z6,z9]),(0,[z398,z1,z2,z4,z5,z6,z63])],[(0,[z399,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z400,z6,z9]),(0,[z1,z401,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z5,z6,z113]),(0,[z1,z2,z4,z86,z5,z6,z9])],[(0,[z1,z2,z3,z4,z5,z6,z9]),(1,[z402,z1,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z403]),(0,[z404,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z17]),(0,[z1,z2,z116,z4,z254,z6,z9]),(0,[z405,z1,z2,z4,z5,z6,z9]),(0,[z406,z0,z1,z2,z4,z5,z6])],[(0,[z180,z1,z2,z4,z5,z6,z109]),(0,[z1,z2,z4,z407,z5,z6,z9]),(0,[z1,z2,z4,z5,z170,z6,z9]),(0,[z1,z2,z408,z4,z5,z6,z9]),(0,[z1,z2,z409,z4,z5,z6,z9]),(0,[z1,z2,z4,z410,z5,z6,z9]),(0,[z1,z2,z4,z411,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z412]),(0,[z1,z413,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z273,z6,z9]),(1,[z379,z1,z2,z4,z5,z6]),(0,[z414,z1,z2,z4,z5,z6,z9]),(0,[z0,z23,z1,z2,z4,z5,z6])],[(0,[z0,z114,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z415,z5,z6,z9])]],
   [[(0,[z1,z2,z4,z5,z6,z317,z9]),(0,[z416,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z417,z9]),(0,[z418,z1,z2,z4,z5,z6,z9])],[],[(0,[z1,z2,z4,z5,z419,z6,z9]),(0,[z420,z1,z2,z4,z5,z6,z9]),(0,[z421,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z159,z4,z5,z6,z282]),(0,[z23,z1,z2,z24,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z422])],[(0,[z423,z1,z2,z4,z5,z6,z9]),(0,[z23,z1,z2,z159,z5,z6,z9]),(0,[z424,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z425,z4,z5,z6,z9])],[(0,[z1,z426,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z427,z5,z6,z9]),(0,[z1,z2,z31,z4,z108,z5,z9])],[(1,[z1,z2,z428,z5,z6,z9]),(0,[z1,z2,z429,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z430,z6,z9]),(0,[z1,z2,z4,z28,z5,z6,z88]),(0,[z1,z2,z4,z5,z6,z9,z431])],[(0,[z180,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z432,z6,z9]),(0,[z1,z2,z4,z433,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z434]),(0,[z1,z2,z4,z5,z6,z435,z9])],[(1,[z1,z4,z5,z325,z6,z9]),(0,[z1,z2,z4,z5,z60,z6,z9]),(0,[z0,z1,z2,z4,z5,z11,z6]),(0,[z1,z2,z4,z22,z28,z5,z6]),(1,[z90,z1,z4,z47,z6,z9]),(0,[z1,z436,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z14,z5,z6]),(0,[z1,z390,z2,z4,z5,z6,z9])]],
   [[(0,[z1,z437,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z438,z5,z6,z9])],[(1,[z1,z2,z439,z5,z6,z9]),(0,[z1,z54,z4,z22,z5,z6,z9]),(0,[z1,z2,z440,z4,z5,z6,z9]),(0,[z97,z1,z4,z5,z98,z6,z9]),(0,[z0,z1,z2,z4,z5,z98,z6]),(0,[z1,z2,z4,z108,z6,z63,z9])],[(0,[z1,z2,z4,z5,z441,z6,z9]),(0,[z1,z2,z4,z5,z11,z6,z9]),(0,[z1,z2,z4,z28,z5,z162,z6]),(0,[z0,z1,z2,z116,z4,z5,z6]),(0,[z1,z2,z4,z442,z5,z6,z9]),(0,[z23,z1,z2,z4,z5,z9,z178]),(0,[z1,z2,z100,z4,z5,z6,z9])],[(0,[z443,z1,z2,z4,z5,z6,z9]),(0,[z114,z1,z2,z4,z5,z6,z9]),(0,[z1,z444,z2,z4,z5,z6,z9]),(0,[z158,z34,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z445,z5,z6,z9])],[(0,[z446,z1,z2,z4,z5,z6,z9]),(0,[z447,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z448,z6,z9]),(0,[z449,z1,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z5,z6,z224])],[(1,[z1,z2,z4,z5,z6,z317]),(0,[z450,z1,z2,z4,z5,z6,z9]),(0,[z147,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z5,z6,z9]),(0,[z10,z2,z4,z5,z11,z6,z9]),(0,[z1,z2,z4,z5,z84,z47,z6])]],
   [[(0,[z451,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z452,z5,z6,z9]),(0,[z1,z157,z2,z4,z5,z6,z9])],[(0,[z114,z1,z2,z181,z5,z6,z9]),(1,[z55,z1,z2,z4,z5,z9]),(0,[z34,z1,z2,z159,z4,z5,z9]),(0,[z0,z1,z2,z4,z5,z170,z6]),(0,[z453,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z108,z5,z6])],[(0,[z454,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z302,z6,z9]),(0,[z158,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z455,z4,z5,z6,z9]),(0,[z456,z1,z2,z4,z5,z6,z9]),(0,[z23,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z5,z6,z77]),(0,[z27,z1,z2,z4,z28,z5,z6])],[(0,[z1,z2,z4,z5,z457,z6,z9]),(0,[z1,z2,z4,z458,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z459,z9]),(0,[z1,z2,z4,z5,z460,z6,z9]),(0,[z1,z2,z461,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z462,z6,z9]),(0,[z0,z1,z2,z39,z4,z6,z9])],[(0,[z463,z1,z2,z4,z5,z6,z9]),(0,[z1,z464,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z267,z28,z5,z6]),(1,[z1,z2,z4,z28,z6,z29]),(0,[z1,z2,z465,z4,z5,z6,z9])],[(0,[z0,z1,z79,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z9,z88]),(0,[z1,z2,z254,z5,z117,z6,z9]),(0,[z1,z2,z4,z466,z5,z6,z9]),(0,[z99,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z467,z6,z9]),(0,[z1,z2,z159,z4,z5,z9,z178]),(0,[z1,z2,z4,z5,z468,z6,z9]),(0,[z1,z2,z4,z5,z469,z6,z9])]],
   [[(0,[z180,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z470,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z6,z9,z29])],[(0,[z53,z1,z2,z4,z28,z5,z6]),(1,[z1,z2,z4,z214,z5,z9]),(0,[z1,z2,z4,z471,z5,z6,z9]),(0,[z1,z2,z4,z5,z472,z6,z9]),(0,[z1,z2,z4,z5,z473,z6,z9])],[(0,[z1,z2,z128,z4,z5,z6,z9]),(0,[z10,z0,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z214,z181,z5,z9]),(0,[z1,z474,z2,z4,z5,z6,z9]),(0,[z94,z1,z81,z2,z4,z6,z9]),(0,[z0,z1,z2,z161,z4,z5,z6]),(0,[z0,z59,z1,z2,z4,z5,z6]),(0,[z234,z0,z1,z2,z4,z5,z6])],[(0,[z180,z37,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z32,z4,z5,z6]),(0,[z27,z158,z1,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z475,z6,z9]),(0,[z1,z2,z4,z5,z476,z6,z9]),(0,[z0,z1,z2,z4,z5,z51,z6]),(0,[z477,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z478,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z479,z9])],[(0,[z480,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z481,z5,z6,z9]),(1,[z10,z2,z4,z5,z11,z6]),(0,[z1,z2,z482,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z483,z6,z9]),(0,[z1,z66,z2,z4,z28,z5,z6]),(0,[z1,z2,z159,z4,z5,z6,z9]),(0,[z23,z1,z2,z4,z24,z5,z9]),(0,[z484,z0,z1,z2,z4,z5,z6]),(0,[z27,z1,z2,z4,z5,z51,z9])]],
   [[(0,[z1,z2,z4,z5,z47,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z485]),(0,[z1,z2,z4,z28,z5,z6,z9]),(0,[z15,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z2,z4,z5,z6,z9]),(0,[z486,z1,z2,z4,z5,z6,z9]),(0,[z90,z94,z1,z2,z4,z6,z9]),(0,[z1,z2,z4,z5,z487,z6,z9]),(0,[z1,z2,z4,z488,z5,z6,z9]),(0,[z1,z2,z489,z4,z5,z6,z9]),(0,[z1,z2,z197,z4,z5,z6,z9]),(0,[z1,z2,z490,z4,z5,z6,z9])],[],[(0,[z1,z2,z4,z5,z491,z6,z9]),(0,[z492,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z44,z116,z5,z6,z9])],[(0,[z493,z1,z2,z4,z5,z6,z9]),(1,[z1,z2,z4,z5,z302,z9]),(0,[z494,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z116,z4,z28,z5,z6])],[(0,[z1,z82,z2,z4,z5,z6,z9]),(0,[z361,z1,z2,z4,z5,z6,z9])],[(0,[z495,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z496]),(0,[z1,z2,z4,z5,z6,z9,z497]),(0,[z1,z498,z2,z4,z5,z6,z9]),(0,[z1,z499,z2,z4,z5,z6,z9]),(0,[z1,z500,z2,z4,z5,z6,z9]),(0,[z501,z1,z2,z4,z5,z6,z9]),(1,[z0,z1,z2,z4,z28,z6]),(0,[z1,z2,z70,z4,z5,z6,z9])],[(0,[z1,z1,z2,z4,z5,z6,z9]),(1,[z361,z1,z2,z4,z5,z9]),(0,[z1,z2,z502,z4,z5,z6,z9]),(0,[z1,z2,z4,z503,z5,z6,z9]),(0,[z1,z2,z504,z4,z5,z6,z9]),(1,[z1,z2,z4,z5,z6,z223])]],
   [[(0,[z160,z1,z2,z22,z5,z6,z9]),(0,[z1,z81,z2,z4,z47,z6,z9]),(0,[z1,z81,z4,z232,z5,z6,z9]),(0,[z1,z2,z4,z505,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z506]),(0,[z1,z164,z2,z4,z5,z6,z9])],[(0,[z1,z2,z40,z4,z5,z6,z9]),(0,[z443,z1,z2,z32,z4,z5,z6]),(0,[z1,z2,z4,z28,z5,z11,z6]),(0,[z1,z2,z4,z5,z507,z6,z9]),(0,[z1,z2,z508,z4,z5,z6,z9])],[(0,[z53,z1,z2,z3,z5,z6,z9]),(0,[z0,z1,z2,z4,z181,z5,z6]),(0,[z1,z2,z4,z5,z509,z6,z9]),(0,[z1,z2,z4,z510,z5,z6,z9])],[(0,[z180,z2,z32,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z511,z9]),(0,[z1,z2,z4,z512,z5,z6,z9]),(0,[z1,z66,z2,z4,z5,z57,z9]),(0,[z97,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z28,z5,z98,z6])],[(0,[z10,z1,z2,z4,z5,z6,z9]),(0,[z513,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z514,z4,z5,z6,z9]),(0,[z515,z0,z1,z2,z4,z5,z6])],[(0,[z516,z1,z2,z4,z5,z6,z9]),(0,[z1,z517,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z518,z5,z6,z9]),(0,[z519,z1,z2,z4,z5,z6,z9]),(0,[z520,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z521,z5,z6,z9]),(0,[z1,z2,z4,z522,z5,z6,z9])],[(1,[z1,z2,z4,z5,z6,z109]),(0,[z1,z2,z4,z28,z5,z6,z17]),(0,[z1,z2,z523,z4,z5,z6,z9]),(0,[z1,z2,z524,z4,z5,z6,z9]),(0,[z1,z4,z5,z162,z6,z57,z9]),(0,[z1,z2,z4,z5,z525,z6,z9]),(0,[z1,z2,z4,z526,z5,z6,z9])],[(1,[z443,z1,z2,z4,z5,z6]),(0,[z1,z2,z527,z4,z5,z6,z9]),(0,[z1,z2,z4,z181,z28,z5,z6]),(0,[z528,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z529,z6,z9])]],
   [[(0,[z1,z2,z4,z530,z5,z6,z9]),(0,[z1,z531,z2,z4,z5,z6,z9]),(0,[z27,z0,z1,z2,z4,z5,z6])],[(0,[z180,z1,z32,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z532]),(0,[z1,z2,z533,z4,z5,z6,z9]),(0,[z0,z1,z2,z39,z4,z5,z6])],[(0,[z1,z2,z4,z313,z5,z6,z9]),(0,[z1,z2,z4,z5,z11,z6,z88]),(0,[z1,z2,z4,z5,z534,z6,z9]),(0,[z1,z2,z4,z28,z5,z117,z6]),(0,[z1,z2,z4,z5,z6,z9,z535]),(0,[z1,z2,z4,z5,z188,z6,z63]),(0,[z398,z1,z2,z4,z5,z6,z9])],[(0,[z1,z4,z5,z325,z43,z6,z9]),(0,[z1,z2,z4,z28,z5,z170,z6]),(1,[z1,z2,z44,z254,z6,z9]),(0,[z0,z1,z2,z4,z5,z6,z103])],[(0,[z1,z2,z536,z4,z5,z6,z9]),(0,[z42,z0,z1,z2,z4,z5,z6]),(0,[z2,z4,z5,z170,z6,z9,z113]),(0,[z1,z537,z2,z4,z5,z6,z9])],[(1,[z1,z2,z355,z5,z6,z9]),(0,[z538,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z539,z5,z6,z9]),(0,[z0,z1,z2,z4,z5,z540,z6])],[(0,[z1,z2,z4,z541,z5,z6,z9]),(0,[z95,z1,z66,z4,z5,z6,z9]),(1,[z1,z2,z100,z5,z6,z103]),(0,[z1,z2,z4,z250,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z542])],[(0,[z1,z2,z4,z5,z543,z6,z9]),(0,[z1,z2,z544,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z545,z9]),(0,[z546,z1,z2,z4,z5,z6,z9]),(1,[z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z547,z6,z9])]],
   [[(0,[z21,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z548,z6,z9])],[(0,[z1,z2,z4,z5,z549,z6,z9]),(0,[z1,z2,z4,z5,z550,z6,z9]),(0,[z1,z2,z4,z5,z551,z6,z9]),(0,[z99,z1,z2,z62,z5,z6,z9])],[(0,[z1,z2,z32,z4,z5,z6,z9]),(0,[z37,z82,z2,z4,z5,z6,z9]),(0,[z552,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z553,z4,z5,z6,z9])],[(0,[z554,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z555,z4,z5,z6,z9]),(0,[z1,z556,z2,z4,z5,z6,z9]),(0,[z114,z1,z2,z116,z5,z6,z9]),(0,[z99,z114,z1,z2,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z557]),(0,[z1,z2,z4,z5,z6,z9,z61]),(0,[z1,z558,z2,z4,z5,z6,z9])],[(0,[z1,z2,z355,z4,z5,z6,z9]),(0,[z158,z1,z2,z4,z108,z5,z9]),(0,[z33,z1,z2,z4,z5,z63,z9])],[(0,[z1,z2,z439,z32,z5,z6,z9]),(1,[z42,z2,z4,z43,z6,z9]),(0,[z1,z54,z2,z4,z28,z5,z6]),(0,[z97,z1,z2,z4,z5,z6,z9]),(0,[z559,z1,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z254,z5,z6]),(0,[z560,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z5,z5,z6])],[(0,[z1,z2,z439,z4,z5,z6,z9]),(0,[z114,z1,z2,z24,z5,z6,z9]),(0,[z1,z2,z4,z5,z561,z6,z9]),(0,[z515,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z562,z5,z6,z9])],[(0,[z90,z37,z1,z4,z5,z6,z9]),(0,[z53,z114,z2,z4,z5,z6,z9]),(0,[z114,z1,z2,z159,z5,z6,z9]),(0,[z1,z563,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z5,z6,z178]),(0,[z1,z2,z100,z4,z5,z6,z103]),(0,[z1,z2,z4,z5,z564,z6,z9]),(0,[z565,z1,z2,z4,z5,z6,z9])]],
   [[(0,[z566,z1,z2,z4,z5,z6,z9]),(0,[z16,z2,z4,z5,z6,z9,z17]),(0,[z1,z2,z4,z5,z567,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z568])],[(0,[z1,z2,z4,z569,z5,z6,z9]),(0,[z570,z1,z2,z4,z5,z6,z9]),(0,[z238,z1,z2,z5,z11,z6,z9]),(0,[z571,z1,z2,z4,z5,z6,z9]),(0,[z572,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z573,z4,z5,z6,z9]),(0,[z574,z1,z2,z4,z5,z6,z9])],[(0,[z27,z15,z1,z2,z4,z5,z6])],[(0,[z10,z97,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z575,z6,z9]),(0,[z1,z2,z4,z576,z5,z6,z9]),(0,[z1,z2,z4,z249,z5,z6,z9]),(0,[z1,z2,z39,z4,z5,z6,z9])],[(0,[z0,z34,z1,z2,z4,z5,z6]),(0,[z577,z1,z2,z4,z5,z6,z9])],[(0,[z114,z1,z2,z254,z5,z6,z9]),(0,[z1,z2,z3,z4,z28,z5,z6]),(0,[z1,z2,z4,z578,z5,z6,z9]),(0,[z1,z2,z31,z4,z5,z146,z6]),(0,[z1,z2,z4,z225,z28,z5,z6])],[(0,[z579,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z128,z5,z6,z9,z113]),(0,[z1,z580,z2,z4,z5,z6,z9])]],
   [[(1,[z30,z1,z2,z4,z6,z9]),(0,[z94,z1,z2,z4,z5,z60,z6]),(0,[z27,z34,z1,z2,z4,z5,z9]),(0,[z160,z1,z2,z161,z5,z6,z9]),(0,[z33,z1,z2,z4,z28,z5,z6]),(0,[z0,z1,z2,z4,z28,z5,z6])],[(1,[z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z43,z6,z9]),(0,[z1,z2,z4,z5,z162,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z581])],[(0,[z1,z2,z4,z582,z5,z6,z9]),(0,[z53,z2,z4,z181,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z583]),(0,[z1,z2,z4,z5,z584,z6,z9]),(0,[z160,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z585,z5,z6,z9]),(0,[z586,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z587,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z29]),(0,[z1,z2,z4,z588,z5,z6,z9])],[(0,[z1,z2,z4,z5,z589,z6,z9]),(0,[z1,z2,z161,z4,z5,z6,z9]),(0,[z1,z2,z4,z590,z5,z6,z9]),(0,[z591,z1,z2,z4,z5,z6,z9])],[(0,[z592,z1,z2,z4,z5,z6,z9]),(0,[z90,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z62,z28,z5,z6])],[(0,[z1,z2,z4,z5,z593,z6,z9]),(0,[z37,z1,z4,z232,z5,z6,z9]),(0,[z594,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z595,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z596,z6,z9])],[(0,[z97,z16,z1,z2,z4,z5,z6]),(0,[z1,z2,z597,z4,z5,z6,z9]),(0,[z379,z1,z2,z4,z5,z6,z9])],[(0,[z402,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z598,z6,z9]),(0,[z1,z2,z44,z4,z117,z6,z9]),(0,[z599,z1,z2,z4,z5,z6,z9])]],
   [[(0,[z0,z37,z1,z2,z4,z5,z6]),(0,[z1,z600,z2,z4,z5,z6,z9]),(1,[z1,z66,z4,z5,z57,z9]),(0,[z601,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z24,z5,z6,z9,z178]),(0,[z1,z2,z4,z5,z602,z6,z9])],[(0,[z94,z1,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z159,z4,z5,z6]),(0,[z1,z2,z4,z5,z603,z6,z9]),(0,[z406,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z604,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z605]),(0,[z33,z158,z1,z2,z4,z5,z9]),(0,[z606,z1,z2,z4,z5,z6,z9]),(0,[z607,z1,z2,z4,z5,z6,z9])],[(0,[z42,z1,z81,z2,z4,z6,z9]),(0,[z1,z2,z608,z4,z5,z6,z9]),(0,[z609,z1,z2,z4,z5,z6,z9])],[(0,[z1,z610,z2,z4,z5,z6,z9]),(0,[z1,z2,z611,z4,z5,z6,z9]),(0,[z1,z2,z100,z4,z28,z5,z6])],[(0,[z1,z612,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z613,z9]),(0,[z0,z1,z2,z4,z232,z5,z6]),(0,[z95,z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z4,z28,z5,z6,z103])],[(1,[z119,z1,z2,z4,z5,z9]),(0,[z53,z1,z2,z5,z6,z9,z103]),(0,[z614,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z615]),(0,[z1,z79,z4,z5,z6,z9,z88]),(0,[z1,z2,z4,z5,z327,z6,z9]),(0,[z616,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z51,z9,z77])],[(1,[z1,z2,z4,z5,z6,z403]),(0,[z1,z2,z4,z5,z296,z6,z9])]],
   [[(0,[z1,z2,z4,z5,z6,z617,z9]),(0,[z424,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z428,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z618]),(0,[z1,z81,z2,z4,z5,z6,z92]),(0,[z1,z2,z619,z4,z5,z6,z9]),(0,[z1,z2,z44,z4,z254,z6,z9]),(0,[z1,z620,z2,z4,z5,z6,z9])],[(0,[z1,z621,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z622]),(0,[z1,z2,z623,z4,z5,z6,z9]),(0,[z624,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z625,z6,z9]),(0,[z1,z2,z4,z626,z5,z6,z9]),(0,[z1,z2,z4,z5,z540,z6,z9])],[(0,[z1,z2,z71,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z627]),(0,[z628,z1,z2,z4,z5,z6,z9]),(0,[z629,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z630,z6,z9]),(0,[z1,z81,z2,z4,z5,z6,z9]),(0,[z1,z631,z2,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z5,z6,z29])],[(0,[z1,z2,z71,z32,z4,z6,z9]),(0,[z1,z2,z4,z632,z5,z6,z9]),(0,[z1,z2,z4,z5,z633,z6,z9]),(0,[z1,z2,z4,z5,z634,z6,z9]),(1,[z1,z2,z4,z108,z63,z9])],[(1,[z1,z2,z40,z4,z5,z9]),(0,[z1,z2,z428,z5,z43,z6,z9]),(0,[z0,z158,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z9,z635]),(0,[z1,z2,z636,z4,z5,z6,z9]),(0,[z637,z1,z2,z4,z5,z6,z9]),(0,[z23,z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z4,z24,z28,z5,z6])],[(0,[z1,z2,z638,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z639,z6,z9]),(0,[z206,z1,z2,z4,z5,z6,z9]),(1,[z33,z1,z2,z31,z4,z9]),(0,[z1,z2,z4,z28,z5,z50,z6]),(0,[z640,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z641,z4,z5,z6,z9]),(0,[z90,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z642,z4,z5,z6,z9])],[(0,[z94,z1,z2,z4,z5,z6,z403]),(0,[z95,z158,z1,z2,z4,z5,z9]),(0,[z0,z1,z2,z4,z5,z47,z6]),(0,[z1,z2,z4,z5,z242,z6,z9])]],
   [[(0,[z643,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z644,z4,z5,z6,z9]),(0,[z1,z2,z4,z108,z5,z6,z9]),(0,[z33,z1,z2,z31,z4,z6,z9]),(0,[z1,z2,z4,z645,z5,z6,z9])],[(0,[z1,z2,z4,z5,z6,z646,z9]),(0,[z1,z2,z647,z4,z5,z6,z9]),(0,[z95,z1,z2,z4,z5,z57,z9]),(0,[z1,z79,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z648,z5,z6,z9]),(0,[z1,z649,z2,z4,z5,z6,z9])],[(0,[z650,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z651,z9]),(0,[z1,z2,z4,z5,z652,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z653]),(0,[z1,z2,z654,z4,z5,z6,z9]),(0,[z655,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z28,z5,z656,z6]),(0,[z217,z0,z1,z2,z4,z5,z6]),(1,[z27,z15,z1,z2,z4,z5])],[(0,[z1,z2,z4,z5,z6,z9,z657])],[(0,[z180,z1,z82,z4,z5,z6,z9]),(0,[z658,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z659,z5,z6,z9]),(0,[z1,z2,z4,z254,z28,z5,z6]),(0,[z1,z2,z4,z5,z660,z6,z9])],[(0,[z1,z2,z4,z5,z6,z9,z661]),(0,[z97,z1,z2,z4,z5,z6,z88])],[(0,[z114,z1,z2,z3,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z17,z88]),(0,[z662,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z116,z5,z117,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z103]),(0,[z1,z2,z663,z4,z5,z6,z9]),(0,[z33,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z656,z6,z9]),(0,[z0,z0,z1,z2,z4,z5,z6])],[(1,[z180,z32,z4,z5,z6,z9]),(0,[z1,z2,z664,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z665,z6,z9]),(0,[z1,z2,z31,z4,z28,z5,z6])]],
   [[(0,[z160,z1,z54,z4,z5,z6,z9]),(0,[z666,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z327,z117,z6]),(0,[z1,z2,z4,z667,z5,z6,z9])],[(0,[z1,z2,z4,z668,z5,z6,z9]),(0,[z1,z2,z669,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z11,z129,z9]),(0,[z1,z2,z4,z5,z670,z6,z9]),(0,[z1,z2,z671,z4,z5,z6,z9])],[(0,[z672,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z673,z5,z6,z9]),(0,[z1,z2,z674,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z675,z9]),(0,[z1,z2,z4,z5,z188,z6,z9]),(0,[z1,z2,z4,z28,z28,z5,z6]),(0,[z1,z2,z321,z4,z28,z5,z6]),(0,[z1,z2,z4,z5,z6,z9,z676])],[(0,[z16,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z677,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z678,z9]),(0,[z1,z2,z4,z5,z117,z6,z9])],[(0,[z34,z1,z2,z4,z108,z5,z9]),(0,[z1,z2,z62,z5,z6,z9,z103]),(0,[z1,z679,z2,z4,z5,z6,z9])],[(0,[z158,z1,z66,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z680,z6,z9]),(0,[z1,z681,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z682,z5,z6,z9]),(0,[z1,z2,z44,z4,z5,z200,z6]),(0,[z683,z1,z2,z4,z5,z6,z9]),(1,[z398,z1,z2,z4,z5,z6])],[(0,[z1,z684,z2,z4,z5,z6,z9]),(0,[z494,z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z4,z5,z685,z6,z9])],[(0,[z1,z82,z2,z4,z28,z5,z6]),(0,[z160,z114,z1,z2,z5,z6,z9]),(0,[z1,z2,z4,z686,z5,z6,z9]),(0,[z90,z1,z2,z4,z47,z6,z9]),(0,[z687,z1,z2,z4,z5,z6,z9]),(0,[z206,z1,z2,z4,z5,z117,z6]),(0,[z1,z2,z159,z4,z24,z5,z9]),(1,[z1,z2,z4,z5,z6,z282])]],
   [[(0,[z234,z1,z2,z4,z5,z6,z9]),(0,[z1,z81,z2,z39,z4,z6,z9]),(0,[z1,z2,z4,z5,z6,z688,z9])],[(0,[z689,z1,z2,z4,z5,z6,z9]),(0,[z690,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z691,z6,z9]),(0,[z1,z2,z692,z4,z5,z6,z9]),(0,[z1,z2,z44,z254,z5,z6,z9])],[(1,[z1,z2,z5,z211,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z693]),(0,[z1,z2,z4,z5,z6,z9,z694]),(0,[z1,z2,z4,z695,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z9,z178])],[(0,[z1,z2,z4,z5,z696,z6,z9]),(0,[z697,z1,z2,z4,z5,z6,z9]),(0,[z95,z0,z1,z2,z4,z5,z6]),(0,[z698,z1,z2,z4,z5,z6,z9]),(0,[z33,z1,z2,z31,z4,z5,z9])],[(0,[z1,z2,z4,z5,z6,z699,z9]),(0,[z700,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z701,z4,z5,z6,z9]),(0,[z160,z1,z161,z4,z5,z6,z9]),(0,[z702,z1,z2,z4,z5,z6,z9]),(0,[z484,z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z703,z9])],[(1,[z1,z2,z159,z5,z9,z178]),(0,[z1,z2,z4,z5,z704,z6,z9])],[(0,[z1,z2,z4,z5,z705,z6,z9]),(0,[z1,z2,z4,z706,z5,z6,z9])],[(0,[z402,z1,z4,z5,z43,z6,z9]),(0,[z27,z1,z2,z4,z5,z6,z77])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z114,z1,z2,z5,z6,z282]),(0,[z707,z1,z4,z5,z6,z9]),(0,[z708,z1,z2,z4,z5,z9])],[(0,[z709,z1,z2,z4,z5,z6]),(0,[z1,z2,z710,z4,z6,z9]),(0,[z1,z2,z4,z5,z711,z6]),(0,[z1,z2,z712,z4,z6,z9]),(0,[z1,z81,z2,z4,z84,z6]),(0,[z1,z2,z4,z5,z713,z6]),(0,[z1,z2,z4,z714,z5,z6]),(0,[z1,z2,z24,z715,z5,z9])],[(0,[z1,z2,z4,z5,z716,z9]),(0,[z1,z2,z439,z28,z5,z6]),(0,[z160,z1,z555,z5,z6,z9]),(0,[z1,z2,z4,z28,z410,z6]),(0,[z1,z2,z159,z715,z5,z9])],[(0,[z1,z2,z717,z5,z6,z9]),(0,[z30,z1,z2,z4,z28,z6]),(0,[z1,z718,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z719]),(0,[z1,z2,z4,z5,z720,z9]),(0,[z1,z2,z721,z5,z6,z9])],[(0,[z1,z2,z71,z4,z722,z6]),(0,[z1,z4,z5,z723,z6,z9]),(0,[z1,z724,z4,z5,z6,z9]),(0,[z725,z1,z2,z5,z6,z9])],[(0,[z119,z1,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z726,z9]),(0,[z1,z2,z4,z28,z487,z6]),(0,[z1,z2,z4,z28,z108,z63])],[(0,[z1,z2,z4,z28,z668,z6]),(0,[z1,z2,z4,z5,z6,z403]),(0,[z42,z2,z4,z727,z6,z9]),(0,[z1,z2,z4,z5,z728,z6]),(0,[z1,z2,z4,z5,z729,z6])],[(0,[z1,z2,z4,z5,z730,z9]),(0,[z1,z731,z4,z5,z6,z9]),(0,[z42,z402,z4,z43,z6,z9])]],
   [[(0,[z1,z2,z4,z5,z732,z6]),(0,[z1,z2,z733,z5,z6,z9]),(0,[z64,z2,z4,z225,z5,z6])],[(0,[z1,z2,z4,z734,z5,z9]),(0,[z99,z1,z2,z5,z387,z6]),(0,[z2,z4,z7,z727,z6,z9]),(0,[z1,z2,z735,z4,z6,z9])],[(0,[z1,z2,z4,z5,z6,z736]),(0,[z1,z2,z4,z5,z737,z9]),(0,[z160,z1,z161,z5,z6,z9]),(0,[z1,z2,z4,z738,z6,z9]),(0,[z739,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z108,z63,z9]),(0,[z1,z2,z31,z735,z4,z9])],[(0,[z1,z2,z4,z5,z722,z6]),(0,[z34,z2,z4,z5,z740,z9]),(0,[z10,z381,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z741]),(0,[z742,z2,z4,z5,z6,z9]),(0,[z1,z164,z4,z5,z6,z88]),(0,[z33,z1,z2,z31,z4,z9])],[(0,[z443,z1,z2,z40,z4,z5]),(0,[z361,z1,z2,z355,z5,z9]),(0,[z73,z361,z1,z2,z4,z5]),(0,[z0,z158,z2,z4,z5,z170]),(0,[z1,z2,z4,z5,z743,z6])],[(0,[z34,z413,z2,z4,z5,z9]),(0,[z1,z2,z4,z744,z6,z9]),(0,[z1,z2,z745,z5,z6,z9]),(1,[z1,z2,z715,z5,z9])],[(0,[z1,z2,z4,z5,z6,z746]),(0,[z1,z2,z4,z28,z151,z6]),(0,[z1,z2,z197,z5,z50,z6]),(0,[z1,z2,z4,z28,z6,z335])]],
   [[(0,[z1,z2,z4,z5,z747,z9])],[(0,[z158,z2,z4,z5,z170,z9]),(0,[z1,z2,z748,z5,z6,z9]),(0,[z1,z81,z2,z4,z28,z6]),(0,[z1,z2,z110,z4,z6,z9]),(0,[z1,z2,z749,z4,z5,z6]),(0,[z27,z15,z1,z2,z4,z5])],[(0,[z1,z2,z4,z750,z5,z9]),(0,[z1,z2,z4,z5,z740,z9])],[(0,[z1,z355,z5,z325,z6,z9]),(0,[z1,z751,z4,z5,z6,z9]),(0,[z0,z1,z2,z4,z340,z6]),(0,[z0,z1,z2,z752,z5,z6])],[(0,[z2,z753,z4,z5,z6,z9]),(0,[z1,z2,z754,z5,z6,z9]),(0,[z1,z2,z4,z5,z129,z9]),(0,[z1,z2,z5,z755,z6,z9]),(0,[z0,z1,z2,z756,z4,z6])],[(0,[z119,z1,z2,z4,z28,z5])],[(0,[z119,z1,z2,z439,z5,z9]),(0,[z1,z2,z4,z757,z6,z9])],[(0,[z1,z2,z4,z5,z6,z758]),(0,[z158,z1,z2,z128,z5,z9]),(0,[z0,z21,z1,z2,z4,z5]),(0,[z99,z1,z2,z14,z5,z6])]],
   [[(0,[z1,z2,z759,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z760]),(0,[z16,z2,z4,z5,z242,z6]),(0,[z1,z2,z4,z5,z6,z761])],[(0,[z180,z40,z32,z4,z5,z9]),(0,[z1,z2,z44,z254,z200,z6])],[(0,[z1,z753,z4,z5,z6,z9]),(0,[z762,z1,z2,z4,z6,z9])],[(0,[z1,z2,z763,z5,z6,z9]),(0,[z1,z764,z4,z5,z6,z9]),(0,[z765,z1,z2,z4,z5,z6]),(0,[z1,z2,z766,z5,z6,z9])],[(0,[z767,z1,z2,z4,z5,z6]),(0,[z1,z2,z721,z117,z6,z9]),(0,[z398,z1,z2,z4,z5,z6]),(0,[z152,z1,z2,z4,z28,z6])],[(0,[z1,z2,z5,z768,z6,z9]),(0,[z769,z1,z2,z4,z6,z9]),(0,[z1,z2,z254,z395,z6,z9]),(0,[z770,z1,z2,z4,z5,z6]),(0,[z1,z2,z611,z4,z28,z6]),(0,[z1,z2,z100,z771,z5,z6])],[(0,[z1,z2,z4,z28,z5,z302]),(0,[z1,z2,z4,z5,z772,z6]),(0,[z1,z2,z771,z5,z6,z103])],[(0,[z180,z753,z4,z5,z6,z9]),(0,[z198,z1,z2,z299,z5,z6]),(0,[z206,z1,z2,z4,z5,z6]),(0,[z406,z1,z2,z4,z5,z224])]],
   [[(0,[z1,z4,z5,z773,z6,z9]),(0,[z774,z1,z2,z4,z5,z9])],[(0,[z1,z2,z5,z211,z6,z9]),(0,[z1,z2,z4,z5,z146,z6]),(0,[z1,z2,z735,z4,z108,z9]),(0,[z169,z2,z4,z5,z242,z6])],[(0,[z30,z1,z2,z40,z4,z9]),(0,[z10,z2,z5,z11,z211,z6])],[(0,[z1,z4,z5,z775,z6,z9]),(0,[z90,z0,z1,z4,z47,z6]),(0,[z1,z2,z4,z28,z107,z6]),(0,[z1,z2,z4,z28,z6,z92]),(0,[z0,z1,z2,z110,z4,z6]),(0,[z1,z2,z5,z776,z6,z9]),(0,[z0,z1,z2,z4,z108,z63])],[(0,[z1,z2,z4,z5,z6,z777]),(0,[z402,z1,z428,z5,z6,z9]),(0,[z1,z2,z159,z5,z9,z178])],[(0,[z1,z2,z24,z5,z699,z9]),(0,[z1,z2,z4,z28,z320,z6]),(0,[z1,z2,z4,z5,z6,z778])],[(0,[z1,z2,z4,z5,z6,z779])],[(0,[z1,z2,z780,z5,z6,z9]),(0,[z1,z612,z4,z5,z6,z88])]],
   [[(0,[z238,z1,z2,z5,z6,z9]),(0,[z781,z1,z2,z4,z5,z6]),(0,[z90,z1,z81,z4,z28,z6])],[(0,[z1,z2,z4,z782,z5,z6]),(0,[z73,z1,z2,z355,z5,z6])],[(0,[z1,z2,z4,z5,z783,z6]),(0,[z1,z784,z2,z4,z5,z6]),(0,[z424,z390,z2,z4,z5,z6])],[(0,[z785,z1,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z786,z6]),(0,[z0,z1,z2,z128,z5,z6]),(0,[z1,z2,z4,z5,z6,z787])],[(0,[z1,z2,z4,z5,z788,z9])],[(0,[z402,z73,z1,z4,z5,z6]),(0,[z1,z2,z4,z28,z132,z6])],[(0,[z1,z2,z4,z5,z6,z789]),(0,[z42,z2,z4,z273,z43,z6]),(0,[z402,z361,z1,z4,z5,z9]),(0,[z1,z790,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z791,z6])],[(0,[z1,z2,z439,z299,z5,z6]),(0,[z1,z2,z792,z5,z6,z9]),(0,[z1,z2,z4,z5,z200,z6]),(0,[z1,z2,z44,z254,z6,z61]),(0,[z1,z2,z4,z5,z793,z6]),(0,[z1,z2,z794,z28,z5,z6])]],
   [[],[(0,[z180,z393,z4,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z795]),(1,[z1,z4,z796,z6,z9]),(0,[z1,z2,z44,z254,z28,z6])],[(0,[z180,z119,z32,z4,z5,z9]),(0,[z1,z2,z4,z28,z49,z6])],[(0,[z1,z2,z4,z5,z6,z797]),(0,[z90,z1,z2,z4,z60,z6]),(0,[z90,z1,z4,z28,z47,z6]),(0,[z798,z1,z2,z4,z5,z9]),(0,[z1,z2,z4,z721,z6,z9]),(0,[z1,z2,z159,z28,z5,z178])],[(0,[z2,z4,z5,z11,z799,z6])],[(0,[z1,z54,z724,z5,z6,z9])],[(0,[z1,z2,z4,z5,z6,z800]),(0,[z10,z238,z2,z5,z11,z6]),(0,[z90,z1,z157,z4,z28,z6]),(0,[z1,z81,z4,z232,z296,z6])],[(0,[z180,z71,z32,z4,z6,z9]),(0,[z801,z1,z2,z4,z5,z6]),(0,[z149,z2,z4,z5,z6,z17])]],
   [[(0,[z1,z2,z802,z4,z5,z6]),(0,[z42,z2,z4,z302,z43,z9]),(0,[z90,z1,z2,z4,z84,z6]),(0,[z803,z1,z2,z5,z6,z9]),(0,[z33,z1,z2,z735,z4,z9])],[(0,[z1,z2,z4,z5,z804,z9]),(0,[z1,z4,z5,z805,z6,z9])],[(0,[z1,z2,z4,z5,z6,z806]),(0,[z0,z198,z1,z2,z5,z6]),(0,[z807,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z808,z6,z9]),(0,[z2,z4,z5,z740,z9,z113]),(0,[z0,z1,z2,z4,z376,z6])],[(0,[z1,z2,z4,z5,z809,z6]),(0,[z1,z2,z810,z5,z6,z9]),(0,[z1,z2,z4,z5,z811,z9]),(0,[z1,z2,z812,z5,z6,z9]),(0,[z1,z2,z384,z62,z5,z6]),(0,[z1,z2,z4,z28,z5,z813])],[(0,[z814,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z815]),(0,[z42,z4,z325,z43,z6,z9]),(0,[z2,z4,z5,z799,z6,z9]),(0,[z1,z2,z4,z5,z816,z6])],[(0,[z34,z2,z619,z4,z5,z9]),(0,[z1,z2,z5,z211,z129,z9])],[(0,[z1,z2,z817,z5,z6,z9]),(0,[z1,z2,z4,z5,z818,z9]),(0,[z1,z2,z116,z327,z117,z6]),(0,[z819,z1,z2,z4,z5,z51])],[(0,[z1,z2,z4,z5,z820,z6])]],
   [[(0,[z1,z2,z71,z4,z28,z6]),(0,[z90,z643,z1,z4,z6,z9]),(0,[z53,z2,z671,z5,z6,z9]),(0,[z34,z2,z4,z5,z9,z113]),(0,[z23,z1,z2,z415,z5,z9]),(0,[z1,z2,z4,z5,z6,z821]),(0,[z1,z2,z822,z4,z5,z9])],[(0,[z1,z2,z823,z5,z6,z9]),(0,[z1,z2,z428,z28,z5,z6]),(0,[z1,z161,z724,z5,z6,z9]),(0,[z1,z2,z4,z5,z6,z824]),(0,[z0,z1,z2,z4,z107,z6]),(0,[z1,z2,z116,z117,z6,z9]),(0,[z0,z1,z2,z39,z4,z6])],[(0,[z1,z2,z4,z28,z5,z6]),(0,[z1,z2,z482,z4,z28,z6])],[(0,[z1,z2,z5,z825,z6,z9]),(0,[z826,z1,z4,z5,z6,z9]),(0,[z402,z1,z4,z5,z302,z9]),(0,[z34,z1,z2,z128,z5,z9]),(0,[z16,z2,z4,z5,z6,z17]),(0,[z0,z827,z1,z2,z4,z5])],[(0,[z30,z119,z1,z2,z4,z9]),(0,[z828,z1,z2,z4,z5,z6])],[(0,[z1,z2,z128,z5,z6,z9]),(0,[z0,z238,z1,z2,z5,z6]),(0,[z1,z2,z4,z5,z6,z61]),(0,[z0,z1,z2,z4,z5,z747])],[(0,[z1,z2,z829,z5,z6,z9]),(0,[z1,z2,z4,z830,z6,z9]),(0,[z1,z4,z5,z831,z6,z9])],[(0,[z1,z2,z4,z832,z5,z9]),(0,[z833,z1,z2,z4,z5,z6]),(0,[z1,z2,z428,z5,z273,z6]),(0,[z1,z2,z4,z107,z11,z6])]],
   [[(0,[z1,z2,z4,z5,z6,z834]),(0,[z1,z2,z4,z28,z561,z6]),(0,[z1,z2,z4,z5,z835,z9]),(0,[z90,z1,z2,z4,z28,z6]),(0,[z423,z1,z2,z4,z28,z6])],[(0,[z1,z2,z4,z5,z805,z6]),(0,[z1,z2,z4,z28,z5,z720])],[(0,[z180,z443,z32,z4,z5,z6]),(0,[z2,z4,z5,z799,z6,z17]),(0,[z836,z2,z4,z5,z6,z9]),(0,[z1,z2,z159,z249,z5,z178]),(0,[z258,z1,z2,z4,z5,z540])],[(0,[z1,z2,z4,z5,z327,z6]),(0,[z33,z1,z2,z31,z4,z28])],[(0,[z1,z2,z428,z5,z302,z9]),(0,[z1,z2,z837,z5,z6,z9]),(0,[z1,z2,z4,z107,z6,z17]),(0,[z1,z2,z4,z5,z838,z6]),(0,[z827,z1,z2,z4,z5,z9])],[(0,[z53,z1,z2,z214,z5,z9]),(0,[z1,z2,z839,z5,z6,z9]),(0,[z95,z1,z4,z5,z162,z9])],[(0,[z331,z1,z2,z159,z5,z9]),(0,[z840,z1,z2,z4,z5,z9])],[(0,[z180,z30,z1,z4,z6,z9]),(0,[z1,z2,z4,z5,z841,z6]),(0,[z34,z2,z4,z28,z5,z113]),(0,[z1,z2,z4,z28,z6,z290]),(0,[z1,z2,z39,z4,z6,z92]),(1,[z819,z1,z2,z4,z5])]],
   [[(0,[z1,z2,z4,z5,z842,z6]),(0,[z1,z2,z4,z843,z5,z6])],[(0,[z1,z2,z4,z5,z6,z844]),(0,[z1,z2,z4,z5,z799,z6]),(0,[z0,z1,z81,z4,z232,z6]),(0,[z248,z59,z2,z4,z5,z6])],[(0,[z1,z2,z110,z4,z6,z92]),(0,[z1,z2,z4,z522,z28,z6])],[(0,[z1,z2,z845,z5,z6,z9]),(0,[z1,z2,z846,z5,z6,z9]),(0,[z1,z2,z4,z5,z847,z6]),(0,[z1,z2,z4,z5,z6,z848])],[(0,[z53,z2,z181,z5,z6,z9]),(0,[z402,z1,z355,z5,z6,z9]),(0,[z27,z1,z2,z4,z5,z74]),(0,[z158,z620,z2,z4,z5,z9]),(0,[z1,z4,z796,z47,z6,z9]),(0,[z1,z4,z232,z796,z6,z9]),(0,[z1,z2,z4,z5,z849,z6]),(0,[z850,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z28,z602,z6])],[(0,[z851,z1,z2,z4,z5,z6]),(0,[z365,z1,z2,z4,z28,z6]),(0,[z852,z1,z2,z4,z5,z6]),(0,[z1,z81,z2,z4,z853,z6]),(0,[z1,z2,z185,z4,z28,z6]),(0,[z27,z1,z2,z4,z5,z224])],[(0,[z742,z2,z4,z28,z5,z6]),(0,[z1,z631,z2,z4,z28,z6])],[(0,[z34,z2,z4,z5,z529,z9])]],
   [[(0,[z1,z2,z854,z5,z6,z9])],[(0,[z1,z2,z855,z5,z6,z9]),(0,[z1,z2,z159,z5,z9,z183]),(0,[z1,z2,z856,z4,z6,z9]),(0,[z1,z2,z857,z4,z6,z9]),(0,[z1,z2,z4,z5,z188,z6])],[(0,[z858,z1,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z6,z859]),(0,[z1,z2,z4,z5,z540,z77])],[(0,[z860,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z71,z4,z6]),(0,[z819,z1,z2,z4,z5,z77])],[(0,[z1,z2,z4,z5,z6,z861]),(0,[z1,z2,z4,z5,z862,z6])],[(0,[z1,z2,z4,z863,z5,z6]),(1,[z2,z4,z727,z6,z9])],[(0,[z53,z2,z371,z5,z6,z9]),(0,[z95,z1,z638,z4,z5,z9]),(0,[z21,z1,z2,z4,z28,z5])],[(0,[z1,z2,z4,z5,z6,z864]),(1,[z1,z4,z5,z865,z9]),(0,[z1,z2,z735,z4,z5,z9]),(0,[z1,z2,z4,z28,z685,z6])]],
   [[(0,[z180,z32,z4,z28,z5,z6]),(0,[z53,z1,z2,z5,z6,z282]),(0,[z1,z2,z110,z4,z28,z6]),(0,[z1,z2,z4,z866,z6,z9])],[(0,[z1,z2,z4,z5,z867,z9]),(0,[z1,z2,z4,z5,z868,z6]),(0,[z1,z2,z869,z5,z6,z9]),(0,[z2,z4,z5,z870,z6,z9]),(0,[z1,z4,z5,z805,z6,z88]),(0,[z0,z1,z2,z871,z5,z6])],[(0,[z1,z2,z872,z4,z5,z9]),(0,[z1,z873,z4,z5,z6,z9]),(1,[z2,z4,z5,z799,z6]),(0,[z90,z1,z4,z84,z47,z6])],[(0,[z1,z2,z116,z721,z6,z9])],[(0,[z1,z2,z4,z5,z874,z9]),(0,[z1,z2,z875,z5,z6,z9]),(0,[z1,z2,z4,z5,z876,z9]),(0,[z877,z2,z4,z5,z6,z9])],[(0,[z198,z1,z2,z5,z6,z9]),(0,[z1,z2,z4,z878,z6,z9]),(0,[z1,z2,z4,z5,z6,z879]),(0,[z42,z2,z428,z43,z6,z9]),(0,[z1,z2,z880,z5,z6,z9]),(0,[z0,z1,z2,z4,z588,z6])],[(0,[z1,z2,z4,z5,z302,z273])],[(0,[z881,z1,z2,z4,z5,z6]),(0,[z1,z2,z882,z5,z6,z9]),(0,[z1,z2,z116,z28,z117,z6]),(0,[z0,z1,z2,z4,z228,z6])]],
   [[(0,[z402,z1,z4,z5,z6,z9]),(0,[z1,z4,z5,z273,z325,z6])],[(0,[z1,z2,z4,z5,z883,z6]),(0,[z33,z0,z1,z2,z31,z4]),(0,[z819,z1,z2,z4,z5,z9])],[(0,[z1,z2,z4,z5,z884,z6]),(0,[z379,z1,z2,z4,z5,z6]),(0,[z15,z819,z1,z2,z4,z5])],[(0,[z885,z1,z2,z4,z5,z9]),(0,[z886,z1,z2,z4,z5,z6]),(0,[z1,z2,z193,z86,z5,z6])],[(0,[z42,z2,z4,z28,z43,z6])],[(0,[z887,z1,z2,z4,z5,z6]),(0,[z888,z1,z2,z4,z5,z6]),(0,[z889,z1,z2,z4,z5,z9]),(0,[z1,z2,z890,z5,z6,z9]),(0,[z1,z2,z4,z28,z564,z6])],[(0,[z1,z2,z5,z319,z6,z103]),(0,[z42,z0,z2,z4,z43,z6]),(0,[z1,z2,z4,z891,z6,z9]),(0,[z1,z2,z254,z721,z6,z9])],[(0,[z1,z2,z4,z5,z892,z6]),(0,[z1,z2,z4,z893,z6,z9]),(0,[z1,z2,z4,z5,z6,z894]),(0,[z94,z2,z4,z7,z6,z403]),(0,[z1,z2,z4,z5,z895,z9])]],
   [[(0,[z180,z0,z32,z4,z5,z6]),(0,[z158,z2,z4,z5,z469,z9]),(0,[z1,z2,z752,z5,z6,z9])],[(0,[z1,z2,z4,z896,z5,z6]),(0,[z1,z2,z355,z28,z5,z6]),(0,[z1,z2,z897,z4,z5,z9]),(0,[z158,z154,z2,z4,z5,z9])],[(0,[z1,z2,z4,z5,z898,z9]),(0,[z42,z402,z1,z4,z6,z9]),(0,[z1,z4,z5,z302,z325,z9]),(0,[z158,z1,z2,z4,z5,z282])],[(0,[z1,z2,z4,z5,z6,z899]),(0,[z90,z1,z4,z47,z6,z9]),(0,[z1,z2,z4,z5,z6,z900]),(0,[z819,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z901,z6]),(0,[z1,z4,z5,z796,z6,z9]),(0,[z1,z2,z902,z4,z5,z6])],[(0,[z180,z32,z4,z5,z6,z109]),(0,[z1,z2,z439,z5,z6,z9]),(0,[z443,z198,z1,z2,z5,z6]),(0,[z1,z903,z4,z5,z6,z9])],[(0,[z1,z2,z4,z904,z6,z9]),(0,[z0,z1,z2,z4,z214,z5]),(0,[z1,z2,z905,z5,z6,z9]),(0,[z906,z1,z2,z5,z6,z9])],[(0,[z2,z4,z5,z727,z6,z9]),(0,[z1,z2,z355,z5,z273,z6]),(0,[z907,z1,z4,z5,z6,z9])]],
   [[(0,[z1,z2,z116,z171,z6,z9]),(0,[z1,z2,z4,z908,z6,z9]),(0,[z0,z1,z2,z44,z254,z6])],[(0,[z1,z2,z4,z5,z909,z9]),(0,[z1,z2,z4,z5,z910,z6]),(0,[z1,z2,z4,z5,z911,z6])],[(0,[z1,z2,z4,z912,z5,z6]),(0,[z1,z2,z4,z913,z6,z9]),(0,[z137,z1,z2,z4,z28,z6])],[(0,[z1,z2,z4,z5,z6,z914]),(0,[z1,z2,z4,z915,z6,z9]),(0,[z99,z1,z2,z771,z5,z6])],[(0,[z916,z1,z2,z4,z5,z9]),(0,[z1,z2,z355,z5,z302,z9]),(0,[z917,z1,z2,z4,z6,z9])],[(0,[z1,z2,z4,z5,z6,z918]),(0,[z55,z1,z2,z4,z5,z9]),(0,[z42,z393,z2,z4,z6,z9]),(0,[z1,z2,z4,z28,z5,z919]),(0,[z0,z906,z1,z2,z5,z6])],[(0,[z1,z2,z4,z920,z6,z9]),(0,[z1,z2,z4,z5,z921,z9]),(0,[z158,z684,z2,z4,z5,z9]),(0,[z922,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z923,z6,z9])],[(0,[z1,z2,z4,z924,z5,z6]),(0,[z0,z1,z2,z4,z5,z302]),(0,[z0,z1,z2,z116,z117,z6]),(0,[z1,z925,z4,z5,z6,z9]),(0,[z0,z23,z1,z2,z24,z5])]],
   [[(0,[z926,z1,z2,z4,z5,z6]),(0,[z1,z2,z40,z71,z4,z9]),(0,[z1,z2,z4,z927,z5,z6])],[(0,[z1,z2,z4,z5,z813,z9]),(0,[z1,z54,z22,z28,z5,z6]),(0,[z1,z2,z4,z928,z6,z9]),(0,[z1,z2,z4,z28,z347,z6]),(0,[z1,z2,z897,z4,z28,z5]),(0,[z1,z2,z4,z250,z5,z25])],[(0,[z929,z1,z2,z4,z5,z9]),(0,[z1,z2,z930,z5,z6,z9]),(0,[z0,z1,z4,z5,z325,z6]),(0,[z1,z2,z931,z5,z6,z9]),(0,[z1,z2,z159,z56,z5,z9]),(0,[z1,z2,z159,z5,z282,z178])],[(0,[z1,z2,z4,z5,z932,z9]),(0,[z1,z4,z5,z865,z6,z9]),(0,[z0,z1,z2,z644,z4,z6]),(0,[z1,z2,z756,z4,z6,z9])],[(0,[z1,z2,z4,z933,z6,z9]),(0,[z1,z2,z934,z5,z6,z9]),(0,[z95,z0,z1,z4,z5,z162]),(0,[z1,z79,z4,z5,z6,z88]),(0,[z1,z2,z4,z935,z5,z9]),(0,[z1,z2,z4,z5,z51,z77])],[(0,[z1,z2,z4,z5,z6,z936]),(0,[z937,z1,z2,z5,z6,z9]),(0,[z1,z2,z4,z938,z5,z6]),(0,[z1,z2,z4,z28,z667,z6])],[(0,[z119,z1,z2,z299,z4,z5]),(0,[z1,z939,z4,z5,z6,z9]),(0,[z1,z428,z5,z325,z6,z9]),(0,[z1,z2,z4,z28,z281,z6]),(0,[z1,z2,z4,z5,z296,z6]),(0,[z1,z2,z4,z796,z6,z9]),(0,[z1,z81,z4,z28,z232,z6]),(0,[z314,z1,z2,z4,z28,z6]),(0,[z1,z2,z940,z28,z5,z6])],[(0,[z1,z81,z502,z4,z6,z9]),(0,[z238,z1,z2,z5,z129,z9]),(0,[z1,z2,z4,z941,z6,z9])]],
   [[(0,[z1,z2,z299,z4,z5,z6]),(0,[z1,z2,z942,z4,z6,z9]),(0,[z1,z2,z4,z943,z6,z9]),(0,[z0,z34,z2,z4,z5,z113]),(0,[z1,z944,z4,z5,z6,z9]),(0,[z945,z2,z4,z28,z5,z6])],[(0,[z1,z2,z946,z5,z6,z9]),(0,[z926,z30,z1,z2,z4,z6]),(0,[z1,z4,z5,z947,z6,z9]),(0,[z1,z2,z4,z28,z507,z6])],[(0,[z198,z1,z2,z40,z5,z9]),(0,[z1,z2,z4,z948,z5,z9]),(0,[z1,z2,z4,z5,z949,z9]),(0,[z53,z2,z214,z181,z5,z9]),(0,[z1,z4,z28,z5,z325,z6]),(0,[z10,z2,z4,z5,z11,z6]),(0,[z1,z2,z4,z5,z950,z9]),(0,[z951,z1,z2,z5,z6,z9]),(0,[z1,z2,z4,z28,z274,z6]),(0,[z1,z2,z735,z4,z63,z9])],[(0,[z180,z90,z1,z4,z28,z6]),(0,[z1,z2,z4,z5,z273,z6]),(0,[z1,z2,z4,z5,z952,z9]),(0,[z1,z2,z4,z5,z853,z6])],[(0,[z90,z1,z4,z549,z6,z9]),(0,[z1,z2,z40,z299,z4,z5]),(0,[z1,z2,z4,z5,z953,z6]),(0,[z1,z2,z4,z5,z6,z954])],[(0,[z55,z1,z2,z4,z28,z5]),(0,[z34,z2,z128,z5,z9,z113])],[(0,[z30,z198,z1,z2,z6,z9]),(0,[z1,z2,z313,z5,z6,z9]),(0,[z1,z2,z4,z5,z955,z6])],[(0,[z1,z2,z4,z5,z6,z956]),(0,[z1,z2,z4,z727,z6,z9]),(0,[z1,z2,z4,z5,z6,z957]),(0,[z1,z2,z128,z28,z5,z6]),(0,[z1,z2,z4,z28,z460,z6])]],
   [[(0,[z1,z2,z4,z5,z6,z958]),(0,[z1,z2,z4,z5,z302,z9]),(0,[z1,z2,z959,z5,z6,z9])],[(0,[z21,z1,z2,z4,z5,z9]),(0,[z1,z2,z4,z5,z960,z6])],[(0,[z1,z2,z470,z4,z28,z6]),(0,[z238,z21,z1,z2,z5,z9]),(0,[z961,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z962,z5,z6]),(0,[z99,z1,z2,z62,z5,z6])],[(0,[z1,z2,z963,z5,z6,z9]),(0,[z0,z55,z1,z2,z4,z5]),(0,[z1,z2,z4,z28,z481,z6]),(0,[z95,z1,z4,z28,z5,z162]),(0,[z0,z1,z2,z4,z603,z6]),(0,[z1,z2,z4,z935,z28,z5])],[(0,[z1,z2,z4,z28,z171,z6]),(0,[z42,z2,z355,z43,z6,z9])],[(0,[z1,z2,z71,z4,z6,z964]),(0,[z443,z1,z2,z71,z4,z6]),(0,[z1,z2,z4,z965,z6,z9])],[(0,[z1,z2,z4,z28,z362,z6]),(0,[z966,z1,z2,z5,z6,z9])]],
   [[(0,[z180,z32,z4,z5,z6,z317]),(0,[z1,z2,z967,z4,z5,z6]),(0,[z1,z2,z4,z968,z6,z9])],[(0,[z1,z2,z4,z5,z969,z9]),(0,[z1,z2,z4,z970,z6,z9])],[(0,[z1,z2,z4,z5,z6,z109]),(0,[z1,z2,z4,z5,z6,z971]),(0,[z1,z2,z439,z40,z5,z9]),(0,[z1,z2,z4,z972,z5,z9]),(0,[z1,z2,z4,z973,z6,z9]),(0,[z1,z2,z4,z974,z5,z6])],[(0,[z1,z2,z4,z5,z975,z9]),(0,[z94,z2,z4,z7,z60,z6]),(0,[z94,z2,z4,z727,z6,z9]),(0,[z1,z2,z4,z5,z6,z976]),(0,[z1,z2,z193,z62,z5,z6]),(0,[z1,z2,z28,z5,z776,z6]),(0,[z484,z1,z2,z14,z5,z6]),(0,[z217,z1,z2,z70,z5,z6])],[(0,[z119,z198,z1,z2,z5,z9]),(0,[z1,z2,z977,z5,z6,z9]),(0,[z978,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z249,z5,z6]),(0,[z398,z1,z2,z4,z108,z63])],[(0,[z1,z2,z4,z5,z6,z964]),(0,[z1,z2,z979,z4,z5,z6]),(0,[z158,z2,z4,z28,z5,z170])],[(0,[z1,z2,z4,z5,z980,z9]),(0,[z53,z2,z181,z28,z5,z6]),(0,[z34,z1,z2,z4,z5,z282]),(0,[z1,z79,z4,z5,z656,z6])],[(0,[z1,z2,z4,z5,z6,z981]),(0,[z1,z2,z4,z5,z982,z6]),(0,[z1,z2,z4,z5,z525,z77])]],
   [[(0,[z983,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z984,z9]),(0,[z1,z2,z4,z5,z441,z77]),(0,[z985,z1,z2,z4,z5,z6]),(0,[z1,z2,z756,z4,z5,z6])],[(0,[z53,z464,z2,z5,z6,z9])],[(0,[z90,z37,z1,z4,z28,z6]),(0,[z1,z2,z794,z5,z6,z9]),(0,[z1,z2,z4,z108,z561,z9]),(0,[z1,z2,z986,z5,z6,z9]),(0,[z987,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z988,z4,z6,z9]),(0,[z989,z1,z2,z5,z6,z9]),(0,[z990,z2,z4,z5,z6,z9]),(0,[z95,z1,z4,z5,z865,z9]),(0,[z687,z1,z2,z4,z28,z6])],[(0,[z991,z1,z2,z4,z5,z6]),(0,[z94,z2,z4,z7,z6,z9]),(0,[z1,z2,z4,z28,z5,z129])],[(0,[z1,z2,z4,z992,z6,z9]),(0,[z2,z4,z5,z170,z740,z9]),(0,[z21,z1,z2,z5,z211,z9])],[(0,[z993,z1,z2,z4,z5,z6]),(0,[z1,z81,z4,z232,z6,z92]),(0,[z1,z2,z771,z5,z6,z9])],[(0,[z1,z994,z4,z5,z6,z9]),(0,[z1,z81,z139,z4,z6,z9])]],
   [[(0,[z1,z2,z65,z4,z28,z6]),(0,[z1,z81,z4,z232,z6,z9]),(0,[z1,z2,z4,z771,z5,z6])],[(0,[z42,z2,z4,z43,z6,z9]),(0,[z1,z2,z4,z5,z6,z995])],[(0,[z0,z1,z2,z313,z5,z6]),(0,[z1,z2,z100,z5,z50,z6])],[(0,[z180,z30,z32,z4,z6,z9]),(0,[z996,z1,z2,z4,z5,z9]),(0,[z1,z2,z997,z5,z6,z9]),(0,[z90,z379,z1,z4,z47,z6]),(0,[z1,z2,z871,z5,z6,z9])],[(0,[z0,z30,z1,z2,z4,z6]),(0,[z1,z2,z4,z998,z6,z9]),(0,[z1,z2,z4,z5,z999,z9]),(0,[z361,z1,z2,z4,z5,z273])],[(0,[z0,z1,z2,z428,z5,z6]),(0,[z1,z2,z4,z5,z1000,z9]),(0,[z1,z79,z4,z5,z805,z6]),(0,[z97,z1,z2,z4,z107,z6]),(0,[z218,z1,z2,z159,z5,z9])],[(0,[z94,z2,z167,z4,z6,z9]),(0,[z2,z4,z5,z1001,z6,z9]),(0,[z1,z2,z4,z5,z6,z1002])],[(0,[z53,z2,z977,z5,z6,z9]),(0,[z1,z2,z28,z5,z211,z6]),(0,[z1,z2,z4,z5,z1003,z6]),(0,[z1,z2,z4,z1004,z5,z6]),(0,[z23,z1,z2,z715,z5,z9])]],
   [[(0,[z1,z4,z5,z1005,z6,z9]),(0,[z1,z66,z4,z28,z5,z57]),(0,[z1006,z1,z4,z5,z6,z9])],[(0,[z1,z2,z1007,z5,z6,z9]),(0,[z0,z119,z1,z2,z4,z5])],[(0,[z1008,z1,z2,z4,z5,z6])],[],[(0,[z30,z1,z2,z4,z6,z9]),(0,[z0,z1,z2,z439,z5,z6]),(0,[z1,z54,z318,z5,z6,z9]),(0,[z1,z2,z428,z5,z6,z9]),(0,[z1,z2,z4,z5,z865,z9])],[(0,[z1,z2,z4,z5,z6,z1009]),(0,[z361,z1,z4,z5,z325,z9]),(0,[z238,z1,z2,z28,z5,z6]),(0,[z1,z2,z136,z4,z28,z6])],[(0,[z1,z4,z5,z325,z6,z9]),(0,[z42,z73,z2,z4,z43,z6]),(0,[z0,z1,z2,z4,z503,z6]),(1,[z1,z2,z721,z6,z9]),(0,[z1,z2,z4,z1010,z6,z9])],[(0,[z30,z1,z2,z299,z4,z6]),(0,[z42,z361,z2,z4,z43,z9]),(0,[z1,z2,z4,z5,z1011,z6]),(0,[z0,z1,z2,z5,z211,z6]),(0,[z1,z2,z4,z5,z1012,z6]),(0,[z0,z1013,z1,z2,z4,z5])]],
   [[(0,[z1,z2,z4,z28,z853,z6])],[(0,[z90,z1,z4,z656,z6,z9]),(0,[z1,z81,z4,z796,z6,z9]),(0,[z0,z725,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z1014])],[],[(0,[z1,z2,z4,z1015,z6,z9])],[(0,[z1,z1016,z2,z4,z5,z6]),(0,[z1,z1017,z2,z4,z5,z6]),(0,[z10,z390,z2,z4,z5,z6]),(0,[z1,z66,z4,z5,z57,z9]),(0,[z0,z1,z2,z4,z237,z6])],[(0,[z1,z2,z4,z5,z6,z317]),(0,[z119,z1,z2,z71,z4,z9]),(0,[z2,z977,z181,z5,z6,z9]),(0,[z1,z2,z1018,z5,z6,z9]),(0,[z1019,z1,z2,z4,z5,z6]),(0,[z33,z1,z2,z31,z4,z146])],[(0,[z0,z361,z1,z2,z4,z5]),(0,[z1,z2,z5,z1020,z6,z9]),(0,[z1021,z1,z2,z4,z5,z6]),(0,[z1,z2,z1022,z4,z5,z6])],[]],
   [[],[(0,[z1023,z2,z4,z5,z6,z9])],[(0,[z1,z2,z4,z5,z1024,z6]),(0,[z94,z2,z4,z28,z7,z6]),(0,[z0,z1,z2,z4,z438,z6]),(0,[z0,z1,z2,z4,z5,z129]),(1,[z1,z724,z5,z6,z9]),(0,[z27,z819,z1,z2,z4,z5])],[(0,[z1,z2,z4,z5,z1025,z9]),(0,[z1,z2,z4,z5,z1026,z9])],[(0,[z64,z2,z4,z5,z11,z6]),(0,[z1,z2,z4,z28,z6,z29])],[(0,[z180,z198,z32,z5,z6,z9]),(0,[z30,z1,z2,z439,z6,z9]),(0,[z1,z2,z1027,z5,z6,z9])],[(0,[z1,z2,z1028,z5,z6,z9]),(0,[z53,z55,z2,z181,z5,z9]),(0,[z0,z53,z2,z181,z5,z6]),(0,[z1,z2,z1029,z5,z6,z9])],[(0,[z753,z32,z4,z5,z6,z9]),(0,[z402,z94,z1,z4,z6,z9]),(0,[z1,z2,z4,z5,z1030,z6]),(0,[z1,z2,z4,z5,z6,z1031])]],
   [[(0,[z1,z2,z40,z4,z5,z9]),(0,[z1,z2,z4,z214,z5,z9]),(1,[z1,z2,z756,z4,z6])],[(0,[z1,z2,z4,z1032,z6,z9]),(0,[z1,z2,z4,z28,z673,z6]),(0,[z1,z2,z4,z5,z6,z1033])],[(0,[z1034,z1,z2,z4,z5,z6]),(0,[z1,z2,z1035,z5,z6,z9]),(0,[z1,z79,z4,z107,z6,z88]),(0,[z1,z164,z2,z4,z28,z6])],[(0,[z30,z37,z1,z4,z6,z9]),(0,[z1,z2,z4,z1036,z5,z6]),(0,[z1,z1037,z2,z4,z5,z6]),(0,[z1,z2,z1038,z5,z6,z9]),(0,[z1,z2,z62,z771,z5,z6])],[(0,[z1,z2,z4,z1039,z5,z6]),(0,[z1,z2,z1040,z4,z6,z9])],[(0,[z1,z2,z1041,z4,z6,z9]),(0,[z1,z2,z4,z5,z6,z1042])],[(0,[z1043,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1044,z9]),(0,[z2,z4,z977,z5,z6,z9]),(0,[z73,z1,z2,z4,z5,z302]),(0,[z1,z2,z1045,z5,z6,z9]),(0,[z33,z1,z2,z4,z639,z9]),(0,[z1,z2,z4,z715,z5,z9]),(0,[z0,z1,z2,z4,z706,z6])],[(0,[z97,z1,z346,z4,z5,z6]),(0,[z0,z1,z2,z4,z262,z6]),(0,[z1046,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1047]),(0,[z1,z2,z4,z5,z51,z25])]],
   [[(0,[z1,z2,z5,z1048,z6,z9]),(0,[z1,z2,z1049,z5,z6,z9]),(0,[z1,z2,z28,z5,z1020,z6]),(0,[z1,z2,z4,z28,z5,z1026])],[(0,[z53,z2,z677,z5,z6,z9]),(0,[z73,z1,z4,z5,z325,z6]),(0,[z16,z2,z4,z5,z799,z6]),(0,[z90,z1,z4,z28,z656,z6])],[(0,[z1,z2,z4,z5,z6,z1050]),(0,[z180,z299,z32,z4,z5,z6]),(0,[z1,z2,z4,z1051,z5,z6]),(0,[z0,z1,z2,z40,z4,z5]),(0,[z1,z2,z4,z5,z1052,z6]),(0,[z1,z2,z756,z4,z28,z6])],[(0,[z180,z32,z4,z5,z6,z9]),(0,[z1,z2,z1053,z4,z6,z9])],[(0,[z198,z1,z2,z71,z6,z9]),(0,[z1,z2,z1054,z4,z6,z9]),(0,[z1,z2,z724,z5,z6,z9]),(0,[z2,z4,z5,z1055,z6,z9])],[(0,[z1056,z1,z2,z4,z5,z9]),(0,[z59,z2,z4,z5,z6,z17]),(0,[z341,z2,z4,z5,z11,z6]),(0,[z1057,z1,z2,z4,z5,z9]),(0,[z0,z1,z2,z4,z28,z6])],[(0,[z180,z439,z32,z5,z6,z9]),(0,[z1,z4,z232,z652,z6,z9]),(0,[z361,z1,z2,z4,z5,z9]),(0,[z34,z2,z313,z5,z9,z113]),(0,[z1,z2,z4,z5,z6,z223])],[(0,[z1058,z1,z2,z4,z5,z6]),(0,[z1059,z1,z2,z4,z5,z9]),(0,[z1,z2,z70,z5,z6,z103])]],
   [[(0,[z1,z2,z40,z4,z28,z5]),(0,[z1,z2,z4,z214,z28,z5]),(0,[z1,z2,z313,z28,z5,z6]),(0,[z2,z4,z5,z1060,z6,z9]),(0,[z15,z1,z2,z321,z4,z5])],[(0,[z1,z2,z1061,z5,z6,z9]),(0,[z1,z4,z5,z865,z57,z9]),(0,[z1062,z1,z2,z5,z6,z9])],[(0,[z1063,z1,z2,z4,z5,z9]),(0,[z0,z1,z2,z355,z5,z6]),(0,[z10,z2,z4,z5,z799,z6]),(0,[z1,z2,z4,z5,z919,z9]),(0,[z0,z1,z2,z159,z5,z178]),(0,[z1,z2,z839,z28,z5,z6])],[(0,[z1,z2,z4,z101,z28,z6]),(0,[z1,z2,z4,z5,z6,z282]),(0,[z1,z2,z4,z5,z1064,z6])],[(0,[z1,z4,z5,z162,z865,z9])],[(0,[z15,z1,z2,z461,z4,z5])],[(0,[z443,z1,z2,z4,z5,z6]),(0,[z34,z2,z4,z371,z5,z9]),(0,[z1013,z1,z2,z4,z5,z9])],[(0,[z158,z2,z4,z5,z740,z9]),(0,[z16,z2,z573,z4,z5,z6]),(0,[z1,z66,z4,z5,z865,z9]),(0,[z1,z2,z756,z4,z6,z29]),(0,[z515,z1,z164,z4,z5,z6]),(0,[z1,z2,z39,z756,z4,z6])]],
   [[(0,[z1,z2,z4,z5,z1065,z9]),(0,[z361,z1,z2,z428,z5,z9]),(1,[z2,z4,z5,z740,z9]),(0,[z0,z1,z54,z22,z5,z6]),(0,[z1,z79,z110,z4,z6,z88])],[(0,[z1,z2,z4,z1066,z5,z6]),(0,[z90,z1,z536,z4,z6,z9]),(0,[z1067,z1,z2,z5,z6,z9])],[(0,[z1,z724,z22,z5,z6,z9]),(0,[z1,z2,z44,z254,z6,z9])],[(0,[z1,z2,z4,z5,z6,z1068]),(0,[z1069,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1070,z6]),(0,[z1,z2,z597,z4,z28,z6]),(0,[z1071,z1,z2,z4,z5,z9])],[(0,[z1,z2,z439,z71,z6,z9]),(0,[z1,z2,z355,z5,z6,z9]),(0,[z1,z2,z4,z5,z1072,z9])],[(0,[z402,z0,z1,z4,z5,z6]),(0,[z1,z2,z4,z5,z1014,z9]),(0,[z1,z2,z100,z5,z6,z103])],[(0,[z1,z2,z4,z1073,z6,z9]),(0,[z361,z1,z2,z4,z28,z5]),(0,[z137,z1,z2,z4,z107,z6]),(0,[z23,z1,z2,z24,z5,z9]),(0,[z1,z2,z255,z5,z6,z103])],[(0,[z443,z30,z1,z2,z4,z6])]],
   [[(0,[z1,z2,z4,z5,z1074,z9]),(0,[z1075,z1,z2,z4,z5,z6]),(0,[z160,z1,z724,z5,z6,z9]),(1,[z1,z2,z771,z5,z6])],[(0,[z2,z4,z727,z43,z6,z9]),(0,[z1,z2,z4,z1076,z6,z9]),(0,[z0,z1,z66,z4,z5,z57]),(0,[z1,z2,z4,z1077,z5,z6]),(0,[z1,z2,z4,z5,z1078,z6])],[(0,[z1,z2,z1079,z5,z6,z9]),(0,[z1,z2,z4,z28,z652,z6]),(0,[z1,z2,z4,z5,z6,z1080]),(1,[z1,z2,z735,z4,z9]),(0,[z33,z1,z2,z31,z4,z223])],[(0,[z2,z4,z5,z740,z6,z9]),(0,[z1081,z1,z2,z5,z6,z9]),(0,[z1,z2,z4,z108,z188,z63])],[(0,[z1069,z30,z1,z2,z4,z6]),(0,[z443,z119,z1,z2,z4,z5]),(0,[z1,z2,z1082,z4,z5,z6]),(0,[z114,z204,z2,z5,z6,z9]),(0,[z1,z2,z4,z5,z1083,z6]),(0,[z10,z2,z4,z5,z11,z129]),(0,[z1,z2,z1084,z4,z5,z6]),(0,[z1,z2,z986,z28,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1085]),(0,[z114,z1,z2,z214,z5,z9]),(0,[z0,z1,z2,z380,z4,z6])],[(0,[z1,z2,z1086,z4,z5,z9]),(0,[z1,z2,z4,z5,z1087,z6]),(0,[z494,z1,z4,z5,z656,z6])],[(0,[z1,z2,z4,z5,z1088,z9]),(0,[z443,z1,z2,z439,z5,z6]),(0,[z1,z2,z4,z5,z6,z1089]),(0,[z1,z2,z4,z5,z60,z6]),(0,[z1,z2,z4,z5,z6,z1090]),(0,[z1,z2,z715,z5,z9,z178])]],
   [[(0,[z1,z66,z235,z4,z5,z9]),(0,[z90,z1,z4,z796,z6,z9])],[(0,[z1,z2,z71,z4,z6,z9]),(0,[z1,z2,z4,z1091,z6,z9]),(0,[z1,z79,z2,z4,z107,z6]),(0,[z1092,z1,z2,z4,z5,z6])],[(0,[z198,z1,z2,z28,z5,z6]),(0,[z73,z1,z2,z4,z5,z6])],[],[(0,[z1,z2,z71,z299,z4,z6]),(0,[z1,z1093,z4,z5,z6,z9]),(0,[z1,z54,z22,z5,z6,z9]),(0,[z1,z2,z4,z5,z84,z6]),(0,[z1,z2,z4,z28,z356,z6]),(0,[z0,z1,z2,z4,z576,z6])],[(0,[z402,z1,z4,z28,z5,z6]),(0,[z1,z2,z1094,z4,z5,z9])],[(0,[z1,z2,z4,z1095,z6,z9]),(0,[z1,z2,z4,z5,z1096,z6]),(0,[z1,z2,z4,z5,z6,z92]),(0,[z1,z2,z4,z5,z6,z1097]),(0,[z23,z1,z2,z24,z28,z5])],[(0,[z1,z2,z1098,z5,z6,z9]),(0,[z1,z2,z4,z1099,z6,z9]),(0,[z10,z21,z2,z4,z5,z11]),(0,[z546,z90,z1,z4,z6,z9]),(0,[z2,z4,z5,z1100,z6,z9]),(0,[z2,z4,z5,z1101,z6,z9]),(0,[z1102,z2,z4,z5,z6,z9]),(0,[z1,z2,z715,z5,z6,z9])]],
   [[(0,[z1,z2,z4,z5,z6,z9]),(0,[z1,z2,z1103,z5,z6,z9])],[(0,[z1,z2,z940,z5,z6,z9])],[(0,[z1,z2,z4,z1104,z5,z6])],[(0,[z1,z2,z4,z5,z1105,z6]),(0,[z402,z1,z4,z5,z273,z6]),(0,[z945,z2,z4,z5,z6,z9]),(0,[z1,z2,z4,z107,z6,z9]),(0,[z206,z1,z2,z116,z117,z6]),(0,[z1,z2,z44,z721,z6,z9]),(0,[z1,z2,z4,z5,z6,z1106])],[(0,[z73,z1,z2,z428,z5,z6]),(0,[z1,z81,z2,z4,z60,z6]),(0,[z0,z1,z2,z276,z4,z6]),(0,[z147,z1,z2,z321,z4,z5])],[(0,[z1,z79,z701,z4,z5,z6]),(0,[z1,z2,z1107,z4,z5,z6])],[(0,[z1,z2,z4,z5,z1108,z9]),(0,[z1,z2,z165,z4,z28,z6]),(0,[z1,z2,z4,z5,z6,z1109]),(0,[z1110,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1111])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 544) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 544).take 541) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1085).take 70) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1155)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [544, 541, 70] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 148).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 148).take 108).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [148, 108] = true :=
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

end PEqualNP.Outside.L_meta_89870

theorem PEqualNP.Outside.L_meta_89870 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3934816384) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3934816384) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_89870.solve
