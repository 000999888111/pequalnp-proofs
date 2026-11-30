import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_89868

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
  Nat.testBit (3941132480 * 2 ^ 32 + 3934816256) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x061d877c0336db40#64 ++ 0x44061d877c0336db#64 ++ 0x3e3f8ffc07ffffdc#64 ++ 0xff3e3f8ffc07ffff#64 : BitVec 256),
   (0x50c2b0adb88b6d20#64 ++ 0x0850c2b0adb88b6d#64 ++ 0xd1c3f0fff88fffef#64 ++ 0xbfd1c3f0fff88fff#64 : BitVec 256),
   (0xa16c5b16df0e3815#64 ++ 0x07a16c5b16df0e38#64 ++ 0xe1fc7f1fff0e3877#64 ++ 0x2fe1fc7f1fff0e38#64 : BitVec 256),
   (0xfa007dc06dd0360c#64 ++ 0x29fa007dc06dd036#64 ++ 0xfe007fe07ff03f79#64 ++ 0xfdfe007fe07ff03f#64 : BitVec 256),
   (0xfdf7000076ed8003#64 ++ 0x12fdf7000076ed80#64 ++ 0xffff80007fffc081#64 ++ 0xceffff80007fffc0#64 : BitVec 256),
   (0xffbbeefb00000000#64 ++ 0xf3ffbbeefb000000#64 ++ 0xffffffff800000fe#64 ++ 0x0bffffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 10]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x061d877c0336db40 0x44061d877c0336db 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z1 : W := mkw 0x50c2b0adb88b6d20 0x0850c2b0adb88b6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z2 : W := mkw 0xa16c5b16df0e3815 0x07a16c5b16df0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z3 : W := mkw 0xfa007dc06dd0360c 0x29fa007dc06dd036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z4 : W := mkw 0xfdf7000076ed8003 0x12fdf7000076ed80 0xffff80007fffc081 0xceffff80007fffc0

def z5 : W := mkw 0xfdff823c76efc943 0x56fdff823c76efc9 0xffff801c7fffc085 0xceffff801c7fffc0

def z6 : W := mkw 0xffbbeefb00000000 0xf3ffbbeefb000000 0xffffffff800000fe 0x0bffffffff800000

def z7 : W := mkw 0xffbbeefb00000000 0xf3ffbbeefb000000 0x3e3f8fe000000098 0x003e3f8fe0000000

def z8 : W := mkw 0x0619877c0132db40 0x440619877c0132db 0x1e038ffc00f1ffdc 0xf11e038ffc00f1ff

def z9 : W := mkw 0x00441104ffefb817 0x0400441104ffefb8 0x000000007ffff801 0xe4000000007ffff8

def z10 : W := mkw 0x05ff823b122d8003 0xd205ff823b122d80 0x01ff801f800fc086 0x0201ff801f800fc0

def z11 : W := mkw 0x00401004980a2800 0x0000401004980a28 0xc1c0701ff80e3867 0x2fc1c0701ff80e38

def z12 : W := mkw 0x061184680030c340 0x40061184680030c3 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z13 : W := mkw 0xfdbbeabb00000000 0xf3fdbbeabb000000 0xc1fff01f800000a6 0x02c1fff01f800000

def z14 : W := mkw 0xf80078806cc0240c 0x29f80078806cc024 0xc000700078000021 0x00c0007000780000

def z15 : W := mkw 0xf9e2000074c90003 0x12f9e2000074c900 0xc1c0000078000001 0x00c1c00000780000

def z16 : W := mkw 0x0455000076ed8003 0x000455000076ed80 0x3e3f80007fffc081 0xce3e3f80007fffc0

def z17 : W := mkw 0xf9a2688300000000 0xb3f9a26883000000 0xc1c0700380000022 0x00c1c07003800000

def z18 : W := mkw 0x0200856c01125b00 0x000200856c01125b 0x3e038ffc07ffffdc 0xff3e038ffc07ffff

def z19 : W := mkw 0x00440004920e0811 0x0400440004920e08 0x00000000000e0000 0x0000000000000e00

def z20 : W := mkw 0xa5ffdb3fdf0e3815 0xd7a5ffdb3fdf0e38 0xe1ffff1fff0e38f7 0x2fe1ffff1fff0e38

def z21 : W := mkw 0x00401004b88b6d20 0x0800401004b88b6d 0x00000000788fff01 0xb400000000788fff

def z22 : W := mkw 0x5082a0a900000000 0x005082a0a9000000 0xd1c3f0ff800000ee 0x0bd1c3f0ff800000

def z23 : W := mkw 0x00441104df0e3815 0x0400441104df0e38 0xc1c0701fff0e3867 0x2fc1c0701fff0e38

def z24 : W := mkw 0x5fbba6fb00000000 0xf25fbba6fb000000 0x1fff80ff8000008e 0x021fff80ff800000

def z25 : W := mkw 0x00085b1689023814 0x0500085b16890238 0x00007f1f80003876 0x2100007f1f800038

def z26 : W := mkw 0x5c93000020e18002 0x105c93000020e180 0x1e03800000f1c080 0xc01e03800000f1c0

def z27 : W := mkw 0x05ff823c122fc943 0x5605ff823c122fc9 0x01ff801c000fc084 0x0201ff801c000fc0

def z28 : W := mkw 0x0208877c01125b40 0x440208877c01125b 0x00000ffc00003f5c 0x3100000ffc00003f

def z29 : W := mkw 0xf800000064c00000 0x00f800000064c000 0xfe0000007ff00001 0xccfe0000007ff000

def z30 : W := mkw 0x041501040336db40 0x04041501040336db 0x3e3f800007ffff80 0xfe3e3f800007ffff

def z31 : W := mkw 0x0200054001101200 0x0002000540011012 0x3e000fe007f03f58 0xfd3e000fe007f03f

def z32 : W := mkw 0x5000308028802400 0x0850003080288024 0xd00070e078803f69 0xbdd00070e078803f

def z33 : W := mkw 0xa000000044000000 0x00a0000000440000 0xe00000007f000001 0x0ce00000007f0000

def z34 : W := mkw 0xfb6c7fd6ffde3e1d 0x2ffb6c7fd6ffde3e 0xfffc7ffffffe3f7f 0xfffffc7ffffffe3f

def z35 : W := mkw 0xa1284a1200000000 0x03a1284a12000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z36 : W := mkw 0x569ba6f900000000 0x40569ba6f9000000 0xffffffff800000fe 0x0bffffffff800000

def z37 : W := mkw 0x56dfb7fdbbbfff60 0x4c56dfb7fdbbbfff 0xffffffffffffffff 0xffffffffffffffff

def z38 : W := mkw 0x000c031403061800 0x04000c0314030618 0x203c0f1c070e3854 0x2f203c0f1c070e38

def z39 : W := mkw 0xa1605802dc082015 0x03a1605802dc0820 0xc1c07003f8000023 0x00c1c07003f80000

def z40 : W := mkw 0xf800000064c00000 0x00f800000064c000 0xc000000078000001 0x00c0000000780000

def z41 : W := mkw 0x50c2a0a930894520 0x0850c2a0a9308945 0xd1c380e0788fc789 0x9ed1c380e0788fc7

def z42 : W := mkw 0x0000802c00024900 0x000000802c000249 0x100380fc008fffcc 0xbf100380fc008fff

def z43 : W := mkw 0x00441104df0e3815 0x0400441104df0e38 0x000000007f0e3801 0x24000000007f0e38

def z44 : W := mkw 0x50c2b0a9b8896520 0x0850c2b0a9b88965 0xd1c3f0e3f881c7ab 0x90d1c3f0e3f881c7

def z45 : W := mkw 0xfc15000066e48000 0x00fc15000066e480 0xfe3f80007fffc081 0xcefe3f80007fffc0

def z46 : W := mkw 0x54d7b0adbaafed20 0x0854d7b0adbaafed 0xfffff0ffffffffef 0xfffffff0ffffffff

def z47 : W := mkw 0xfdb7000046648003 0x12fdb70000466480 0xffff800007700080 0x4affff8000077000

def z48 : W := mkw 0xf9e27883b8892420 0xbbf9e27883b88924 0xc1c07003f8000023 0x00c1c07003f80000

def z49 : W := mkw 0xa36cffffdf0e3815 0xe7a36cffffdf0e38 0xe1fc7fffff0e387f 0x2fe1fc7fffff0e38

def z50 : W := mkw 0xa16c5b16df3efb55 0x07a16c5b16df3efb 0xe1fc7f1fffffff77 0xffe1fc7f1fffffff

def z51 : W := mkw 0xf1eefbbfff8f7d35 0x0ff1eefbbfff8f7d 0xf1ffffffff8fffff 0xbff1ffffffff8fff

def z52 : W := mkw 0xa1685a16980a2800 0x03a1685a16980a28 0xe1fc7f1ff80e3877 0x2fe1fc7f1ff80e38

def z53 : W := mkw 0x50ceb3bdbb8f7d20 0x0c50ceb3bdbb8f7d 0xf1ffffffff8fffff 0xbff1ffffffff8fff

def z54 : W := mkw 0x041d823c0226c940 0x44041d823c0226c9 0x003f801c000fc084 0x02003f801c000fc0

def z55 : W := mkw 0x5e93a4e900000000 0xf05e93a4e9000000 0x1e0380e000000088 0x001e0380e0000000

def z56 : W := mkw 0x5e93a4e920d00608 0xf85e93a4e920d006 0x1e0380e000f00788 0xd01e0380e000f007

def z57 : W := mkw 0xffbbfffb6dd0360c 0xfbffbbfffb6dd036 0xfffffffffff03fff 0xfffffffffffff03f

def z58 : W := mkw 0x05f70000122d8003 0x1205f70000122d80 0x01ff8000000fc080 0x0201ff8000000fc0

def z59 : W := mkw 0xa0445904df0e3815 0x05a0445904df0e38 0xe0007f007f0e3871 0x2de0007f007f0e38

def z60 : W := mkw 0xa120480200000000 0x03a1204802000000 0xc1c0700380000022 0x00c1c07003800000

def z61 : W := mkw 0xfdf3000074c90003 0x12fdf3000074c900 0xffff800078000081 0x0affff8000780000

def z62 : W := mkw 0x0000000000000000 0x0000000000000000 0xc1c0701f80000066 0x0bc1c0701f800000

def z63 : W := mkw 0xae1dcf7c4776db4c 0x65ae1dcf7c4776db 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z64 : W := mkw 0xf1eefbbfdf0e3815 0x07f1eefbbfdf0e38 0xf1ffffffff0e38ff 0x2ff1ffffffff0e38

def z65 : W := mkw 0xfffbfeffb88b6d20 0xfbfffbfeffb88b6d 0xfffffffff88fffff 0xbffffffffff88fff

def z66 : W := mkw 0xffffffffdf0e3815 0xf7ffffffffdf0e38 0xffffffffff0e38ff 0x2fffffffffff0e38

def z67 : W := mkw 0xf9e2688374c90003 0xb3f9e2688374c900 0xc1c07003f8000023 0x00c1c07003f80000

def z68 : W := mkw 0xa77ddf7edf3efb55 0x47a77ddf7edf3efb 0xffffffffffffffff 0xffffffffffffffff

def z69 : W := mkw 0xfdf7b0adfeefed23 0x1afdf7b0adfeefed 0xfffff0ffffffffef 0xfffffff0ffffffff

def z70 : W := mkw 0xffffeefb76ed8003 0xf3ffffeefb76ed80 0xffffffffffffc0ff 0xcfffffffffffffc0

def z71 : W := mkw 0xffbfffff6ff6ff4c 0xffffbfffff6ff6ff 0xffffffffffffffff 0xffffffffffffffff

def z72 : W := mkw 0xfac2fcedb88b6d20 0x29fac2fcedb88b6d 0xffc3fffff88fffff 0xbfffc3fffff88fff

def z73 : W := mkw 0xa1641104df0e3815 0x06a1641104df0e38 0xe1fc00007f0e3801 0x2ee1fc00007f0e38

def z74 : W := mkw 0xa1645802de0c2015 0x03a1645802de0c20 0xe1fc7003ff0e0023 0x0ee1fc7003ff0e00

def z75 : W := mkw 0x0415802c0226c900 0x000415802c0226c9 0x3e3f80fc07ffffcc 0xff3e3f80fc07ffff

def z76 : W := mkw 0x05ff0216922f8813 0x1605ff0216922f88 0x01ff801f800fc086 0x0201ff801f800fc0

def z77 : W := mkw 0x5e9324c020f1860a 0x385e9324c020f186 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z78 : W := mkw 0xffbbeefb0030c340 0xf3ffbbeefb0030c3 0xffffffff80f1c7fe 0xdbffffffff80f1c7

def z79 : W := mkw 0x50c23081b8892420 0x0850c23081b88924 0xd1c070e3f8803f6b 0xbdd1c070e3f8803f

def z80 : W := mkw 0xf96c7b96ffce3c1d 0x2ff96c7b96ffce3c 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z81 : W := mkw 0x00441104ff8f7d35 0x0c00441104ff8f7d 0x000000007f8fff01 0xb4000000007f8fff

def z82 : W := mkw 0x004c5b16df0e3815 0x05004c5b16df0e38 0x00007f1fff0e3877 0x2500007f1fff0e38

def z83 : W := mkw 0xa5750000562c8001 0x02a5750000562c80 0xffff80007fffc081 0xceffff80007fffc0

def z84 : W := mkw 0x52c2b5edb99b7f20 0x0852c2b5edb99b7f 0xffc3ffffffffffff 0xffffc3ffffffffff

def z85 : W := mkw 0xa1685a12dc082015 0x03a1685a12dc0820 0xe1fc7f1ff8000077 0x0be1fc7f1ff80000

def z86 : W := mkw 0x0082802900014120 0x0000828029000141 0x000380000001c080 0x00000380000001c0

def z87 : W := mkw 0xfffbeeff900b4920 0xf3fffbeeff900b49 0xffffffff800fc0fe 0x0bffffffff800fc0

def z88 : W := mkw 0xa12c4b1247041015 0x07a12c4b12470410 0xe1fc7f1f87000076 0x0be1fc7f1f870000

def z89 : W := mkw 0xf964000076cc0001 0x02f964000076cc00 0xfffc00007ffe0001 0xcefffc00007ffe00

def z90 : W := mkw 0xfb286ed200000000 0x23fb286ed2000000 0xfffc7fff8000007e 0x0bfffc7fff800000

def z91 : W := mkw 0x0619867800000000 0x4006198678000000 0x3e3f8ffc000000dc 0x0b3e3f8ffc000000

def z92 : W := mkw 0x061ddf7e8b36fb54 0x45061ddf7e8b36fb 0x3e3fffff87fffffe 0xff3e3fffff87ffff

def z93 : W := mkw 0x016c1316df0e3815 0x06016c1316df0e38 0x01fc001fff0e3807 0x2601fc001fff0e38

def z94 : W := mkw 0xfdb3000064c00000 0x12fdb3000064c000 0xffff80007ff00081 0xceffff80007ff000

def z95 : W := mkw 0xa36cdf7edf1e7b55 0x47a36cdf7edf1e7b 0xe1fc7fffff0e3f7f 0x3fe1fc7fffff0e3f

def z96 : W := mkw 0x016c0216920e0811 0x06016c0216920e08 0x01fc001f800e0006 0x0201fc001f800e00

def z97 : W := mkw 0xfe1d877c67f6db40 0x44fe1d877c67f6db 0xfe3f8ffc7fffffdd 0xfffe3f8ffc7fffff

def z98 : W := mkw 0x0040902c980a6900 0x000040902c980a69 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z99 : W := mkw 0xffbfefff0336db40 0xf7ffbfefff0336db 0xffffffff87fffffe 0xffffffffff87ffff

def z100 : W := mkw 0x5e93a4e920814520 0xf85e93a4e9208145 0x1e0380e00081c788 0x901e0380e00081c7

def z101 : W := mkw 0x0615856c0336db40 0x440615856c0336db 0x1e0380e007ffff88 0xf41e0380e007ffff

def z102 : W := mkw 0x0615054003349200 0x0006150540033492 0x3e3f8fe007ffffd8 0xff3e3f8fe007ffff

def z103 : W := mkw 0xfff77dc07ffdb60f 0x3bfff77dc07ffdb6 0xffffffe07ffffff9 0xffffffffe07fffff

def z104 : W := mkw 0x061d075003349240 0x44061d0750033492 0x2e3c0f0007700010 0x402e3c0f00077000

def z105 : W := mkw 0xa12c4b1247041015 0x07a12c4b12470410 0x203c0f0007000010 0x00203c0f00070000

def z106 : W := mkw 0xfffffefffeefed23 0xfbfffffefffeefed 0xffffffffffffffff 0xffffffffffffffff

def z107 : W := mkw 0xfdff5b16ffefb817 0x17fdff5b16ffefb8 0xffffff1ffffff8f7 0xefffffff1ffffff8

def z108 : W := mkw 0xfdf73081feeda423 0x1afdf73081feeda4 0xfffff003ffffc0a3 0xcefffff003ffffc0

def z109 : W := mkw 0xffffffffdf3efb55 0xf7ffffffffdf3efb 0xffffffffffffffff 0xffffffffffffffff

def z110 : W := mkw 0x0044000076ed8003 0x000044000076ed80 0x000000007fffc001 0xc4000000007fffc0

def z111 : W := mkw 0x0415000002248000 0x0004150000022480 0x3e3f800007ffc080 0xce3e3f800007ffc0

def z112 : W := mkw 0x51eeb2bfba8f6d31 0x0e51eeb2bfba8f6d 0xd1fff0fff88fffef 0xbfd1fff0fff88fff

def z113 : W := mkw 0xffffffffffefb817 0xf7ffffffffffefb8 0xfffffffffffff8ff 0xeffffffffffffff8

def z114 : W := mkw 0x0008823b00000000 0xc00008823b000000 0x0000001f80000006 0x000000001f800000

def z115 : W := mkw 0xa77ddf7edf0e3815 0x47a77ddf7edf0e38 0xffffffffff0e38ff 0x2fffffffffff0e38

def z116 : W := mkw 0xfffbfffffddb7f2c 0xfbfffbfffffddb7f 0xffffffffffffffff 0xffffffffffffffff

def z117 : W := mkw 0x077d877e933edb51 0x46077d877e933edb 0x3fff8fff87ffffde 0xff3fff8fff87ffff

def z118 : W := mkw 0xffbbeefb20e18002 0xf3ffbbeefb20e180 0xffffffff80f1c0fe 0xcbffffffff80f1c0

def z119 : W := mkw 0xa120000000000000 0x02a1200000000000 0xe1fc000000000000 0x0ae1fc0000000000

def z120 : W := mkw 0xf9e6000076ed8003 0x12f9e6000076ed80 0xc1c000007fffc001 0xc4c1c000007fffc0

def z121 : W := mkw 0xfdf7688376ed8003 0xb3fdf7688376ed80 0xfffff003ffffc0a3 0xcefffff003ffffc0

def z122 : W := mkw 0x0040000010080000 0x0000400000100800 0xc1c00000780e0001 0x0ec1c00000780e00

def z123 : W := mkw 0x00084a1200000000 0x0100084a12000000 0x00007f1f80000076 0x0100007f1f800000

def z124 : W := mkw 0xffbbeefb64c00000 0xf3ffbbeefb64c000 0xfffffffffff000ff 0xcffffffffffff000

def z125 : W := mkw 0xa00c5b144f063804 0x05a00c5b144f0638 0xe03c7f1c7f0e3875 0x2fe03c7f1c7f0e38

def z126 : W := mkw 0x50c2000030890000 0x0050c20000308900 0xd1c38000788fc081 0x8ed1c38000788fc0

def z127 : W := mkw 0x0040000074c90003 0x000040000074c900 0x0000000078000001 0x0000000000780000

def z128 : W := mkw 0xa5f70000562d8003 0x12a5f70000562d80 0xe1ff80007f0fc081 0x0ee1ff80007f0fc0

def z129 : W := mkw 0x5a0035c06dd0360c 0x285a0035c06dd036 0x1e0000e07ff03f09 0xf41e0000e07ff03f

def z130 : W := mkw 0xfdff4a1276ed8003 0x13fdff4a1276ed80 0xffffff1fffffc0f7 0xcfffffff1fffffc0

def z131 : W := mkw 0x07bf877f0336db40 0xd607bf877f0336db 0x3fff8fff87ffffde 0xff3fff8fff87ffff

def z132 : W := mkw 0x05bb823b00000000 0xd205bb823b000000 0x01ff801f80000086 0x0201ff801f800000

def z133 : W := mkw 0xa2005d404d103204 0x01a2005d404d1032 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z134 : W := mkw 0xffff877c77ffdb43 0x56ffff877c77ffdb 0xffff8ffc7fffffdd 0xffffff8ffc7fffff

def z135 : W := mkw 0x500031806dd0360c 0x08500031806dd036 0xd00070e07ff03f69 0xfdd00070e07ff03f

def z136 : W := mkw 0x00440000560c0001 0x0000440000560c00 0x000000007f0e0001 0x04000000007f0e00

def z137 : W := mkw 0x0208eefb00000000 0xe10208eefb000000 0x00007fff8000007e 0x0100007fff800000

def z138 : W := mkw 0xffbb6ed300000000 0xf3ffbb6ed3000000 0xeffc7f0380000032 0x00effc7f03800000

def z139 : W := mkw 0xaa004c4000000000 0x21aa004c40000000 0x2e000f0000000010 0x002e000f00000000

def z140 : W := mkw 0xffb36cc000000000 0x33ffb36cc0000000 0xffffffe0000000f8 0x0bffffffe0000000

def z141 : W := mkw 0x0619877c01125b40 0x440619877c01125b 0x3e3f8ffc00003fdc 0x3b3e3f8ffc00003f

def z142 : W := mkw 0xa16cdb3edf0e7915 0x07a16cdb3edf0e79 0xf1ffffffff8fffff 0xbff1ffffffff8fff

def z143 : W := mkw 0xfa006cc020d00608 0x29fa006cc020d006 0xfe007fe000f00778 0xd9fe007fe000f007

def z144 : W := mkw 0x5082a0a920814520 0x085082a0a9208145 0x100380e00081c788 0x90100380e00081c7

def z145 : W := mkw 0xa164000076ed8003 0x02a164000076ed80 0xe1fc00007fffc001 0xcee1fc00007fffc0

def z146 : W := mkw 0x5082b0a928802400 0x085082b0a9288024 0xd1c3f0fff8803fef 0xbfd1c3f0fff8803f

def z147 : W := mkw 0x0040b0adb88b6d20 0x080040b0adb88b6d 0x000070fff88fff6f 0xb5000070fff88fff

def z148 : W := mkw 0x0000b0ad88026d20 0x080000b0ad88026d 0x000070ff80003f6e 0x31000070ff80003f

def z149 : W := mkw 0xa73dcf7e0336db40 0x47a73dcf7e0336db 0xffffffff87fffffe 0xffffffffff87ffff

def z150 : W := mkw 0x061986780030c340 0x40061986780030c3 0x3e3f8ffc00f1c7dc 0xdb3e3f8ffc00f1c7

def z151 : W := mkw 0x0000010001001000 0x0000000100010010 0x20000f0007003850 0x2d20000f00070038

def z152 : W := mkw 0x56dbb6fdb88b6d20 0x4856dbb6fdb88b6d 0xfffffffff88fffff 0xbffffffffff88fff

def z153 : W := mkw 0x5e93a4e90030c340 0xf05e93a4e90030c3 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z154 : W := mkw 0xad7d5b16df6eb817 0x17ad7d5b16df6eb8 0xeffc7f1fff7e3877 0x6feffc7f1fff7e38

def z155 : W := mkw 0xf1eafabfb88b6d20 0x0bf1eafabfb88b6d 0xf1fffffff88fffff 0xbff1fffffff88fff

def z156 : W := mkw 0xa1285b1689023814 0x07a1285b16890238 0xe1fc7f1f80003876 0x2be1fc7f1f800038

def z157 : W := mkw 0xfa00054065d01200 0x00fa00054065d012 0xfe000fe07ff03f59 0xfdfe000fe07ff03f

def z158 : W := mkw 0xffbbfefb28802400 0xfbffbbfefb288024 0xfffffffff8803fff 0xbffffffffff8803f

def z159 : W := mkw 0x061d075003349240 0x44061d0750033492 0x3e3c0fe007f03f58 0xfd3e3c0fe007f03f

def z160 : W := mkw 0xfdf7802df6efc923 0x12fdf7802df6efc9 0xffff801fffffc087 0xceffff801fffffc0

def z161 : W := mkw 0x5000b0ada8826d20 0x085000b0ada8826d 0xd00070fff8803f6f 0xbdd00070fff8803f

def z162 : W := mkw 0x04df823d922fc960 0x4404df823d922fc9 0x01ff801f800fc086 0x0201ff801f800fc0

def z163 : W := mkw 0xfa007cc06cd0260c 0x29fa007cc06cd026 0xde0070e078f00729 0xd0de0070e078f007

def z164 : W := mkw 0xff357dc06ff4b60f 0x3bff357dc06ff4b6 0xfe3c7fe07ff03f79 0xfdfe3c7fe07ff03f

def z165 : W := mkw 0xffbfeefb46648003 0xf3ffbfeefb466480 0xffffffff877000fe 0x4bffffffff877000

def z166 : W := mkw 0x52007dc02990360c 0x2952007dc0299036 0xd0007fe078803f79 0xbdd0007fe078803f

def z167 : W := mkw 0x0619867c00024900 0x400619867c000249 0x3e3f8ffc008fffdc 0xbf3e3f8ffc008fff

def z168 : W := mkw 0x50c23081b8892420 0x0850c23081b88924 0xc1c07003f8000023 0x00c1c07003f80000

def z169 : W := mkw 0xffffffffbbbfff60 0xffffffffffbbbfff 0xffffffffffffffff 0xffffffffffffffff

def z170 : W := mkw 0xff397fd26dd0360c 0xfbff397fd26dd036 0xfe3c7fe07ff03f79 0xfdfe3c7fe07ff03f

def z171 : W := mkw 0xa1685b16dd0a3815 0x07a1685b16dd0a38 0xc1c07f1ff8003877 0x21c1c07f1ff80038

def z172 : W := mkw 0xffbbeffb4550120c 0xf3ffbbeffb455012 0xffffffff877000fe 0x4bffffffff877000

def z173 : W := mkw 0x0008021680020810 0x0400080216800208 0x0000001f80000006 0x000000001f800000

def z174 : W := mkw 0xfa007dc04d003004 0x21fa007dc04d0030 0xfe007fe07f003879 0x2dfe007fe07f0038

def z175 : W := mkw 0xa5bbca3b00000000 0xd3a5bbca3b000000 0xe1ffff1f800000f6 0x0be1ffff1f800000

def z176 : W := mkw 0x0008031401021800 0x0400080314010218 0x00000f1c00003854 0x2100000f1c000038

def z177 : W := mkw 0xa1284a1200000000 0x03a1284a12000000 0x203c0f0000000010 0x00203c0f00000000

def z178 : W := mkw 0x0200a4e900000000 0xe00200a4e9000000 0x000000e000000008 0x00000000e0000000

def z179 : W := mkw 0xa0085b16cd023814 0x05a0085b16cd0238 0xe0007f1fff003877 0x2de0007f1fff0038

def z180 : W := mkw 0xf1aaeabb00000000 0x03f1aaeabb000000 0xf1ffffff800000fe 0x0bf1ffffff800000

def z181 : W := mkw 0xaf3d4f5247041015 0xf7af3d4f52470410 0x2e3c0f0007000010 0x002e3c0f00070000

def z182 : W := mkw 0xfa006cc064c00000 0x21fa006cc064c000 0xfe007fe07ff00079 0xcdfe007fe07ff000

def z183 : W := mkw 0x520035c029903600 0x08520035c0299036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z184 : W := mkw 0x0000010001101200 0x0000000100011012 0x0000000007f03f00 0xf40000000007f03f

def z185 : W := mkw 0x02006cc000000000 0x2102006cc0000000 0x00007fe000000078 0x0100007fe0000000

def z186 : W := mkw 0xfa006cc000000000 0x21fa006cc0000000 0xfe007fe000000078 0x09fe007fe0000000

def z187 : W := mkw 0xa73d4f5247349255 0x47a73d4f52473492 0x2e3c0f0007700010 0x402e3c0f00077000

def z188 : W := mkw 0xad35000046648003 0x12ad350000466480 0x2e3c000007700000 0x402e3c0000077000

def z189 : W := mkw 0xfa82fde96dd0360c 0x29fa82fde96dd036 0xffc3fffffff03fff 0xffffc3fffffff03f

def z190 : W := mkw 0xfac2fdedfddb7f2c 0x29fac2fdedfddb7f 0xffc3ffffffffffff 0xffffc3ffffffffff

def z191 : W := mkw 0xffffdf7efffffb57 0x57ffffdf7efffffb 0xffffffffffffffff 0xffffffffffffffff

def z192 : W := mkw 0xfe1dfffc6ff6ff4c 0x6dfe1dfffc6ff6ff 0xfe3ffffc7ffffffd 0xfffe3ffffc7fffff

def z193 : W := mkw 0x0004010047041015 0x0400040100470410 0x0000000007000000 0x0000000000070000

def z194 : W := mkw 0x00c2802d900b4920 0x0000c2802d900b49 0x01c3801f800fc086 0x0201c3801f800fc0

def z195 : W := mkw 0x5a0024c020d00608 0x285a0024c020d006 0x1e0000e000f00708 0xd01e0000e000f007

def z196 : W := mkw 0x000011006dd0360c 0x08000011006dd036 0x000000007ff03f01 0xf4000000007ff03f

def z197 : W := mkw 0xfb6c7fd6df0e3815 0x27fb6c7fd6df0e38 0xfffc7fffff0e387f 0x2ffffc7fffff0e38

def z198 : W := mkw 0xf1e2f8affc8b6d35 0x0bf1e2f8affc8b6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z199 : W := mkw 0xa16c4b16d70e1815 0x07a16c4b16d70e18 0x21fc0f1f870e0016 0x0221fc0f1f870e00

def z200 : W := mkw 0xa1640000560c0001 0x02a1640000560c00 0xe1fc00007f0e0001 0x0ee1fc00007f0e00

def z201 : W := mkw 0xa328eefb00000000 0xe3a328eefb000000 0xe1fc7fff8000007e 0x0be1fc7fff800000

def z202 : W := mkw 0x50c2802db08b4920 0x0050c2802db08b49 0xd1c3801ff88fc087 0x8ed1c3801ff88fc0

def z203 : W := mkw 0x000401040336db40 0x04000401040336db 0x0000000007ffff00 0xf40000000007ffff

def z204 : W := mkw 0xaa004d404550120c 0x21aa004d40455012 0x2e000f0007700010 0x402e000f00077000

def z205 : W := mkw 0x01a2000300000000 0x9201a20003000000 0x01c0000380000002 0x0001c00003800000

def z206 : W := mkw 0x0082802900000000 0x0000828029000000 0x01c3801f80000086 0x0201c3801f800000

def z207 : W := mkw 0xa16c4b12570c1015 0x07a16c4b12570c10 0xe1fc0f007f0e0011 0x0ee1fc0f007f0e00

def z208 : W := mkw 0x0208fffc09127f4c 0x6d0208fffc09127f 0x00007ffc00003f7c 0x3100007ffc00003f

def z209 : W := mkw 0xaf3d877c4776db43 0x56af3d877c4776db 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z210 : W := mkw 0x5082b0a928816520 0x085082b0a9288165 0xd003f0e07881ffe9 0xbdd003f0e07881ff

def z211 : W := mkw 0xffffb7fdffffff63 0x5effffb7fdffffff 0xffffffffffffffff 0xffffffffffffffff

def z212 : W := mkw 0x061d867c0226c940 0x44061d867c0226c9 0x3e3f8ffc000fc0dc 0x0b3e3f8ffc000fc0

def z213 : W := mkw 0x0040b0ad980a6d20 0x080040b0ad980a6d 0xc1c070fff80e3f6f 0x3fc1c070fff80e3f

def z214 : W := mkw 0x061584680234c340 0x40061584680234c3 0x3e3f80e007ffc788 0xde3e3f80e007ffc7

def z215 : W := mkw 0x020015406dd0360c 0x08020015406dd036 0x3e000fe07ff03f59 0xfd3e000fe07ff03f

def z216 : W := mkw 0x0128021200000000 0x0201280212000000 0x01fc001f80000006 0x0201fc001f800000

def z217 : W := mkw 0x041d833c0336db40 0x44041d833c0336db 0x003f801c07ffff84 0xf6003f801c07ffff

def z218 : W := mkw 0xfdff5b16df0e3815 0x17fdff5b16df0e38 0xffffff1fff0e38f7 0x2fffffff1fff0e38

def z219 : W := mkw 0x0000b0ad88026d20 0x080000b0ad88026d 0x1003f0ff808fffee 0xbf1003f0ff808fff

def z220 : W := mkw 0x0004010003349240 0x0400040100033492 0x0000000007700000 0x4000000000077000

def z221 : W := mkw 0xfdff031477ef9803 0x16fdff031477ef98 0xffff8f1c7ffff8d5 0xefffff8f1c7ffff8

def z222 : W := mkw 0xadf70000566d8003 0x12adf70000566d80 0x2fff8000077fc080 0x422fff8000077fc0

def z223 : W := mkw 0x01640000120c0001 0x0201640000120c00 0x01fc0000000e0000 0x0201fc0000000e00

def z224 : W := mkw 0x5ac2b4edb8db6f28 0x285ac2b4edb8db6f 0xdfc3f0fff8ffffef 0xffdfc3f0fff8ffff

def z225 : W := mkw 0xffbf877c0336db40 0x56ffbf877c0336db 0xffff8ffc07ffffdc 0xffffff8ffc07ffff

def z226 : W := mkw 0x0000802c00024900 0x000000802c000249 0x0003801c000fc084 0x020003801c000fc0

def z227 : W := mkw 0x00441104df3efb55 0x0400441104df3efb 0x000000007fffff01 0xf4000000007fffff

def z228 : W := mkw 0xae1d4f504774924c 0x65ae1d4f50477492 0x2e3c0f0007700010 0x402e3c0f00077000

def z229 : W := mkw 0xfdb7000066e58003 0x12fdb7000066e580 0x3e3f800007f1c080 0xc03e3f800007f1c0

def z230 : W := mkw 0x0000000020d00608 0x080000000020d006 0x0000000000f00700 0xd00000000000f007

def z231 : W := mkw 0xf00079806d803404 0x09f00079806d8034 0xf0007fe07f803f79 0xbdf0007fe07f803f

def z232 : W := mkw 0xf8c2000074c90000 0x00f8c2000074c900 0xffc380007fffc081 0xceffc380007fffc0

def z233 : W := mkw 0x061d867c0236cb40 0x44061d867c0236cb 0x1e3f80fc00ffc78c 0xd21e3f80fc00ffc7

def z234 : W := mkw 0xfdbb4a1200000000 0x13fdbb4a12000000 0xffffff1f800000f6 0x0bffffff1f800000

def z235 : W := mkw 0xa16459005f0c3005 0x03a16459005f0c30 0xe1fc7f007f0e3871 0x2fe1fc7f007f0e38

def z236 : W := mkw 0x004c13149b0e3800 0x04004c13149b0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z237 : W := mkw 0x0004010403061800 0x0400040104030618 0x00000000070e3800 0x2400000000070e38

def z238 : W := mkw 0xa000480000000000 0x01a0004800000000 0xe0007f0000000070 0x09e0007f00000000

def z239 : W := mkw 0xa00059004d003004 0x01a00059004d0030 0xe0007f007f003871 0x2de0007f007f0038

def z240 : W := mkw 0xfdf71104ffefb817 0x16fdf71104ffefb8 0xffff80007ffff881 0xeeffff80007ffff8

def z241 : W := mkw 0xf8c2f8adfccb6d2c 0x29f8c2f8adfccb6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z242 : W := mkw 0xa1eedb3fdf0f7935 0x07a1eedb3fdf0f79 0xe1ffff1fff0ff8f7 0x2fe1ffff1fff0ff8

def z243 : W := mkw 0xfffbeefb74c90003 0xf3fffbeefb74c900 0xfffffffff80000ff 0x0bfffffffff80000

def z244 : W := mkw 0x004c1314df0e3815 0x04004c1314df0e38 0x203c0f1c7f0e3855 0x2f203c0f1c7f0e38

def z245 : W := mkw 0x5000000020800000 0x0050000000208000 0xd000000078800001 0x8cd0000000788000

def z246 : W := mkw 0xfa0024c064d00608 0x28fa0024c064d006 0xfe0000e07ff00709 0xdcfe0000e07ff007

def z247 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z248 : W := mkw 0xfdf3000074e98003 0x12fdf3000074e980 0xdfc3800078f1c081 0xc0dfc3800078f1c0

def z249 : W := mkw 0x0004000002248000 0x0000040000022480 0x0000000007ffc000 0xc40000000007ffc0

def z250 : W := mkw 0x5082a0a900000000 0x005082a0a9000000 0x100380e000000088 0x00100380e0000000

def z251 : W := mkw 0x5e9beefb00000000 0xf15e9beefb000000 0x1e03ffff800000fe 0x011e03ffff800000

def z252 : W := mkw 0xf8c2b0adfccb6d20 0x08f8c2b0adfccb6d 0xffc3f0ffffffffef 0xffffc3f0ffffffff

def z253 : W := mkw 0xf80079806dd0360c 0x29f80079806dd036 0xc00070007ff03f21 0xf4c00070007ff03f

def z254 : W := mkw 0xfba27dc36dd0360c 0xbbfba27dc36dd036 0xffc07fe3fff03f7b 0xfdffc07fe3fff03f

def z255 : W := mkw 0xaf394e5200000000 0xf3af394e52000000 0x2e3c0f0000000010 0x002e3c0f00000000

def z256 : W := mkw 0xffbbeefb20814520 0xfbffbbeefb208145 0xffffffff8081c7fe 0x9bffffffff8081c7

def z257 : W := mkw 0xaf394f524550120c 0xf3af394f52455012 0x2e3c0f0007700010 0x402e3c0f00077000

def z258 : W := mkw 0x50c2a0ad900b4920 0x0050c2a0ad900b49 0xd1c3f0ff800fc0ee 0x0bd1c3f0ff800fc0

def z259 : W := mkw 0xfdf70000122d8003 0x12fdf70000122d80 0xffff8000000fc080 0x0affff8000000fc0

def z260 : W := mkw 0x00401000dc082015 0x0000401000dc0820 0x0000000078000001 0x0000000000780000

def z261 : W := mkw 0xf9e6000076cd0003 0x12f9e6000076cd00 0xe1fc00007f0e0001 0x0ee1fc00007f0e00

def z262 : W := mkw 0xa160000054080001 0x02a1600000540800 0xc1c0000078000001 0x00c1c00000780000

def z263 : W := mkw 0x0000100488022800 0x0000001004880228 0x0000701f80003866 0x210000701f800038

def z264 : W := mkw 0x016c5b169b0e3815 0x07016c5b169b0e38 0x01fc7f1f800e3876 0x2301fc7f1f800e38

def z265 : W := mkw 0x50c6b0adfeefed23 0x0850c6b0adfeefed 0xd1c3f0ffffffffef 0xffd1c3f0ffffffff

def z266 : W := mkw 0x057d823e922ec951 0x46057d823e922ec9 0x01ff801f800fc086 0x0201ff801f800fc0

def z267 : W := mkw 0x0200fded89127f2c 0x290200fded89127f 0x00007fff80003f7e 0x3100007fff80003f

def z268 : W := mkw 0x0040000030890000 0x0000400000308900 0x00000000788fc001 0x8400000000788fc0

def z269 : W := mkw 0xff7dfffefffeff5d 0x6fff7dfffefffeff 0xffffffffffffffff 0xffffffffffffffff

def z270 : W := mkw 0xffff867876ed8003 0x52ffff867876ed80 0xffff8ffc7fffc0dd 0xcfffff8ffc7fffc0

def z271 : W := mkw 0xfdb3a0a900000000 0x12fdb3a0a9000000 0xfffff0ff800000ee 0x0bfffff0ff800000

def z272 : W := mkw 0xa16c4a12560c0001 0x03a16c4a12560c00 0xe1fc7f1fff0e0077 0x0fe1fc7f1fff0e00

def z273 : W := mkw 0x0008021000000000 0x0000080210000000 0x203c0f1c00000054 0x0b203c0f1c000000

def z274 : W := mkw 0xa16cfbbfdf0e7d35 0x0fa16cfbbfdf0e7d 0xe1fc7fffff0e3f7f 0x3fe1fc7fffff0e3f

def z275 : W := mkw 0xa1605902dd083015 0x03a1605902dd0830 0xe1c07f03ff003873 0x2de1c07f03ff0038

def z276 : W := mkw 0xfdb7000002248000 0x12fdb70000022480 0xffff800007ffc080 0xceffff800007ffc0

def z277 : W := mkw 0x5e9f877c23f7db42 0x545e9f877c23f7db 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z278 : W := mkw 0xfff7a4e976ed8003 0xf2fff7a4e976ed80 0xffff80e07fffc089 0xceffff80e07fffc0

def z279 : W := mkw 0xaf394e5200000000 0xf3af394e52000000 0xeffc7f1f80000076 0x0beffc7f1f800000

def z280 : W := mkw 0xff396ed200000000 0xf3ff396ed2000000 0xfe3c7fe000000078 0x09fe3c7fe0000000

def z281 : W := mkw 0xfa407dc4fddb7f2c 0x29fa407dc4fddb7f 0xfe007fe07fffff79 0xfdfe007fe07fffff

def z282 : W := mkw 0xfd35000066e48003 0x12fd35000066e480 0xfe3c00007ff00001 0xccfe3c00007ff000

def z283 : W := mkw 0xa920480200000000 0xb3a9204802000000 0x0000000000000000 0x0000000000000000

def z284 : W := mkw 0x0208075001101240 0x4402080750011012 0x00000f0000000010 0x0000000f00000000

def z285 : W := mkw 0x000010006cc0240c 0x08000010006cc024 0x0000000078000001 0x0000000000780000

def z286 : W := mkw 0xffbbfeff88026d20 0xfbffbbfeff88026d 0xffffffff80003ffe 0x3bffffffff80003f

def z287 : W := mkw 0x07bbeefb00000000 0xf307bbeefb000000 0x01ffffff800000fe 0x0301ffffff800000

def z288 : W := mkw 0x00401104fddb7f2c 0x0800401104fddb7f 0x000000007fffff01 0xf4000000007fffff

def z289 : W := mkw 0x5df7000032ed8003 0x125df7000032ed80 0x1fff800000ffc080 0xc21fff800000ffc0

def z290 : W := mkw 0x50c23081b8892420 0x0850c23081b88924 0xd1c3f003f88fc0a3 0x8ed1c3f003f88fc0

def z291 : W := mkw 0x569fa7fd23b7df60 0x4c569fa7fd23b7df 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z292 : W := mkw 0xffbbffff89023814 0xf7ffbbffff890238 0xffffffff800038fe 0x2bffffffff800038

def z293 : W := mkw 0x5c97000022e58002 0x105c97000022e580 0x3e3f800007ffc080 0xce3e3f800007ffc0

def z294 : W := mkw 0x020024c000100608 0x28020024c0001006 0x000000e000000708 0x10000000e0000007

def z295 : W := mkw 0x5a007dc029d0360c 0x295a007dc029d036 0x1e007fe000f03f78 0xf11e007fe000f03f

def z296 : W := mkw 0xf80059006dc03004 0x01f80059006dc030 0xfe007f007ff03871 0xedfe007f007ff038

def z297 : W := mkw 0xf9e27883dc082015 0xb3f9e27883dc0820 0xc1c07003f8000023 0x00c1c07003f80000

def z298 : W := mkw 0x5082a0a920814520 0x085082a0a9208145 0xd1c3f0ff8081c7ee 0x9bd1c3f0ff8081c7

def z299 : W := mkw 0x52cafeffb88b6d20 0xe952cafeffb88b6d 0xd1c3fffff88fffff 0xbfd1c3fffff88fff

def z300 : W := mkw 0xaa004d404550120c 0x21aa004d40455012 0x3e000fe007f03f58 0xfd3e000fe007f03f

def z301 : W := mkw 0x00401004980a2800 0x0000401004980a28 0x00000000780e3801 0x2400000000780e38

def z302 : W := mkw 0x5000208000000000 0x0050002080000000 0xd00070e000000068 0x09d00070e0000000

def z303 : W := mkw 0xfff724c076fd860b 0x3afff724c076fd86 0xffff80e07fffc789 0xdeffff80e07fffc7

def z304 : W := mkw 0x50c2b1adfddb7f2c 0x0850c2b1adfddb7f 0xd1c3f0ffffffffef 0xffd1c3f0ffffffff

def z305 : W := mkw 0xa739ce7a00000000 0x43a739ce7a000000 0xffffffff800000fe 0x0bffffffff800000

def z306 : W := mkw 0xfdb3000000000000 0x12fdb30000000000 0xffff800000000080 0x0affff8000000000

def z307 : W := mkw 0xffbbfefb6cc0240c 0xfbffbbfefb6cc024 0xfffffffff80000ff 0x0bfffffffff80000

def z308 : W := mkw 0x0004000046648003 0x0000040000466480 0x0000000007700000 0x4000000000077000

def z309 : W := mkw 0xffbbeefb20d00608 0xfbffbbeefb20d006 0xffffffff80f007fe 0xdbffffffff80f007

def z310 : W := mkw 0x02007dc00910360c 0x2902007dc0091036 0x00007fe000003f78 0x3100007fe000003f

def z311 : W := mkw 0xfa08fffb6dd0360c 0xe9fa08fffb6dd036 0xfe007ffffff03f7f 0xfdfe007ffffff03f

def z312 : W := mkw 0x50cafbbfb98b7d34 0x0d50cafbbfb98b7d 0xd1c3fffff88fffff 0xbfd1c3fffff88fff

def z313 : W := mkw 0x061db7fd8b36ff60 0x4c061db7fd8b36ff 0x3e3fffff87fffffe 0xff3e3fffff87ffff

def z314 : W := mkw 0x5cd7000076ed8003 0x105cd7000076ed80 0x1e0380007fffc081 0xc41e0380007fffc0

def z315 : W := mkw 0x00c2000190090020 0x0000c20001900900 0x01c0000380000002 0x0001c00003800000

def z316 : W := mkw 0x5e93a4e900000000 0xf05e93a4e9000000 0xdfc3f0ff800000ee 0x0bdfc3f0ff800000

def z317 : W := mkw 0x5a82a4e920d14728 0x285a82a4e920d147 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z318 : W := mkw 0xfa007cc028802400 0x29fa007cc0288024 0xfe007fe078803f79 0xbdfe007fe078803f

def z319 : W := mkw 0xffbbfffb4d003004 0xf3ffbbfffb4d0030 0xffffffffff0038ff 0x2fffffffffff0038

def z320 : W := mkw 0xad35000046648003 0x12ad350000466480 0x3e3f800007ffc080 0xce3e3f800007ffc0

def z321 : W := mkw 0x0208867800000000 0x4002088678000000 0x00000ffc0000005c 0x0100000ffc000000

def z322 : W := mkw 0xa1285b124d003004 0x03a1285b124d0030 0xe1fc7f1fff003877 0x2fe1fc7f1fff0038

def z323 : W := mkw 0xfdf7000076ed8003 0x12fdf7000076ed80 0xc1ff8000780fc081 0x02c1ff8000780fc0

def z324 : W := mkw 0x0208efff01125b40 0xe50208efff01125b 0x00007fff80003f7e 0x3100007fff80003f

def z325 : W := mkw 0xab2c4f524754121d 0x27ab2c4f52475412 0x2e3c0f0007700010 0x402e3c0f00077000

def z326 : W := mkw 0x02007dc06dd0360c 0x2902007dc06dd036 0x00007fe07ff03f79 0xf500007fe07ff03f

def z327 : W := mkw 0xfdf71004feefed23 0x1afdf71004feefed 0xffff80007fffff81 0xfeffff80007fffff

def z328 : W := mkw 0xffff4e5276ed8003 0xf3ffff4e5276ed80 0xffff8f007fffc091 0xceffff8f007fffc0

def z329 : W := mkw 0x041d021002248040 0x44041d0210022480 0x003c000000000000 0x00003c0000000000

def z330 : W := mkw 0xfa0c7fd46fd63e0c 0x2dfa0c7fd46fd63e 0xfe3c7ffc7ffe3f7d 0xfffe3c7ffc7ffe3f

def z331 : W := mkw 0x5082000000000000 0x0050820000000000 0xd1c3800000000080 0x0ad1c38000000000

def z332 : W := mkw 0x0004000002040000 0x0000040000020400 0x203c0000070e0000 0x0e203c0000070e00

def z333 : W := mkw 0xf1e27883fc892435 0x0bf1e27883fc8924 0xc1c07003f8000023 0x00c1c07003f80000

def z334 : W := mkw 0x5800000020c00000 0x005800000020c000 0x1e00000000f00000 0xc01e00000000f000

def z335 : W := mkw 0xfffbfefbdc082015 0xf3fffbfefbdc0820 0xfffffffff80000ff 0x0bfffffffff80000

def z336 : W := mkw 0xafbbce7b00000000 0xf3afbbce7b000000 0x2fff8f1f80000096 0x022fff8f1f800000

def z337 : W := mkw 0x5cd3b0adb8ebed22 0x185cd3b0adb8ebed 0xdfc3f0fff8ffffef 0xffdfc3f0fff8ffff

def z338 : W := mkw 0xf9a278836cc0240c 0xbbf9a278836cc024 0xc1c07003f8000023 0x00c1c07003f80000

def z339 : W := mkw 0x0000000000000000 0x0000000000000000 0x10038000008fc080 0x8e10038000008fc0

def z340 : W := mkw 0xf9e2000074c90003 0x12f9e2000074c900 0xd1c38000788fc081 0x8ed1c38000788fc0

def z341 : W := mkw 0x0000000000000000 0x0000000000000000 0x3e00000007f00000 0xcc3e00000007f000

def z342 : W := mkw 0x0000a0a900004520 0x080000a0a9000045 0x000000e000000708 0x10000000e0000007

def z343 : W := mkw 0xfe11fde86df0f74c 0x69fe11fde86df0f7 0xfe03ffe07ff1fff9 0xfdfe03ffe07ff1ff

def z344 : W := mkw 0xfff7846876fdc343 0x52fff7846876fdc3 0xffff80e07fffc789 0xdeffff80e07fffc7

def z345 : W := mkw 0x50c2b0ad980a2800 0x0050c2b0ad980a28 0xd1c3f0fff80e38ef 0x2fd1c3f0fff80e38

def z346 : W := mkw 0x5882000020c10002 0x105882000020c100 0x0000000000000000 0x0000000000000000

def z347 : W := mkw 0xa57ddb3edf2ef955 0x47a57ddb3edf2ef9 0xe1ffff1fff0ff8f7 0x2fe1ffff1fff0ff8

def z348 : W := mkw 0xaf3d075047749243 0x56af3d0750477492 0x2e3c0f0007700010 0x402e3c0f00077000

def z349 : W := mkw 0x0000010401125b40 0x040000010401125b 0x0000000000003f00 0x300000000000003f

def z350 : W := mkw 0xfa006dc001101200 0x21fa006dc0011012 0xfe007fe007f03f78 0xfdfe007fe007f03f

def z351 : W := mkw 0xfa447dc4ffde3e1d 0x2dfa447dc4ffde3e 0xfe007fe07ffe3f79 0xfdfe007fe07ffe3f

def z352 : W := mkw 0x00400004900b4920 0x0000400004900b49 0x00000000000fc000 0x0000000000000fc0

def z353 : W := mkw 0xffff7fd6ffffbe1f 0x3fffff7fd6ffffbe 0xffffffffffffffff 0xffffffffffffffff

def z354 : W := mkw 0x0000802800000000 0x0000008028000000 0x100380fc000000cc 0x0b100380fc000000

def z355 : W := mkw 0x06df877d933fdb60 0x4406df877d933fdb 0x3fff8fff87ffffde 0xff3fff8fff87ffff

def z356 : W := mkw 0xfdff0216f6ef8813 0x16fdff0216f6ef88 0xffff801fffffc087 0xceffff801fffffc0

def z357 : W := mkw 0xf9e2b0adfccb6d23 0x1af9e2b0adfccb6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z358 : W := mkw 0x5082a0ad00024900 0x005082a0ad000249 0xd1c3f0ff808fffee 0xbfd1c3f0ff808fff

def z359 : W := mkw 0x5000208020800400 0x0850002080208004 0x100000e000800708 0x90100000e0008007

def z360 : W := mkw 0x55f7000032ad8003 0x1255f7000032ad80 0xd1ff8000788fc081 0x8ed1ff8000788fc0

def z361 : W := mkw 0x5e1da7fc23f6df48 0x6c5e1da7fc23f6df 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z362 : W := mkw 0xffffffffff8f7d35 0xffffffffffff8f7d 0xffffffffff8fffff 0xbfffffffffff8fff

def z363 : W := mkw 0x0000000400024900 0x0000000004000249 0x00000000008fff00 0xb400000000008fff

def z364 : W := mkw 0xa00058004c002004 0x01a00058004c0020 0xc000700078000021 0x00c0007000780000

def z365 : W := mkw 0x0200044000000000 0x0002000440000000 0x3e000fe000000058 0x093e000fe0000000

def z366 : W := mkw 0x50c6b1adbbbfff60 0x0c50c6b1adbbbfff 0xd1c3f0ffffffffef 0xffd1c3f0ffffffff

def z367 : W := mkw 0x00485b16990a3814 0x0500485b16990a38 0xc1c07f1ff80e3877 0x2fc1c07f1ff80e38

def z368 : W := mkw 0x5e93a4e920e18002 0xf05e93a4e920e180 0x1e0380e000f1c088 0xc01e0380e000f1c0

def z369 : W := mkw 0xf80011006dd0360c 0x08f80011006dd036 0xfe0000007ff03f01 0xfcfe0000007ff03f

def z370 : W := mkw 0x0208b7fd89127f60 0x4c0208b7fd89127f 0x00007fff80003f7e 0x3100007fff80003f

def z371 : W := mkw 0xa12c4b1647061815 0x07a12c4b16470618 0x203c0f1c070e3854 0x2f203c0f1c070e38

def z372 : W := mkw 0xfdf70000560c0001 0x12fdf70000560c00 0xffff80007f0e0081 0x0effff80007f0e00

def z373 : W := mkw 0x0000802c00024900 0x000000802c000249 0x000000fc00003f4c 0x31000000fc00003f

def z374 : W := mkw 0x0008fbbf89027d34 0x0d0008fbbf89027d 0x00007fff80003f7e 0x3100007fff80003f

def z375 : W := mkw 0x020c075403161a00 0x04020c075403161a 0x3e3c0ffc07fe3f5c 0xff3e3c0ffc07fe3f

def z376 : W := mkw 0x041d823c0226c940 0x44041d823c0226c9 0x3e3f801c07ffc084 0xce3e3f801c07ffc0

def z377 : W := mkw 0xfe1deffc0336db40 0x65fe1deffc0336db 0xfe3ffffc07fffffc 0xfffe3ffffc07ffff

def z378 : W := mkw 0xfffbfefbb8892420 0xfbfffbfefbb88924 0xfffffffff80000ff 0x0bfffffffff80000

def z379 : W := mkw 0xf8c27881fcc9242c 0x29f8c27881fcc924 0xc1c07003f8000023 0x00c1c07003f80000

def z380 : W := mkw 0x061d075403369a40 0x44061d075403369a 0x2e3c0f1c077e3854 0x6f2e3c0f1c077e38

def z381 : W := mkw 0x02004d400110120c 0x2102004d40011012 0x00000f0000000010 0x0000000f00000000

def z382 : W := mkw 0x50c2802c308b4900 0x0050c2802c308b49 0xd1c380fc788fffcd 0xbfd1c380fc788fff

def z383 : W := mkw 0xfc93000064e18002 0x10fc93000064e180 0xfe0380007ff1c081 0xccfe0380007ff1c0

def z384 : W := mkw 0x0200044000100200 0x0002000440001002 0x1e0000e000f00708 0xd01e0000e000f007

def z385 : W := mkw 0xfdf7010477ffdb43 0x16fdf7010477ffdb 0xffff80007fffff81 0xfeffff80007fffff

def z386 : W := mkw 0x0208feff88026d20 0xe90208feff88026d 0x00007fff80003f7e 0x3100007fff80003f

def z387 : W := mkw 0x00441104bbbfff60 0x0c00441104bbbfff 0x000000007fffff01 0xf4000000007fffff

def z388 : W := mkw 0x0611044000308240 0x4006110440003082 0x0e00000000700000 0x400e000000007000

def z389 : W := mkw 0x5082208100000000 0x0050822081000000 0xc1c0700380000022 0x00c1c07003800000

def z390 : W := mkw 0x0044010477ffdb43 0x040044010477ffdb 0x000000007fffff01 0xf4000000007fffff

def z391 : W := mkw 0xffbfeffb47041015 0xf7ffbfeffb470410 0xffffffff870000fe 0x0bffffffff870000

def z392 : W := mkw 0x5e9ba6f900000000 0xf05e9ba6f9000000 0x3e3f8ffc000000dc 0x0b3e3f8ffc000000

def z393 : W := mkw 0x0208ffff89023814 0xe50208ffff890238 0x00007fff8000387e 0x2100007fff800038

def z394 : W := mkw 0xa12c4b1603061800 0x07a12c4b16030618 0xe1fc7f1f870e3876 0x2fe1fc7f1f870e38

def z395 : W := mkw 0xa2007dc04d10360c 0x29a2007dc04d1036 0xe0007fe07f003f79 0x3de0007fe07f003f

def z396 : W := mkw 0x5c93000000000000 0x105c930000000000 0x1e03800000000080 0x001e038000000000

def z397 : W := mkw 0xffff075077fd9243 0x56ffff075077fd92 0xffff8f007fffc091 0xceffff8f007fffc0

def z398 : W := mkw 0xfac27dc07dd9360c 0x29fac27dc07dd936 0xffc3ffe07ffffff9 0xffffc3ffe07fffff

def z399 : W := mkw 0xa36c5f56df1e3a15 0x07a36c5f56df1e3a 0xfffc7ffffffe3f7f 0xfffffc7ffffffe3f

def z400 : W := mkw 0x0004812c0336db40 0x040004812c0336db 0x100380fc07ffffcc 0xff100380fc07ffff

def z401 : W := mkw 0x5800208020c00408 0x285800208020c004 0x0000000000000000 0x0000000000000000

def z402 : W := mkw 0xfb2c7fd26fd4361d 0x2ffb2c7fd26fd436 0xfe3c7fe07ff03f79 0xfdfe3c7fe07ff03f

def z403 : W := mkw 0x0493000000218002 0x1004930000002180 0x000380000001c080 0x00000380000001c0

def z404 : W := mkw 0x061d87780334d340 0x44061d87780334d3 0x3e3f8fe007f1c798 0xd03e3f8fe007f1c7

def z405 : W := mkw 0xad750000566c8003 0x12ad750000566c80 0xeffc00007f7e0001 0x4eeffc00007f7e00

def z406 : W := mkw 0x5c93a0a920e1c522 0x185c93a0a920e1c5 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z407 : W := mkw 0x0000110489023814 0x0400001104890238 0x0000000000003800 0x2000000000000038

def z408 : W := mkw 0x0040100098082000 0x0000401000980820 0xc1c07003f8000023 0x00c1c07003f80000

def z409 : W := mkw 0xaf39ce7a00000000 0xf3af39ce7a000000 0x3e3f8ffc000000dc 0x0b3e3f8ffc000000

def z410 : W := mkw 0x5082a0ad20834d20 0x085082a0ad20834d 0x100380fc008fffcc 0xbf100380fc008fff

def z411 : W := mkw 0x020405440336db40 0x04020405440336db 0x3e000fe007ffff58 0xfd3e000fe007ffff

def z412 : W := mkw 0x000011004d003004 0x00000011004d0030 0x000000007f003801 0x24000000007f0038

def z413 : W := mkw 0xfa087fd6edd23e1c 0x2dfa087fd6edd23e 0xfe007ffffff03f7f 0xfdfe007ffffff03f

def z414 : W := mkw 0xfdfffbbfffeffd37 0x1ffdfffbbfffeffd 0xffffffffffffffff 0xffffffffffffffff

def z415 : W := mkw 0xfbeeffffffdf7f3d 0x2ffbeeffffffdf7f 0xffffffffffffffff 0xffffffffffffffff

def z416 : W := mkw 0x05ff823f920e0811 0xd605ff823f920e08 0x01ff801f800e0086 0x0201ff801f800e00

def z417 : W := mkw 0x00401004b88b6d20 0x0800401004b88b6d 0xc1c0701ff88fff67 0xbfc1c0701ff88fff

def z418 : W := mkw 0x5082b0ad88026d20 0x085082b0ad88026d 0xd1c3f0ff80003fee 0x3bd1c3f0ff80003f

def z419 : W := mkw 0xf9aa6a9300000000 0xb3f9aa6a93000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z420 : W := mkw 0x00400004900a0800 0x0000400004900a08 0x01c0001f800e0006 0x0201c0001f800e00

def z421 : W := mkw 0x065d877c77ffdb43 0x44065d877c77ffdb 0x3e3f8ffc7fffffdd 0xff3e3f8ffc7fffff

def z422 : W := mkw 0x50403084b88a2c00 0x0850403084b88a2c 0xd1c070fff88e3f6f 0xbfd1c070fff88e3f

def z423 : W := mkw 0xa16c0216d60e0811 0x06a16c0216d60e08 0xe1fc001fff0e0007 0x0ee1fc001fff0e00

def z424 : W := mkw 0xfdf75802feeda017 0x13fdf75802feeda0 0xfffff003ffffc0a3 0xcefffff003ffffc0

def z425 : W := mkw 0x00c2000010090000 0x0000c20000100900 0x01c38000000fc080 0x0201c38000000fc0

def z426 : W := mkw 0x56df877c33bfdb40 0x4456df877c33bfdb 0xffff8ffc7fffffdd 0xffffff8ffc7fffff

def z427 : W := mkw 0xf0c2f9adfd8b7d24 0x09f0c2f9adfd8b7d 0xf1c3ffffff8fffff 0xbff1c3ffffff8fff

def z428 : W := mkw 0xf9e25802fcc92017 0x13f9e25802fcc920 0xc1c07003f8000023 0x00c1c07003f80000

def z429 : W := mkw 0xfe93fde96dd0360c 0xf9fe93fde96dd036 0xfe03ffe07ff03ff9 0xfdfe03ffe07ff03f

def z430 : W := mkw 0x55fbb2bfb88b6d20 0xda55fbb2bfb88b6d 0xd1fff0fff88fffef 0xbfd1fff0fff88fff

def z431 : W := mkw 0x05f70000122d8003 0x1205f70000122d80 0x3fff800007ffc080 0xce3fff800007ffc0

def z432 : W := mkw 0x00441004feefed23 0x0800441004feefed 0x000000007fffff01 0xf4000000007fffff

def z433 : W := mkw 0xa00059006dd0360c 0x09a00059006dd036 0xe0007f007ff03f71 0xfde0007f007ff03f

def z434 : W := mkw 0x065d977c9b3efb40 0x44065d977c9b3efb 0xffffffffffffffff 0xffffffffffffffff

def z435 : W := mkw 0xffffeefb122d8003 0xf3ffffeefb122d80 0xffffffff800fc0fe 0x0bffffffff800fc0

def z436 : W := mkw 0xa0405904dd0a3804 0x01a0405904dd0a38 0xe1c07f1fff0e3877 0x2fe1c07f1fff0e38

def z437 : W := mkw 0xad3d4b1247649017 0x17ad3d4b12476490 0x2e3c0f0007700010 0x402e3c0f00077000

def z438 : W := mkw 0xfff76cc076ed8003 0x33fff76cc076ed80 0xffffffe07fffc0f9 0xcfffffffe07fffc0

def z439 : W := mkw 0x54d7000032ad8000 0x0054d7000032ad80 0xffff80007fffc081 0xceffff80007fffc0

def z440 : W := mkw 0x5082208120810420 0x0850822081208104 0x0000000000000000 0x0000000000000000

def z441 : W := mkw 0x0c11000000608002 0x100c110000006080 0x0e00000000700000 0x400e000000007000

def z442 : W := mkw 0xfe19fff86dd0360c 0x69fe19fff86dd036 0xfe3ffffc7ff03ffd 0xfffe3ffffc7ff03f

def z443 : W := mkw 0xaa005d404d50320c 0x21aa005d404d5032 0xee007f007f703871 0x6dee007f007f7038

def z444 : W := mkw 0xf1ee5b16ff8f3815 0x07f1ee5b16ff8f38 0xf1ffff1fff8ff8f7 0xaff1ffff1fff8ff8

def z445 : W := mkw 0xa1641004de0e2801 0x02a1641004de0e28 0xe1fc701fff0e3867 0x2fe1fc701fff0e38

def z446 : W := mkw 0xfdf3b0adb88b6d20 0x1afdf3b0adb88b6d 0xfffff0fff88fffef 0xbffffff0fff88fff

def z447 : W := mkw 0xfa007cc06cc0240c 0x29fa007cc06cc024 0xfe007fe078000079 0x09fe007fe0780000

def z448 : W := mkw 0xa12c5b16cf063815 0x07a12c5b16cf0638 0x203c7f1f87003876 0x21203c7f1f870038

def z449 : W := mkw 0x0208877c01125b40 0x440208877c01125b 0x10038ffc008fffdc 0xbf10038ffc008fff

def z450 : W := mkw 0x0000000000000000 0x0000000000000000 0x100000e000803f48 0xbd100000e000803f

def z451 : W := mkw 0xfdf3000030890000 0x12fdf30000308900 0xffff8000788fc081 0x8effff8000788fc0

def z452 : W := mkw 0xfffffffb7ffdb60f 0xfbfffffffb7ffdb6 0xffffffffffffffff 0xffffffffffffffff

def z453 : W := mkw 0x0208fffb0910360c 0xe90208fffb091036 0x00007fff80003f7e 0x3100007fff80003f

def z454 : W := mkw 0x00084b1201001014 0x0500084b12010010 0x00000f0000000010 0x0000000f00000000

def z455 : W := mkw 0xf9e23081fcc92423 0x1af9e23081fcc924 0xc1c07003f8000023 0x00c1c07003f80000

def z456 : W := mkw 0x50c2308038892400 0x0850c23080388924 0xd1c3f0e0788fffe9 0xbfd1c3f0e0788fff

def z457 : W := mkw 0xfe1d7fd06ff4b64c 0x6dfe1d7fd06ff4b6 0xfe3c7fe07ff03f79 0xfdfe3c7fe07ff03f

def z458 : W := mkw 0x50c2a0adb08b4d20 0x0850c2a0adb08b4d 0x11c380ff808fc78e 0x9211c380ff808fc7

def z459 : W := mkw 0x061dfffc0b36ff4c 0x6d061dfffc0b36ff 0x3e3ffffc07fffffc 0xff3e3ffffc07ffff

def z460 : W := mkw 0xfac27dc1fdd9362c 0x29fac27dc1fdd936 0xffc07fe3fff03f7b 0xfdffc07fe3fff03f

def z461 : W := mkw 0xaa007dc04d50360c 0x29aa007dc04d5036 0x2e007fe007703f78 0x712e007fe007703f

def z462 : W := mkw 0x50403084b88b6d20 0x0850403084b88b6d 0xd00070e0788fff69 0xbdd00070e0788fff

def z463 : W := mkw 0xa16c5b12df0c3015 0x07a16c5b12df0c30 0xe1fc7f03ff000033 0x00e1fc7f03ff0000

def z464 : W := mkw 0x0000308008002400 0x0800003080080024 0x000070e000003f68 0x31000070e000003f

def z465 : W := mkw 0x00401000b8892420 0x0800401000b88924 0x0000000078000001 0x0000000000780000

def z466 : W := mkw 0x02084e5200000000 0xe102084e52000000 0x00000f0000000010 0x0000000f00000000

def z467 : W := mkw 0xfa006dc04550120c 0x21fa006dc0455012 0xfe007fe007700078 0x49fe007fe0077000

def z468 : W := mkw 0xfb647dc07fdc360d 0x2bfb647dc07fdc36 0xfffc7fe07ffe3f79 0xfffffc7fe07ffe3f

def z469 : W := mkw 0xaf354d404774920f 0x33af354d40477492 0x2e3c0f0007700010 0x402e3c0f00077000

def z470 : W := mkw 0xa1605806dc0a2815 0x03a1605806dc0a28 0xc1c0701ff80e3867 0x2fc1c0701ff80e38

def z471 : W := mkw 0x00c2802d900b4920 0x0000c2802d900b49 0x11c380ff808fffce 0xbf11c380ff808fff

def z472 : W := mkw 0xf16c7b96ff8e3c15 0x0ff16c7b96ff8e3c 0xf1fc7fffff8e3f7f 0xbff1fc7fffff8e3f

def z473 : W := mkw 0xfdf730807eeda403 0x1afdf730807eeda4 0xfffff0e07fffffe9 0xfffffff0e07fffff

def z474 : W := mkw 0xaa005d406dd0360c 0x29aa005d406dd036 0x2e000f007ff03f11 0xf42e000f007ff03f

def z475 : W := mkw 0x0000000020e18002 0x000000000020e180 0x0000000000f1c000 0xc00000000000f1c0

def z476 : W := mkw 0x000011000910360c 0x0800001100091036 0x0000000000003f00 0x300000000000003f

def z477 : W := mkw 0x50c6b1adff8f7d35 0x0c50c6b1adff8f7d 0xd1c3f0ffff8fffef 0xbfd1c3f0ffff8fff

def z478 : W := mkw 0xfa004d4065d0120c 0x21fa004d4065d012 0xfe000f007ff00011 0xccfe000f007ff000

def z479 : W := mkw 0x5082000020810000 0x0050820000208100 0x100380000081c080 0x80100380000081c0

def z480 : W := mkw 0x041d823c0226c940 0x44041d823c0226c9 0x103f80fc008fffcc 0xbf103f80fc008fff

def z481 : W := mkw 0x569fa7fd0336db40 0x44569fa7fd0336db 0xffffffff87fffffe 0xffffffffff87ffff

def z482 : W := mkw 0xfdf759007fedb007 0x13fdf759007fedb0 0xffffff007ffff8f1 0xefffffff007ffff8

def z483 : W := mkw 0x0000100028802400 0x0800001000288024 0x0000000078803f01 0xb40000000078803f

def z484 : W := mkw 0x01ee823f920f4931 0x0601ee823f920f49 0x01ff801f800fc086 0x0201ff801f800fc0

def z485 : W := mkw 0x00c2902d980b6920 0x0000c2902d980b69 0xc1c3f01ff80ff8e7 0x2fc1c3f01ff80ff8

def z486 : W := mkw 0x0619eefb00000000 0xe10619eefb000000 0x3e3fffff800000fe 0x0b3e3fffff800000

def z487 : W := mkw 0x00c2b0ad980b6d20 0x0800c2b0ad980b6d 0x01c3f0ff800fffee 0x3301c3f0ff800fff

def z488 : W := mkw 0x02087fd689123e1c 0x2d02087fd689123e 0x00007fff80003f7e 0x3100007fff80003f

def z489 : W := mkw 0x000c03140336db40 0x04000c03140336db 0x203c0f1c07ffff54 0xff203c0f1c07ffff

def z490 : W := mkw 0xfdf7a0a976ed8003 0x12fdf7a0a976ed80 0xfffff0ffffffc0ef 0xcffffff0ffffffc0

def z491 : W := mkw 0xaf3dcf7e0336db40 0xf7af3dcf7e0336db 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z492 : W := mkw 0xffbfefff03061800 0xf7ffbfefff030618 0xffffffff870e38fe 0x2fffffffff870e38

def z493 : W := mkw 0xfa006dc065d0160c 0x29fa006dc065d016 0x3e000fe007f00718 0xd03e000fe007f007

def z494 : W := mkw 0x50c2b0adb88b6d20 0x0850c2b0adb88b6d 0xc1c070fff8003f6f 0x31c1c070fff8003f

def z495 : W := mkw 0x000c031003041000 0x04000c0310030410 0x203c0f0007000010 0x00203c0f00070000

def z496 : W := mkw 0x065d977cbbbfff60 0x4c065d977cbbbfff 0x3e3f8ffc7fffffdd 0xff3e3f8ffc7fffff

def z497 : W := mkw 0x000c021402060800 0x04000c0214020608 0x003c001c000e0004 0x02003c001c000e00

def z498 : W := mkw 0x000000000030c340 0x00000000000030c3 0x0000000000f1c700 0xd00000000000f1c7

def z499 : W := mkw 0x5000b0ac28826d00 0x085000b0ac28826d 0xd003f0fc788fffed 0xbfd003f0fc788fff

def z500 : W := mkw 0x000411046ff6ff4c 0x0c000411046ff6ff 0x000000007fffff01 0xf4000000007fffff

def z501 : W := mkw 0x00c2902db88b6d20 0x0800c2902db88b6d 0x01c3801ff88fff87 0xb601c3801ff88fff

def z502 : W := mkw 0x5a0034c028d02608 0x285a0034c028d026 0xde0070e078f03f69 0xfdde0070e078f03f

def z503 : W := mkw 0xad31000000000000 0x12ad310000000000 0x2e3c000000000000 0x002e3c0000000000

def z504 : W := mkw 0x00441104ffde3e1d 0x0c00441104ffde3e 0x000000007ffe3f01 0xf4000000007ffe3f

def z505 : W := mkw 0x55bba2bb00000000 0xd255bba2bb000000 0xd1fff0ff800000ee 0x0bd1fff0ff800000

def z506 : W := mkw 0x0208df7e89127b54 0x450208df7e89127b 0x00007fff80003f7e 0x3100007fff80003f

def z507 : W := mkw 0xa000490045001004 0x01a0004900450010 0x20000f0007000010 0x0020000f00070000

def z508 : W := mkw 0xffbb4e5200000000 0xf3ffbb4e52000000 0xffff8f0000000090 0x0affff8f00000000

def z509 : W := mkw 0x004411007ffdb60f 0x08004411007ffdb6 0x000000007fffff01 0xf4000000007fffff

def z510 : W := mkw 0x000c5b168b063814 0x05000c5b168b0638 0x203c7f1f870e3876 0x2f203c7f1f870e38

def z511 : W := mkw 0x50c23085b88b2c20 0x0850c23085b88b2c 0xc1c0701ff80e3867 0x2fc1c0701ff80e38

def z512 : W := mkw 0x0000000020814520 0x0800000000208145 0x000000000081c700 0x90000000000081c7

def z513 : W := mkw 0x016c12169a0e2811 0x06016c12169a0e28 0xc1fc701ff80e3867 0x2fc1fc701ff80e38

def z514 : W := mkw 0x0493802900000000 0xd004938029000000 0x0003800000000080 0x0000038000000000

def z515 : W := mkw 0xf80079806dc0340c 0x29f80079806dc034 0xe0007f007f003871 0x2de0007f007f0038

def z516 : W := mkw 0xf9ee7b97df0e3815 0xb7f9ee7b97df0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z517 : W := mkw 0xa124000046040001 0x02a1240000460400 0x203c000007000000 0x00203c0000070000

def z518 : W := mkw 0xf1e6b0adfe8f6d21 0x0af1e6b0adfe8f6d 0xf1fff0ffff8fffef 0xbff1fff0ffff8fff

def z519 : W := mkw 0x061d977c6ff6ff4c 0x4c061d977c6ff6ff 0x3e3f8ffc7fffffdd 0xff3e3f8ffc7fffff

def z520 : W := mkw 0xf9e2000074c90003 0x12f9e2000074c900 0xffc000007ff00001 0xccffc000007ff000

def z521 : W := mkw 0xfe93ece900000000 0xf1fe93ece9000000 0xfe03ffe0000000f8 0x09fe03ffe0000000

def z522 : W := mkw 0x5693a4e920b1c760 0x485693a4e920b1c7 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z523 : W := mkw 0x016c0316930e1811 0x06016c0316930e18 0x21fc0f1f870e3856 0x2f21fc0f1f870e38

def z524 : W := mkw 0xf9607882fcc8241d 0x2bf9607882fcc824 0xc1c07003f8000023 0x00c1c07003f80000

def z525 : W := mkw 0xffffeefb560c0001 0xf3ffffeefb560c00 0xffffffffff0e00ff 0x0fffffffffff0e00

def z526 : W := mkw 0xf96c5b16ffce3815 0x07f96c5b16ffce38 0xfffc7f1ffffe3877 0xeffffc7f1ffffe38

def z527 : W := mkw 0xf7ffffffffbfff75 0x4ff7ffffffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z528 : W := mkw 0x0000580288002014 0x0100005802880020 0x0000700380000022 0x0000007003800000

def z529 : W := mkw 0xa16c0314570e1801 0x06a16c0314570e18 0xe1fc0f1c7f0e3855 0x2fe1fc0f1c7f0e38

def z530 : W := mkw 0xffffefff77ffdb43 0xf7ffffefff77ffdb 0xffffffffffffffff 0xffffffffffffffff

def z531 : W := mkw 0x07ff877c133fdb43 0x5607ff877c133fdb 0x3fff8ffc07ffffdc 0xff3fff8ffc07ffff

def z532 : W := mkw 0x020c877c0336db40 0x44020c877c0336db 0x00000ffc07ffff5c 0xf500000ffc07ffff

def z533 : W := mkw 0x5e11a4e820f0c748 0x685e11a4e820f0c7 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z534 : W := mkw 0x0000590009003004 0x0100005900090030 0x00007f0000003870 0x2100007f00000038

def z535 : W := mkw 0xa80048004440000c 0x21a8004800444000 0x0000000000000000 0x0000000000000000

def z536 : W := mkw 0x0611846c0032cb40 0x400611846c0032cb 0x1e0380fc00ffffcc 0xff1e0380fc00ffff

def z537 : W := mkw 0x561db7fc2bb6ff40 0x4c561db7fc2bb6ff 0xfe3ffffc7ffffffd 0xfffe3ffffc7fffff

def z538 : W := mkw 0xfff7fdedffffff2f 0x3bfff7fdedffffff 0xffffffffffffffff 0xffffffffffffffff

def z539 : W := mkw 0xfa447dc07ffdb60f 0x29fa447dc07ffdb6 0xfe007fe07fffff79 0xfdfe007fe07fffff

def z540 : W := mkw 0x0160000290080011 0x0201600002900800 0x01c0000380000002 0x0001c00003800000

def z541 : W := mkw 0xfe19eef800000000 0x61fe19eef8000000 0xfe3ffffc000000fc 0x0bfe3ffffc000000

def z542 : W := mkw 0x528aeefb00000000 0xe1528aeefb000000 0xd1c3ffff800000fe 0x0bd1c3ffff800000

def z543 : W := mkw 0xfff7054077fd9203 0x12fff7054077fd92 0xffff8fe07fffffd9 0xffffff8fe07fffff

def z544 : W := mkw 0xa800000044400000 0x00a8000000444000 0x2e00000007700000 0x402e000000077000

def z545 : W := mkw 0xfb287fd26dd0360c 0x2bfb287fd26dd036 0xfffc7ffffff03f7f 0xfffffc7ffffff03f

def z546 : W := mkw 0x065d977cdf3efb55 0x44065d977cdf3efb 0x3e3f8ffc7fffffdd 0xff3e3f8ffc7fffff

def z547 : W := mkw 0xa120480244000015 0x03a1204802440000 0x0000000000000000 0x0000000000000000

def z548 : W := mkw 0xf1ee7b97ff8f3c35 0x0ff1ee7b97ff8f3c 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z549 : W := mkw 0x000400040226c940 0x04000400040226c9 0x00000000000fc000 0x0000000000000fc0

def z550 : W := mkw 0x0000100488026d20 0x080000100488026d 0x0000000000003f00 0x300000000000003f

def z551 : W := mkw 0xa5ff5b16df2fb817 0x17a5ff5b16df2fb8 0xe1ffff1fff0ff8f7 0x2fe1ffff1fff0ff8

def z552 : W := mkw 0xfdf7000076ed8003 0x12fdf7000076ed80 0xeffc00007f700001 0x40effc00007f7000

def z553 : W := mkw 0x54dfb2bdbaafed60 0x4c54dfb2bdbaafed 0xd1fff0fff88fffef 0xbfd1fff0fff88fff

def z554 : W := mkw 0xaf7d5f56df0e3815 0xf7af7d5f56df0e38 0xeffc7f1fff0e3877 0x2feffc7f1fff0e38

def z555 : W := mkw 0xa77d877c573edb41 0x46a77d877c573edb 0xffff8ffc7fffffdd 0xffffff8ffc7fffff

def z556 : W := mkw 0x0200054001101200 0x0002000540011012 0x2e000f0007700010 0x402e000f00077000

def z557 : W := mkw 0xfb607dc2fdd8361d 0x2bfb607dc2fdd836 0xffc07fe3fff03f7b 0xfdffc07fe3fff03f

def z558 : W := mkw 0x50c21004b88b2800 0x0050c21004b88b28 0xd1c3f01ff88ff8e7 0xafd1c3f01ff88ff8

def z559 : W := mkw 0xa16c4a16920e0811 0x07a16c4a16920e08 0xe1fc7f1f800e0076 0x0be1fc7f1f800e00

def z560 : W := mkw 0xa77d5f56df3eba55 0x47a77d5f56df3eba 0xeffc7f1fff7e3877 0x6feffc7f1fff7e38

def z561 : W := mkw 0x00440000122d8003 0x0000440000122d80 0x00000000000fc000 0x0000000000000fc0

def z562 : W := mkw 0xffbfeeff0226c940 0xf7ffbfeeff0226c9 0xffffffff800fc0fe 0x0bffffffff800fc0

def z563 : W := mkw 0xfbe27dc07dd9360f 0x3bfbe27dc07dd936 0xffc07fe07ff03f79 0xfdffc07fe07ff03f

def z564 : W := mkw 0xa16c5b16ffde3e1d 0x0fa16c5b16ffde3e 0xe1fc7f1ffffe3f77 0xffe1fc7f1ffffe3f

def z565 : W := mkw 0x50c2000030890000 0x0050c20000308900 0xc1c0000078000001 0x00c1c00000780000

def z566 : W := mkw 0xffbbeeff00024900 0xf3ffbbeeff000249 0xffffffff808ffffe 0xbfffffffff808fff

def z567 : W := mkw 0x56d3b4edb8bbef60 0x4856d3b4edb8bbef 0xdfc3f0fff8ffffef 0xffdfc3f0fff8ffff

def z568 : W := mkw 0xf800688000000000 0x21f8006880000000 0xc000700000000020 0x00c0007000000000

def z569 : W := mkw 0x5082b0ada8836d20 0x085082b0ada8836d 0x1003f0ff8081ffee 0xb11003f0ff8081ff

def z570 : W := mkw 0xfa82ece900000000 0x21fa82ece9000000 0xffc3ffff800000fe 0x0bffc3ffff800000

def z571 : W := mkw 0xffbfeefb02248000 0xf3ffbfeefb022480 0xffffffff87ffc0fe 0xcfffffffff87ffc0

def z572 : W := mkw 0xfbaaeefb00000000 0xf3fbaaeefb000000 0xc1c07fff8000007e 0x01c1c07fff800000

def z573 : W := mkw 0x05f7000076ed8003 0x1205f7000076ed80 0x01ff80007fffc081 0xc601ff80007fffc0

def z574 : W := mkw 0xffbb867800000000 0x52ffbb8678000000 0xffff8ffc000000dc 0x0bffff8ffc000000

def z575 : W := mkw 0x52cab7fdb99b7f60 0x4c52cab7fdb99b7f 0xd1c3fffff88fffff 0xbfd1c3fffff88fff

def z576 : W := mkw 0x50c2b0adb88b6d20 0x0850c2b0adb88b6d 0x100380e0788fff89 0xb4100380e0788fff

def z577 : W := mkw 0x041d031403269800 0x04041d0314032698 0x3e3f8f1c07fff8d4 0xef3e3f8f1c07fff8

def z578 : W := mkw 0xa57d5b16df2eb815 0x07a57d5b16df2eb8 0xffffff1ffffff8f7 0xefffffff1ffffff8

def z579 : W := mkw 0x0000802d80024920 0x000000802d800249 0x0000001f80000006 0x000000001f800000

def z580 : W := mkw 0xaf39eefb00000000 0xf3af39eefb000000 0x2e3c7fff8000007e 0x012e3c7fff800000

def z581 : W := mkw 0xfa007dc00910360c 0x29fa007dc0091036 0xfe007fe000003f78 0x39fe007fe000003f

def z582 : W := mkw 0xfdf778807eeda40f 0x3bfdf778807eeda4 0xfffff0007fffc0a1 0xcefffff0007fffc0

def z583 : W := mkw 0x07bb867b00000000 0xd207bb867b000000 0x3fff8fff800000de 0x0b3fff8fff800000

def z584 : W := mkw 0x061d877c0336db40 0x44061d877c0336db 0x2e3f8f1c077fc094 0x422e3f8f1c077fc0

def z585 : W := mkw 0x0415000002248000 0x0004150000022480 0x2e3c000007700000 0x402e3c0000077000

def z586 : W := mkw 0x0415000002248000 0x0004150000022480 0x003f8000000fc080 0x02003f8000000fc0

def z587 : W := mkw 0x0008823c00024940 0x440008823c000249 0x0000001c00000004 0x000000001c000000

def z588 : W := mkw 0x5a0024c000000000 0x205a0024c0000000 0x1e0000e000000008 0x001e0000e0000000

def z589 : W := mkw 0xaf3d4e5246648003 0xf3af3d4e52466480 0x2e3c0f0007700010 0x402e3c0f00077000

def z590 : W := mkw 0x0411000000208000 0x0004110000002080 0x1e03800000f1c080 0xc01e03800000f1c0

def z591 : W := mkw 0xa16c5b16ff8f7d35 0x0fa16c5b16ff8f7d 0xe1fc7f1fff8fff77 0xbfe1fc7f1fff8fff

def z592 : W := mkw 0x50c6000076ed8003 0x0050c6000076ed80 0xd1c380007fffc081 0xced1c380007fffc0

def z593 : W := mkw 0xffbbfffb0910360c 0xfbffbbfffb091036 0xffffffff80003ffe 0x3bffffffff80003f

def z594 : W := mkw 0xfa047dc46ff6ff4c 0x2dfa047dc46ff6ff 0xfe007fe07fffff79 0xfdfe007fe07fffff

def z595 : W := mkw 0xfe937dc06df1b60e 0x39fe937dc06df1b6 0xfe03ffe07ff1fff9 0xfdfe03ffe07ff1ff

def z596 : W := mkw 0xfffbfeff980a2800 0xf3fffbfeff980a28 0xfffffffff80e38ff 0x2ffffffffff80e38

def z597 : W := mkw 0x020c877c03165b40 0x44020c877c03165b 0x203c0ffc070e3f5c 0x3f203c0ffc070e3f

def z598 : W := mkw 0x5e9fa7fd0336db40 0xf45e9fa7fd0336db 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z599 : W := mkw 0x061defff0336db40 0xe5061defff0336db 0x3e3fffff87fffffe 0xff3e3fffff87ffff

def z600 : W := mkw 0xfdb3688300000000 0xb3fdb36883000000 0xfffff003800000a2 0x0afffff003800000

def z601 : W := mkw 0xa61ddf7c4f36fb44 0x45a61ddf7c4f36fb 0xfe3ffffc7ffffffd 0xfffe3ffffc7fffff

def z602 : W := mkw 0xaf3d4f5203349240 0xf7af3d4f52033492 0x2e3c0f0007700010 0x402e3c0f00077000

def z603 : W := mkw 0x0208877c01125b40 0x440208877c01125b 0x3e000ffc07f03f5c 0xfd3e000ffc07f03f

def z604 : W := mkw 0x000078800800240c 0x2900007880080024 0x0000700000000020 0x0000007000000000

def z605 : W := mkw 0x0e11044000000000 0xf00e110440000000 0x0e00000000000000 0x000e000000000000

def z606 : W := mkw 0x0200846800104340 0x4002008468001043 0x000000e000000708 0x10000000e0000007

def z607 : W := mkw 0xf9e2f8afb88b6d20 0xbbf9e2f8afb88b6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z608 : W := mkw 0xa12c5b124f043015 0x07a12c5b124f0430 0xe03c7f007f003871 0x2de03c7f007f0038

def z609 : W := mkw 0xa1645906df0e3815 0x07a1645906df0e38 0xc1c07003ff0e3823 0x24c1c07003ff0e38

def z610 : W := mkw 0xa36c7fd6df1e3e1d 0x2fa36c7fd6df1e3e 0xe1fc7fffff0e3f7f 0x3fe1fc7fffff0e3f

def z611 : W := mkw 0xfa82fde96dd1772c 0x29fa82fde96dd177 0xfe03ffe07ff1fff9 0xfdfe03ffe07ff1ff

def z612 : W := mkw 0x000001004550120c 0x0000000100455012 0x0000000007700000 0x4000000000077000

def z613 : W := mkw 0xf9a2000000000000 0x12f9a20000000000 0xc1c0000000000000 0x00c1c00000000000

def z614 : W := mkw 0x0000100008002000 0x0000001000080020 0xc000700078003861 0x2dc0007000780038

def z615 : W := mkw 0x012c021202040011 0x06012c0212020400 0x003c000000000000 0x00003c0000000000

def z616 : W := mkw 0xfffffffc7fffff4f 0x7ffffffffc7fffff 0xfffffffc7ffffffd 0xfffffffffc7fffff

def z617 : W := mkw 0xfba26cc300000000 0xb3fba26cc3000000 0xffc07fe38000007a 0x09ffc07fe3800000

def z618 : W := mkw 0x0040902cb88b6d20 0x080040902cb88b6d 0x100380fc788fffcd 0xbf100380fc788fff

def z619 : W := mkw 0xfdf71004feefa803 0x12fdf71004feefa8 0xfffff01ffffff8e7 0xeffffff01ffffff8

def z620 : W := mkw 0x55f7b0adbaafed23 0x1a55f7b0adbaafed 0xd1fff0fff88fffef 0xbfd1fff0fff88fff

def z621 : W := mkw 0xa920000044400003 0x12a9200000444000 0x0000000000000000 0x0000000000000000

def z622 : W := mkw 0x0419823800000000 0x4004198238000000 0x003f801c00000084 0x02003f801c000000

def z623 : W := mkw 0x5e93846820f1c342 0x505e93846820f1c3 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z624 : W := mkw 0x02007dc00910360c 0x2902007dc0091036 0x3e007fe007f03f78 0xfd3e007fe007f03f

def z625 : W := mkw 0x0539021200000000 0xd205390212000000 0x003c000000000000 0x00003c0000000000

def z626 : W := mkw 0x0000000064c00000 0x000000000064c000 0x000000007ff00001 0xc4000000007ff000

def z627 : W := mkw 0x0000000400020800 0x0000000004000208 0x0000001c000e3844 0x2f0000001c000e38

def z628 : W := mkw 0xfa00fdec6dd27f0c 0x29fa00fdec6dd27f 0xfe03fffc7ffffffd 0xfffe03fffc7fffff

def z629 : W := mkw 0xfe157dc06ff4b60c 0x29fe157dc06ff4b6 0xfe3fffe07ffffff9 0xfffe3fffe07fffff

def z630 : W := mkw 0x50c2a0a930890000 0x0050c2a0a9308900 0xd1c3f0fff88fc0ef 0x8fd1c3f0fff88fc0

def z631 : W := mkw 0xfa007dc06dd0360c 0x29fa007dc06dd036 0xee007f007f700031 0x40ee007f007f7000

def z632 : W := mkw 0xfa407dc4fdda3e0c 0x29fa407dc4fdda3e 0xffc07ffffffe3f7f 0xffffc07ffffffe3f

def z633 : W := mkw 0xfdf7a0a976edc523 0x1afdf7a0a976edc5 0xffff80e07fffc789 0xdeffff80e07fffc7

def z634 : W := mkw 0x0619065000000000 0x4006190650000000 0x2e3c0f0000000010 0x002e3c0f00000000

def z635 : W := mkw 0xfffbeefb30890000 0xf3fffbeefb308900 0xfffffffff88fc0ff 0x8ffffffffff88fc0

def z636 : W := mkw 0xfdbb823b00000000 0xd2fdbb823b000000 0xffff801f80000086 0x0affff801f800000

def z637 : W := mkw 0xfa007dc06dd0360c 0x29fa007dc06dd036 0xc0007fe078003f79 0x31c0007fe078003f

def z638 : W := mkw 0xfdff4b1277ed9017 0x17fdff4b1277ed90 0xffff8f007fffc091 0xceffff8f007fffc0

def z639 : W := mkw 0x50c21004b88b6d20 0x0850c21004b88b6d 0xd1c38000788fff81 0xbed1c38000788fff

def z640 : W := mkw 0x0619877801101200 0x4006198778011012 0x3e3f8ffc07f03fdc 0xff3e3f8ffc07f03f

def z641 : W := mkw 0x05fb823f900b4920 0xd205fb823f900b49 0x01ff801f800fc086 0x0201ff801f800fc0

def z642 : W := mkw 0x0000688300000000 0xa100006883000000 0x0000700380000022 0x0000007003800000

def z643 : W := mkw 0xf9ee5b16ffcf3817 0x17f9ee5b16ffcf38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z644 : W := mkw 0xf844000076ed8003 0x00f844000076ed80 0xfe0000007fffc001 0xccfe0000007fffc0

def z645 : W := mkw 0xf9a2e8ab00000000 0xb3f9a2e8ab000000 0xd1c3f0ff800000ee 0x0bd1c3f0ff800000

def z646 : W := mkw 0x5cd3000030e98002 0x105cd3000030e980 0xdfc3800078ffc081 0xcedfc3800078ffc0

def z647 : W := mkw 0xfdf711007ffdb60f 0x1afdf711007ffdb6 0xffff80007fffff81 0xfeffff80007fffff

def z648 : W := mkw 0xfedffffdffffff6c 0x6dfedffffdffffff 0xffffffffffffffff 0xffffffffffffffff

def z649 : W := mkw 0x5882208100000000 0xb058822081000000 0x0000000000000000 0x0000000000000000

def z650 : W := mkw 0x50c2b0adb88b6d20 0x0850c2b0adb88b6d 0xc1c3f01ff80fc0a7 0x02c1c3f01ff80fc0

def z651 : W := mkw 0x000c833c03065900 0x04000c833c030659 0x303f8ffc078fffdc 0xbf303f8ffc078fff

def z652 : W := mkw 0xfdb3000020e18002 0x12fdb3000020e180 0xffff800000f1c080 0xcaffff800000f1c0

def z653 : W := mkw 0xfdf7802c76efc903 0x12fdf7802c76efc9 0xffff80fc7fffffcd 0xffffff80fc7fffff

def z654 : W := mkw 0xffb3eceb00000000 0xf3ffb3eceb000000 0xdfc3f0e3800000aa 0x00dfc3f0e3800000

def z655 : W := mkw 0xa16c5a16de0e2815 0x07a16c5a16de0e28 0xc1fc701ff80e0027 0x02c1fc701ff80e00

def z656 : W := mkw 0x01e2000010090003 0x1201e20000100900 0x01c0000000000000 0x0001c00000000000

def z657 : W := mkw 0x0000a0a900000000 0x000000a0a9000000 0x000070ff8000006e 0x01000070ff800000

def z658 : W := mkw 0xad75000076ed8003 0x12ad75000076ed80 0x2e3c00007fffc001 0xc42e3c00007fffc0

def z659 : W := mkw 0x041d833c0326d940 0x44041d833c0326d9 0x203f8f1c070ff8d4 0x2f203f8f1c070ff8

def z660 : W := mkw 0xf800000000000000 0x00f8000000000000 0xfe00000000000000 0x08fe000000000000

def z661 : W := mkw 0x0411000000000000 0x0004110000000000 0x3e3f800000000080 0x0a3e3f8000000000

def z662 : W := mkw 0x0535000002248003 0x1205350000022480 0x003c000000000000 0x00003c0000000000

def z663 : W := mkw 0x0000802800004100 0x0000008028000041 0x100380e00081c788 0x90100380e00081c7

def z664 : W := mkw 0x5a0025c021d01608 0x285a0025c021d016 0x3e000fe007f03f58 0xfd3e000fe007f03f

def z665 : W := mkw 0xffbbefff01125b40 0xf7ffbbefff01125b 0xffffffff80003ffe 0x3bffffffff80003f

def z666 : W := mkw 0x0a00044000500208 0x200a000440005002 0x0e00000000700000 0x400e000000007000

def z667 : W := mkw 0xf1e60000768d0001 0x02f1e60000768d00 0xf1ff80007f8fc081 0x8ef1ff80007f8fc0

def z668 : W := mkw 0xffffeeff920e0811 0xf7ffffeeff920e08 0xffffffff800e00fe 0x0bffffffff800e00

def z669 : W := mkw 0xf80078806cc0240c 0x29f80078806cc024 0xfe0070007ff00021 0xccfe0070007ff000

def z670 : W := mkw 0xab6c5f56df5e3a1d 0x27ab6c5f56df5e3a 0xeffc7f1fff7e3877 0x6feffc7f1fff7e38

def z671 : W := mkw 0xffbfeffb03349240 0xf7ffbfeffb033492 0xffffffff877000fe 0x4bffffffff877000

def z672 : W := mkw 0x041180280020c140 0x40041180280020c1 0x000380000001c080 0x00000380000001c0

def z673 : W := mkw 0x0200054001101200 0x0002000540011012 0x00000fe000003f58 0x3100000fe000003f

def z674 : W := mkw 0xfa08fffc6dd27f4c 0x6dfa08fffc6dd27f 0xfe007ffc7ff03f7d 0xfdfe007ffc7ff03f

def z675 : W := mkw 0x061d075003349240 0x44061d0750033492 0x3e3f8f0007ffc090 0xce3e3f8f0007ffc0

def z676 : W := mkw 0xfa08eefb00000000 0xe1fa08eefb000000 0xfe007fff8000007e 0x09fe007fff800000

def z677 : W := mkw 0xa16c5b16ffefb817 0x07a16c5b16ffefb8 0xe1fc7f1ffffff877 0xefe1fc7f1ffffff8

def z678 : W := mkw 0xfdff823b76ed8003 0xd2fdff823b76ed80 0xffff801fffffc087 0xceffff801fffffc0

def z679 : W := mkw 0xf80078806cc0240c 0x29f80078806cc024 0xd00070e078803f69 0xbdd00070e078803f

def z680 : W := mkw 0xffbbeffb01101200 0xf3ffbbeffb011012 0xffffffff87f03ffe 0xffffffffff87f03f

def z681 : W := mkw 0xf9e278807cc9240f 0x3bf9e278807cc924 0xc1c0700078000021 0x00c1c07000780000

def z682 : W := mkw 0x061d877803349240 0x44061d8778033492 0x3e3f8ffc077000dc 0x4b3e3f8ffc077000

def z683 : W := mkw 0xffb3a4e900000000 0xf2ffb3a4e9000000 0xffff80e000000088 0x0affff80e0000000

def z684 : W := mkw 0x5ed3b4edb88b6d20 0xf85ed3b4edb88b6d 0xdfc3f0fff88fffef 0xbfdfc3f0fff88fff

def z685 : W := mkw 0xf80030806cc02400 0x08f80030806cc024 0xfe0070e07ff03f69 0xfdfe0070e07ff03f

def z686 : W := mkw 0x05f7802d922fc923 0x1205f7802d922fc9 0x01ff801f800fc086 0x0201ff801f800fc0

def z687 : W := mkw 0xa16c5b16df0e3815 0x07a16c5b16df0e38 0x203c0f007f0e3811 0x24203c0f007f0e38

def z688 : W := mkw 0x0000308188002420 0x0800003081880024 0x0000700380000022 0x0000007003800000

def z689 : W := mkw 0xffffffffffde3e1d 0xffffffffffffde3e 0xfffffffffffe3fff 0xfffffffffffffe3f

def z690 : W := mkw 0x52c2fdedb99b7f2c 0x2952c2fdedb99b7f 0xd1c3fffff88fffff 0xbfd1c3fffff88fff

def z691 : W := mkw 0xffb37dc06dd0360c 0x3bffb37dc06dd036 0xffffffe07ff03ff9 0xffffffffe07ff03f

def z692 : W := mkw 0x05b3000000000000 0x1205b30000000000 0x01ff800000000080 0x0201ff8000000000

def z693 : W := mkw 0x061185680130d340 0x40061185680130d3 0x3e038fe007f1ffd8 0xfd3e038fe007f1ff

def z694 : W := mkw 0x061d877c03061800 0x44061d877c030618 0x3e3f8ffc070e38dc 0x2f3e3f8ffc070e38

def z695 : W := mkw 0x061d07540336db40 0x44061d07540336db 0x2e3c0f0007ffff10 0xf42e3c0f0007ffff

def z696 : W := mkw 0x5000308028802400 0x0850003080288024 0xc000700078000021 0x00c0007000780000

def z697 : W := mkw 0x50c23085b88b6d20 0x0850c23085b88b6d 0xc1c07003f88fff23 0xb4c1c07003f88fff

def z698 : W := mkw 0x05bf823f0226c940 0xd605bf823f0226c9 0x01ff801f800fc086 0x0201ff801f800fc0

def z699 : W := mkw 0xa73dcf7e4736db55 0x47a73dcf7e4736db 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z700 : W := mkw 0x061d867802248000 0x40061d8678022480 0x3e3f8ffc07ffc0dc 0xcf3e3f8ffc07ffc0

def z701 : W := mkw 0x0611846800000000 0x4006118468000000 0x1e0380e000000088 0x001e0380e0000000

def z702 : W := mkw 0x50c2b0a9b8892420 0x0850c2b0a9b88924 0xd1c3f0fff80000ef 0x0bd1c3f0fff80000

def z703 : W := mkw 0xfff74d4077fd920f 0x33fff74d4077fd92 0xffff8f007fffc091 0xceffff8f007fffc0

def z704 : W := mkw 0x061d877c0336db40 0x44061d877c0336db 0x2e3c0ffc07703f5c 0x712e3c0ffc07703f

def z705 : W := mkw 0xfa00fdededd27f2c 0x29fa00fdededd27f 0xfe007ffffff03f7f 0xfdfe007ffffff03f

def z706 : W := mkw 0x061d877c0336db40 0x44061d877c0336db 0x003f8ffc000fffdc 0x33003f8ffc000fff

def z707 : W := mkw 0x00441104ff8f3815 0x0400441104ff8f38 0x000000007f8ff801 0xa4000000007f8ff8

def z708 : W := mkw 0xa9284a1200000000 0xb3a9284a12000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z709 : W := mkw 0xa16c5b125f0c3005 0x03a16c5b125f0c30 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z710 : W := mkw 0xa771dc6adc38e355 0x43a771dc6adc38e3 0xdfc3f0e3f8f1c7ab 0xd0dfc3f0e3f8f1c7

def z711 : W := mkw 0xffbbeefb64e18002 0xf3ffbbeefb64e180 0xfffffffffff1c0ff 0xcffffffffffff1c0

def z712 : W := mkw 0xa16c5b16df0e3815 0x07a16c5b16df0e38 0xe1fc7f1fff0e0037 0x02e1fc7f1fff0e00

def z713 : W := mkw 0x56df37d1bbbdb660 0x4c56df37d1bbbdb6 0xeffc7f03ff700033 0x40effc7f03ff7000

def z714 : W := mkw 0x5df7000076ed8003 0x125df7000076ed80 0x1fff80007fffc081 0xc61fff80007fffc0

def z715 : W := mkw 0x045d823c922ec951 0x44045d823c922ec9 0x003f801c000fc084 0x02003f801c000fc0

def z716 : W := mkw 0xfdbb6a9300000000 0xb3fdbb6a93000000 0xffffff1f800000f6 0x0bffffff1f800000

def z717 : W := mkw 0xffbbeefb00014120 0xf3ffbbeefb000141 0xffffffff8001c0fe 0x0bffffffff8001c0

def z718 : W := mkw 0xfa007dc06dd0360c 0x29fa007dc06dd036 0x3e000fe07ff03f19 0xf43e000fe07ff03f

def z719 : W := mkw 0xffbbeefb00000000 0xf3ffbbeefb000000 0xeffc7fff8000007e 0x01effc7fff800000

def z720 : W := mkw 0x55f7000032ad8003 0x1255f7000032ad80 0xffff80007fffc081 0xceffff80007fffc0

def z721 : W := mkw 0xaf3d4f524774925d 0x67af3d4f52477492 0x2e3c0f0007700010 0x402e3c0f00077000

def z722 : W := mkw 0x0208ffff89127b54 0xe50208ffff89127b 0x00007fff80003f7e 0x3100007fff80003f

def z723 : W := mkw 0xffbbeefb0020c140 0xf3ffbbeefb0020c1 0xffffffff8001c0fe 0x0bffffffff8001c0

def z724 : W := mkw 0x54d7000076ed8003 0x0054d7000076ed80 0xffff80007fffc081 0xceffff80007fffc0

def z725 : W := mkw 0xfa007dc04d103204 0x21fa007dc04d1032 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z726 : W := mkw 0xafbbeefb00000000 0xf3afbbeefb000000 0x2fffffff800000fe 0x032fffffff800000

def z727 : W := mkw 0x5b6c26d6b2de0e19 0x2e5b6c26d6b2de0e 0x1ffc00ff80fe070e 0xd21ffc00ff80fe07

def z728 : W := mkw 0xfe9beef900000000 0x61fe9beef9000000 0xffffffff800000fe 0x0bffffffff800000

def z729 : W := mkw 0xf1aeebbb67855535 0x0ff1aeebbb678555 0x303f8fe00781c798 0x90303f8fe00781c7

def z730 : W := mkw 0xa1285a1208002000 0x03a1285a12080020 0xe1fc7f1ff8003877 0x2fe1fc7f1ff80038

def z731 : W := mkw 0xad394a1200000000 0x13ad394a12000000 0xeffc7f1f80000076 0x0beffc7f1f800000

def z732 : W := mkw 0xa128ca3b00000000 0xc3a128ca3b000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z733 : W := mkw 0x016c5b169b0e3815 0x07016c5b169b0e38 0xc1fc7f1ff80e3877 0x2fc1fc7f1ff80e38

def z734 : W := mkw 0xffbbeefb20b1c760 0xfbffbbeefb20b1c7 0xffffffff80f1c7fe 0xdbffffffff80f1c7

def z735 : W := mkw 0x5e93a4e920f1c768 0x685e93a4e920f1c7 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z736 : W := mkw 0x5c9b5b16a9e3b816 0x155c9b5b16a9e3b8 0x1e03ff1f80f1f8f6 0xe11e03ff1f80f1f8

def z737 : W := mkw 0xfdf7208176ed8423 0x1afdf7208176ed84 0xffff80007fffc081 0xceffff80007fffc0

def z738 : W := mkw 0xa739eefb00000000 0xe3a739eefb000000 0xffffffff800000fe 0x0bffffffff800000

def z739 : W := mkw 0x0208fffd89127f6c 0x6d0208fffd89127f 0x00007fff80003f7e 0x3100007fff80003f

def z740 : W := mkw 0xffbbeefb44400000 0xf3ffbbeefb444000 0xffffffff877000fe 0x4bffffffff877000

def z741 : W := mkw 0x0040902cb88b6d20 0x080040902cb88b6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z742 : W := mkw 0x5cd7000076ed8003 0x105cd7000076ed80 0x3e3f80007fffc081 0xce3e3f80007fffc0

def z743 : W := mkw 0x50c2b0adb88b6d20 0x0850c2b0adb88b6d 0xc1c3f0fff80fffef 0x33c1c3f0fff80fff

def z744 : W := mkw 0x5fbbeefb00000000 0xf35fbbeefb000000 0x1fffffff800000fe 0x031fffffff800000

def z745 : W := mkw 0x5e93a4e920f1c762 0x585e93a4e920f1c7 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z746 : W := mkw 0x569ba6f920b1c760 0x48569ba6f920b1c7 0xffffffff80f1c7fe 0xdbffffffff80f1c7

def z747 : W := mkw 0xf9aaeabb00000000 0xb3f9aaeabb000000 0xf1ffffff800000fe 0x0bf1ffffff800000

def z748 : W := mkw 0xffbbeefb00000000 0xf3ffbbeefb000000 0xffffffff87f000fe 0xcfffffffff87f000

def z749 : W := mkw 0xa1685b16990a3814 0x07a1685b16990a38 0xe1fc7f1ff80e3877 0x2fe1fc7f1ff80e38

def z750 : W := mkw 0x020015404d103204 0x00020015404d1032 0x3e000fe07ff03f59 0xfd3e000fe07ff03f

def z751 : W := mkw 0x0208ffff89127f74 0x4d0208ffff89127f 0x00007fff80003f7e 0x3100007fff80003f

def z752 : W := mkw 0x5e9ba6f900000000 0xf05e9ba6f9000000 0xffffffff800000fe 0x0bffffffff800000

def z753 : W := mkw 0x00441104df0f7935 0x0400441104df0f79 0x000000007f0ff801 0x24000000007f0ff8

def z754 : W := mkw 0x024ceefb76ed8003 0xe1024ceefb76ed80 0x00007fffffffc07f 0xc500007fffffffc0

def z755 : W := mkw 0x569beefb00000000 0xe1569beefb000000 0xffffffff800000fe 0x0bffffffff800000

def z756 : W := mkw 0xa96c5b16df0e3815 0xb7a96c5b16df0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z757 : W := mkw 0xfa0025c065d01608 0x28fa0025c065d016 0xfe000fe07ff03f59 0xfdfe000fe07ff03f

def z758 : W := mkw 0x00c2b0ad980b6d20 0x0800c2b0ad980b6d 0xc1c3f0fff80fffef 0x3fc1c3f0fff80fff

def z759 : W := mkw 0xa12c5b164f063804 0x07a12c5b164f0638 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z760 : W := mkw 0x0200154009103200 0x0002001540091032 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z761 : W := mkw 0xa1684a1210080000 0x03a1684a12100800 0xe1fc7f1ff80e0077 0x0fe1fc7f1ff80e00

def z762 : W := mkw 0xa16c5b16df3eba55 0x07a16c5b16df3eba 0xe1fc7f1fff7e3877 0x6fe1fc7f1fff7e38

def z763 : W := mkw 0x5693a4e920814520 0x485693a4e9208145 0x1e0380e00081c788 0x901e0380e00081c7

def z764 : W := mkw 0x061d877c0336db40 0x44061d877c0336db 0x3e3f8fe007ffff98 0xf43e3f8fe007ffff

def z765 : W := mkw 0xa16c5b16df0e3815 0x07a16c5b16df0e38 0xf1ffff1fff8ff8f7 0xaff1ffff1fff8ff8

def z766 : W := mkw 0xfa827dc16dd0360c 0x29fa827dc16dd036 0xffc07fe3fff03f7b 0xfdffc07fe3fff03f

def z767 : W := mkw 0x05bb933b6dd0360c 0xda05bb933b6dd036 0x01ff801ffff03f87 0xf601ff801ffff03f

def z768 : W := mkw 0x004c5b169b0e3814 0x05004c5b169b0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z769 : W := mkw 0xa1685b16dd0a3815 0x07a1685b16dd0a38 0xe1fc7f1ff8003877 0x2be1fc7f1ff80038

def z770 : W := mkw 0x0619867800000000 0x4006198678000000 0xffffffff800000fe 0x0bffffffff800000

def z771 : W := mkw 0x00441104ffeffd37 0x0c00441104ffeffd 0x000000007fffff01 0xf4000000007fffff

def z772 : W := mkw 0x004411049b3efb40 0x04004411049b3efb 0x000000007fffff01 0xf4000000007fffff

def z773 : W := mkw 0xa1645904df0e3805 0x03a1645904df0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z774 : W := mkw 0xad35b0adce66ed23 0x1aad35b0adce66ed 0x2e3c70ff87703f6e 0x712e3c70ff87703f

def z775 : W := mkw 0x00441104df0e7915 0x0400441104df0e79 0x000000007f8fff01 0xb4000000007f8fff

def z776 : W := mkw 0xad75000076ed8003 0x12ad75000076ed80 0x3e3f80007fffc081 0xce3e3f80007fffc0

def z777 : W := mkw 0x061d877d8336db60 0x44061d877d8336db 0x3e3f8fff87ffffde 0xff3e3f8fff87ffff

def z778 : W := mkw 0xffbbeefb20c10002 0xf3ffbbeefb20c100 0xffffffff800000fe 0x0bffffffff800000

def z779 : W := mkw 0xffbbeefb00208000 0xf3ffbbeefb002080 0xffffffff80f1c0fe 0xcbffffffff80f1c0

def z780 : W := mkw 0xf9e27883fcc9242c 0xbbf9e27883fcc924 0xc1c07003f8000023 0x00c1c07003f80000

def z781 : W := mkw 0xf1aaeabb20814520 0x0bf1aaeabb208145 0xf1ffffff8081c7fe 0x9bf1ffffff8081c7

def z782 : W := mkw 0x0208b7fc09127f40 0x4c0208b7fc09127f 0x00007ffc00003f7c 0x3100007ffc00003f

def z783 : W := mkw 0x061505440336db40 0x04061505440336db 0x3e3f8fe007ffffd8 0xff3e3f8fe007ffff

def z784 : W := mkw 0x061d877c0336db40 0x44061d877c0336db 0xffffffff87fffffe 0xffffffffff87ffff

def z785 : W := mkw 0xfb207dc26dd0360c 0x2bfb207dc26dd036 0xffc07fe3fff03f7b 0xfdffc07fe3fff03f

def z786 : W := mkw 0xa2005d406dd0360c 0x09a2005d406dd036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z787 : W := mkw 0x5e93a4e920c00408 0xf85e93a4e920c004 0x1e0380e000000088 0x001e0380e0000000

def z788 : W := mkw 0xfdb7000066e48000 0x12fdb7000066e480 0xffff80007fffc081 0xceffff80007fffc0

def z789 : W := mkw 0x05ff823f922ec951 0xd605ff823f922ec9 0x01ff801f800fc086 0x0201ff801f800fc0

def z790 : W := mkw 0x0208ffff89127f3c 0x2d0208ffff89127f 0x00007fff80003f7e 0x3100007fff80003f

def z791 : W := mkw 0x0208ffff89127f2c 0xe90208ffff89127f 0x00007fff80003f7e 0x3100007fff80003f

def z792 : W := mkw 0xffbbeefb20c00408 0xfbffbbeefb20c004 0xffffffff800000fe 0x0bffffffff800000

def z793 : W := mkw 0xfbea877c75db5b43 0x56fbea877c75db5b 0xc1c00ffc78003f5d 0x31c1c00ffc78003f

def z794 : W := mkw 0xffbbeefb00218002 0xf3ffbbeefb002180 0xffffffff8001c0fe 0x0bffffffff8001c0

def z795 : W := mkw 0x0208977c89127b54 0x440208977c89127b 0x00000ffc00003f5c 0x3100000ffc00003f

def z796 : W := mkw 0x57bbeefb00000000 0xf357bbeefb000000 0xd1ffffff800000fe 0x0bd1ffffff800000

def z797 : W := mkw 0x5ed7b5eddf0e3815 0xf45ed7b5eddf0e38 0x1e0380e07f0e3889 0x241e0380e07f0e38

def z798 : W := mkw 0xaf39eefb00000000 0xf3af39eefb000000 0xeffc7fff8000007e 0x0beffc7fff800000

def z799 : W := mkw 0xfdf7208076ed8003 0x12fdf7208076ed80 0xfffff0e07fffc0e9 0xcffffff0e07fffc0

def z800 : W := mkw 0xff396ed200000000 0xf3ff396ed2000000 0xfffc7fff8000007e 0x0bfffc7fff800000

def z801 : W := mkw 0x0655956cdf3efb55 0x440655956cdf3efb 0x1e0380e07fffff89 0xf41e0380e07fffff

def z802 : W := mkw 0xa415000046248000 0x00a4150000462480 0xfe3f80007fffc081 0xcefe3f80007fffc0

def z803 : W := mkw 0x057d823c122ec941 0x46057d823c122ec9 0x01ff801c000fc084 0x0201ff801c000fc0

def z804 : W := mkw 0xf9e278837cc9240f 0xbbf9e278837cc924 0xc1c07003f8000023 0x00c1c07003f80000

def z805 : W := mkw 0xa1685a1298082000 0x03a1685a12980820 0xe1fc7f1ff8000077 0x0be1fc7f1ff80000

def z806 : W := mkw 0x0208fffe89127f5c 0x6d0208fffe89127f 0x00007fff80003f7e 0x3100007fff80003f

def z807 : W := mkw 0xa16c5a16de0e2815 0x07a16c5a16de0e28 0xe1fc7f1ff80e0077 0x0be1fc7f1ff80e00

def z808 : W := mkw 0xaf3d4f524774920f 0xf3af3d4f52477492 0x2e3c0f0007700010 0x402e3c0f00077000

def z809 : W := mkw 0xfa827dc06dd1360e 0x39fa827dc06dd136 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z810 : W := mkw 0xfa007dc06dd0360c 0x29fa007dc06dd036 0xfe03ffe07ffffff9 0xfffe03ffe07fffff

def z811 : W := mkw 0x05bbca3b00000000 0xd305bbca3b000000 0x01ffff1f800000f6 0x0301ffff1f800000

def z812 : W := mkw 0xa1284a1244000000 0x03a1284a12440000 0xe1fc7f1fff000077 0x0fe1fc7f1fff0000

def z813 : W := mkw 0x5a0035c06dd0360c 0x285a0035c06dd036 0x3e000fe07ff03f59 0xfd3e000fe07ff03f

def z814 : W := mkw 0xaf3d4f524774921f 0x37af3d4f52477492 0x2e3c0f0007700010 0x402e3c0f00077000

def z815 : W := mkw 0x00441104ffbfff75 0x0c00441104ffbfff 0x000000007fffff01 0xf4000000007fffff

def z816 : W := mkw 0xfba27dc06dd0360c 0x3bfba27dc06dd036 0xffc07fe07ff03f79 0xfdffc07fe07ff03f

def z817 : W := mkw 0xa16c5b16df0e3815 0x07a16c5b16df0e38 0xf1fc7fffff8e3f7f 0xbff1fc7fffff8e3f

def z818 : W := mkw 0xfb207dc06dd0360f 0x3bfb207dc06dd036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z819 : W := mkw 0x05f7000076ed8003 0x1205f7000076ed80 0x3fff80007fffc081 0xce3fff80007fffc0

def z820 : W := mkw 0x5e93a4e920c00000 0xf05e93a4e920c000 0x1e0380e000f00088 0xc01e0380e000f000

def z821 : W := mkw 0xf1286a9200000000 0x03f1286a92000000 0xf1fc7fff8000007e 0x0bf1fc7fff800000

def z822 : W := mkw 0xaf795e56b88b6d20 0xfbaf795e56b88b6d 0x2e3c0f00788fff11 0xb42e3c0f00788fff

def z823 : W := mkw 0xf9286a9200000000 0x23f9286a92000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z824 : W := mkw 0xa1285b16cd023814 0x07a1285b16cd0238 0xe1fc7f1fff003877 0x2fe1fc7f1fff0038

def z825 : W := mkw 0x00441104fffffb57 0x0400441104fffffb 0x000000007fffff01 0xf4000000007fffff

def z826 : W := mkw 0xfc1dfabc6ee6ed4c 0x6dfc1dfabc6ee6ed 0xc03ff01c780fc0a5 0x02c03ff01c780fc0

def z827 : W := mkw 0x5e93a4e920f1860a 0xf85e93a4e920f186 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z828 : W := mkw 0x045d823c122fc943 0x44045d823c122fc9 0x003f801c000fc084 0x02003f801c000fc0

def z829 : W := mkw 0xfdf7000076ed8003 0x12fdf7000076ed80 0xefff80007f7fc081 0x42efff80007f7fc0

def z830 : W := mkw 0xfa007dc06dd0360c 0x29fa007dc06dd036 0xee007fe07f703f79 0x71ee007fe07f703f

def z831 : W := mkw 0xa16c5a12de0c2015 0x03a16c5a12de0c20 0xe1fc7f1fff0e0077 0x0fe1fc7f1fff0e00

def z832 : W := mkw 0x045d823c922fc960 0x44045d823c922fc9 0x003f801c000fc084 0x02003f801c000fc0

def z833 : W := mkw 0x50c2b0a938892400 0x0850c2b0a9388924 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z834 : W := mkw 0xa7bbce7b00000000 0xd3a7bbce7b000000 0xffffffff800000fe 0x0bffffffff800000

def z835 : W := mkw 0x0200054065d01200 0x000200054065d012 0x3e000fe07ff03f59 0xfd3e000fe07ff03f

def z836 : W := mkw 0xff39eefa00000000 0x63ff39eefa000000 0xffffffff800000fe 0x0bffffffff800000

def z837 : W := mkw 0x50c2b0ad980a6900 0x0050c2b0ad980a69 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z838 : W := mkw 0xa1284a1244000015 0x03a1284a12440000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z839 : W := mkw 0xfa827dc06dd0360c 0x29fa827dc06dd036 0xffc3ffe07ff03ff9 0xffffc3ffe07ff03f

def z840 : W := mkw 0x05ff823e922fc953 0x5605ff823e922fc9 0x01ff801f800fc086 0x0201ff801f800fc0

def z841 : W := mkw 0xafbbce7b00000000 0xf3afbbce7b000000 0xefffff1f800000f6 0x0befffff1f800000

def z842 : W := mkw 0xa128ca3a00000000 0x03a128ca3a000000 0xf1ffffff800000fe 0x0bf1ffffff800000

def z843 : W := mkw 0x5200054021901200 0x0052000540219012 0xfe000fe07ff03f59 0xfdfe000fe07ff03f

def z844 : W := mkw 0x5e93a4e920f1c342 0xf05e93a4e920f1c3 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z845 : W := mkw 0xffbb6ed300000000 0xf3ffbb6ed3000000 0xeffc7f1f80000076 0x0beffc7f1f800000

def z846 : W := mkw 0xffbbeefb00308240 0xf3ffbbeefb003082 0xffffffff807000fe 0x4bffffffff807000

def z847 : W := mkw 0xa16c5b16df0e3815 0x07a16c5b16df0e38 0xfffc7f1ffffe3877 0xeffffc7f1ffffe38

def z848 : W := mkw 0xfa827dc16dd1362c 0x29fa827dc16dd136 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z849 : W := mkw 0xffbbeefb44000000 0xf3ffbbeefb440000 0xffffffffff0000ff 0x0fffffffffff0000

def z850 : W := mkw 0xfa005d406dd03204 0x01fa005d406dd032 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z851 : W := mkw 0xa1685b16dd0a3804 0x03a1685b16dd0a38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z852 : W := mkw 0x04550000562c8001 0x0004550000562c80 0x3e3f80007fffc081 0xce3e3f80007fffc0

def z853 : W := mkw 0xfa007dc1edd0362c 0x29fa007dc1edd036 0xfe007fe3fff03f7b 0xfdfe007fe3fff03f

def z854 : W := mkw 0xaf3d4f524774924c 0xf7af3d4f52477492 0x2e3c0f0007700010 0x402e3c0f00077000

def z855 : W := mkw 0xffbbeefb64c00000 0xf3ffbbeefb64c000 0xfffffffff80000ff 0x0bfffffffff80000

def z856 : W := mkw 0xa16c1314df0e3801 0x06a16c1314df0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z857 : W := mkw 0xa1aaca3b00000000 0x03a1aaca3b000000 0xe1ffff1f800000f6 0x0be1ffff1f800000

def z858 : W := mkw 0x508aa2b900000000 0x00508aa2b9000000 0xf1ffffff800000fe 0x0bf1ffffff800000

def z859 : W := mkw 0xf9e6000076cd0001 0x02f9e6000076cd00 0xffff80007fffc081 0xceffff80007fffc0

def z860 : W := mkw 0xa16c5a169a0e2811 0x07a16c5a169a0e28 0xe1fc7f1ff80e3877 0x2fe1fc7f1ff80e38

def z861 : W := mkw 0xf1aa4a1200000000 0x03f1aa4a12000000 0xf1ffff1f800000f6 0x0bf1ffff1f800000

def z862 : W := mkw 0xa16c5b16df5e3a1d 0x07a16c5b16df5e3a 0xe1fc7f1fff7e3877 0x6fe1fc7f1fff7e38

def z863 : W := mkw 0x5e93a4e920c10002 0xf05e93a4e920c100 0x1e0380e000000088 0x001e0380e0000000

def z864 : W := mkw 0x5a4435c4ffde3e1d 0x2c5a4435c4ffde3e 0x1e0000e07ffe3f09 0xf41e0000e07ffe3f

def z865 : W := mkw 0xfb286ed220d00608 0x2bfb286ed220d006 0xfffc7fff80f0077e 0xdbfffc7fff80f007

def z866 : W := mkw 0xffbbeefb20c00000 0xf3ffbbeefb20c000 0xffffffff80f000fe 0xcbffffffff80f000

def z867 : W := mkw 0x07bbeefb00000000 0xf307bbeefb000000 0x3fffffff800000fe 0x0b3fffffff800000

def z868 : W := mkw 0x07f77dc01b3db60f 0x3b07f77dc01b3db6 0x01ffffe0000ffff8 0x3301ffffe0000fff

def z869 : W := mkw 0x5e93a4e920f0c748 0xf85e93a4e920f0c7 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z870 : W := mkw 0xfdf7480076ed800f 0x33fdf7480076ed80 0xffff80007fffc081 0xceffff80007fffc0

def z871 : W := mkw 0x00c2902d980b6920 0x0000c2902d980b69 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z872 : W := mkw 0xfdf7000076ed8003 0x12fdf7000076ed80 0x3e3f80007fffc081 0xc43e3f80007fffc0

def z873 : W := mkw 0xffbbeefb00000000 0xf3ffbbeefb000000 0xffffffff80803ffe 0xbfffffffff80803f

def z874 : W := mkw 0xa539ca3a00000000 0x43a539ca3a000000 0xe1ffff1f800000f6 0x0be1ffff1f800000

def z875 : W := mkw 0xa1684a1254080001 0x03a1684a12540800 0xe1fc7f1ff8000077 0x0be1fc7f1ff80000

def z876 : W := mkw 0xa16c5b16df0f7935 0x07a16c5b16df0f79 0xe1fc7f1fff0ff877 0x2fe1fc7f1fff0ff8

def z877 : W := mkw 0xa16c5b169b0e3800 0x07a16c5b169b0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z878 : W := mkw 0xfdf7000076ed8003 0x12fdf7000076ed80 0xfffff01fffffc0e7 0xcffffff01fffffc0

def z879 : W := mkw 0x00441104ffffff2f 0x0800441104ffffff 0x000000007fffff01 0xf4000000007fffff

def z880 : W := mkw 0x05ff823f122fc943 0xd605ff823f122fc9 0x01ff801f800fc086 0x0201ff801f800fc0

def z881 : W := mkw 0x05ff823f922fc960 0xd605ff823f922fc9 0x01ff801f800fc086 0x0201ff801f800fc0

def z882 : W := mkw 0xa3284e5200000000 0xe3a3284e52000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z883 : W := mkw 0xad750000566c8003 0x12ad750000566c80 0xffff80007fffc081 0xceffff80007fffc0

def z884 : W := mkw 0xfbaaeefb00000000 0xf3fbaaeefb000000 0xe1fc7fff8000007e 0x0be1fc7fff800000

def z885 : W := mkw 0xfa007dc06dd0360c 0x29fa007dc06dd036 0xffc07ffffff03f7f 0xffffc07ffffff03f

def z886 : W := mkw 0xfa827dc06dd1360c 0x29fa827dc06dd136 0xfe03ffe07ff1fff9 0xfdfe03ffe07ff1ff

def z887 : W := mkw 0x004c1314df0e3815 0x04004c1314df0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z888 : W := mkw 0xa328ce7a00000000 0x43a328ce7a000000 0xe1fc7fff8000007e 0x0be1fc7fff800000

def z889 : W := mkw 0xf8441104ffce3815 0x04f8441104ffce38 0xfe0000007ffe3801 0xecfe0000007ffe38

def z890 : W := mkw 0xa1aa4a1300000000 0x93a1aa4a13000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z891 : W := mkw 0xa1685b12dd083015 0x03a1685b12dd0830 0xe1fc7f1fff003877 0x2fe1fc7f1fff0038

def z892 : W := mkw 0xfdf7208176ed8003 0x12fdf7208176ed80 0xfffff003ffffc0a3 0xcefffff003ffffc0

def z893 : W := mkw 0xaf3d4f5247349255 0xf7af3d4f52473492 0x2e3c0f0007700010 0x402e3c0f00077000

def z894 : W := mkw 0xa7394e5200000000 0x43a7394e52000000 0xeffc7f1f80000076 0x0beffc7f1f800000

def z895 : W := mkw 0x05ff823f922fc971 0x4605ff823f922fc9 0x01ff801f800fc086 0x0201ff801f800fc0

def z896 : W := mkw 0xa96c5b16df4e3817 0x17a96c5b16df4e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z897 : W := mkw 0x0208ffff89127f60 0xed0208ffff89127f 0x00007fff80003f7e 0x3100007fff80003f

def z898 : W := mkw 0xaac2cd6dd55b5b2c 0x21aac2cd6dd55b5b 0x2fc38f1f877fc096 0x422fc38f1f877fc0

def z899 : W := mkw 0xffbbeefb20e1c522 0xfbffbbeefb20e1c5 0xffffffff80f1c7fe 0xdbffffffff80f1c7

def z900 : W := mkw 0xf9a669870336db40 0xb7f9a669870336db 0xc1c0700387ffff22 0xf4c1c0700387ffff

def z901 : W := mkw 0xfdf7000076ed8003 0x12fdf7000076ed80 0xffff80e07fffffc9 0xffffff80e07fffff

def z902 : W := mkw 0x00441104df2ef955 0x0400441104df2ef9 0x000000007f0ff801 0x24000000007f0ff8

def z903 : W := mkw 0xf9aa4a1200000000 0x13f9aa4a12000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z904 : W := mkw 0xfa007dc2edd0361c 0x29fa007dc2edd036 0xfe007fe3fff03f7b 0xfdfe007fe3fff03f

def z905 : W := mkw 0x00441104df1e3a15 0x0400441104df1e3a 0x000000007ffe3f01 0xf4000000007ffe3f

def z906 : W := mkw 0xa200054045101200 0x00a2000540451012 0xfe000fe07ff03f59 0xfdfe000fe07ff03f

def z907 : W := mkw 0x045d823c922ec940 0x44045d823c922ec9 0x01ff801f800fc086 0x0201ff801f800fc0

def z908 : W := mkw 0xf9e27883fcc92423 0xbbf9e27883fcc924 0xc1c07003f8000023 0x00c1c07003f80000

def z909 : W := mkw 0x5e93a4e920b1c760 0xf85e93a4e920b1c7 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z910 : W := mkw 0x0208df7c09127b44 0x450208df7c09127b 0x00007ffc00003f7c 0x3100007ffc00003f

def z911 : W := mkw 0xf3aaeefb00000000 0xe3f3aaeefb000000 0xf1ffffff800000fe 0x0bf1ffffff800000

def z912 : W := mkw 0x00441104df1e3e1d 0x0c00441104df1e3e 0x000000007f0e3f01 0x34000000007f0e3f

def z913 : W := mkw 0xa5394a1200000000 0xd3a5394a12000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z914 : W := mkw 0xffbbeefb20f1860a 0xfbffbbeefb20f186 0xffffffff80f1c7fe 0xdbffffffff80f1c7

def z915 : W := mkw 0xfcd7000076ed8000 0x00fcd7000076ed80 0xffff80007fffc081 0xceffff80007fffc0

def z916 : W := mkw 0xfa0035c06dd03600 0x08fa0035c06dd036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z917 : W := mkw 0xfdf7480076ed8003 0x13fdf7480076ed80 0xffffff007fffc0f1 0xcfffffff007fffc0

def z918 : W := mkw 0x0040b0ad980a6d20 0x080040b0ad980a6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z919 : W := mkw 0xa16c5b16df0e7d35 0x0fa16c5b16df0e7d 0xe1fc7f1fff0e3f77 0x3fe1fc7f1fff0e3f

def z920 : W := mkw 0xfdbbca3b00000000 0xd3fdbbca3b000000 0xffffff1f800000f6 0x0bffffff1f800000

def z921 : W := mkw 0x004411049b0e3800 0x04004411049b0e38 0x000000007f0e3801 0x24000000007f0e38

def z922 : W := mkw 0xfdf7688076ed8003 0x33fdf7688076ed80 0xfffff0007fffc0a1 0xcefffff0007fffc0

def z923 : W := mkw 0xfa007dc36dd0360c 0xa9fa007dc36dd036 0xfe007fe3fff03f7b 0xfdfe007fe3fff03f

def z924 : W := mkw 0x5cd71104ffefb817 0x145cd71104ffefb8 0x1e0380007ffff881 0xe41e0380007ffff8

def z925 : W := mkw 0xf7bbeefb00000000 0x43f7bbeefb000000 0xffffffff800000fe 0x0bffffffff800000

def z926 : W := mkw 0x5e93a4e920810420 0xf85e93a4e9208104 0x1e0380e000000088 0x001e0380e0000000

def z927 : W := mkw 0x5e93a4e920f1c72a 0x385e93a4e920f1c7 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z928 : W := mkw 0x061d877e8336db50 0x44061d877e8336db 0x3e3f8fff87ffffde 0xff3e3f8fff87ffff

def z929 : W := mkw 0xa1685a16dc0a2815 0x03a1685a16dc0a28 0xe1fc7f1ff80e3877 0x2fe1fc7f1ff80e38

def z930 : W := mkw 0xfd75000076ec8001 0x02fd75000076ec80 0xffff80007fffc081 0xceffff80007fffc0

def z931 : W := mkw 0xffbbeefb00000000 0xf3ffbbeefb000000 0xffffffff808fc0fe 0x8fffffffff808fc0

def z932 : W := mkw 0x50c2b0adb88b6d20 0x0850c2b0adb88b6d 0xffc3f0ffffffffef 0xffffc3f0ffffffff

def z933 : W := mkw 0x061d877803349200 0x40061d8778033492 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z934 : W := mkw 0x50c2902cb88b6900 0x0050c2902cb88b69 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z935 : W := mkw 0xf5f7000076ad8001 0x02f5f7000076ad80 0xffff80007fffc081 0xceffff80007fffc0

def z936 : W := mkw 0x0008021000000000 0x0000080210000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z937 : W := mkw 0xfdbbeabb00000000 0x13fdbbeabb000000 0xffffffff800000fe 0x0bffffffff800000

def z938 : W := mkw 0xfdf7480276ed8003 0x13fdf7480276ed80 0xfffff003ffffc0a3 0xcefffff003ffffc0

def z939 : W := mkw 0xffbbeefb20800400 0xfbffbbeefb208004 0xffffffff808007fe 0x9bffffffff808007

def z940 : W := mkw 0x0619877c01125b00 0x400619877c01125b 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z941 : W := mkw 0x5415000022a48000 0x005415000022a480 0xfe3f80007fffc081 0xcefe3f80007fffc0

def z942 : W := mkw 0xffbbeefb44000015 0xf3ffbbeefb440000 0xffffffff800000fe 0x0bffffffff800000

def z943 : W := mkw 0xffbbeefb20f1c342 0xf3ffbbeefb20f1c3 0xffffffff80f1c7fe 0xdbffffffff80f1c7

def z944 : W := mkw 0xffbb4e5200000000 0xf3ffbb4e52000000 0xffffff1f800000f6 0x0bffffff1f800000

def z945 : W := mkw 0x56d7b5edbbbfff60 0x4c56d7b5edbbbfff 0x1e0380e07fffff89 0xf41e0380e07fffff

def z946 : W := mkw 0xaa005d404d50320c 0x21aa005d404d5032 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z947 : W := mkw 0xaa005d406dd0360c 0x29aa005d406dd036 0x3e000fe07ff03f59 0xfd3e000fe07ff03f

def z948 : W := mkw 0x520035c06dd0360c 0x08520035c06dd036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z949 : W := mkw 0x00441104fffeff5d 0x0c00441104fffeff 0x000000007fffff01 0xf4000000007fffff

def z950 : W := mkw 0xa16c4b16570e1801 0x07a16c4b16570e18 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z951 : W := mkw 0xfa0015406dd0360c 0x08fa0015406dd036 0xfe000fe07ff03f59 0xfdfe000fe07ff03f

def z952 : W := mkw 0xadf70000566d8003 0x12adf70000566d80 0xefff80007f7fc081 0x4eefff80007f7fc0

def z953 : W := mkw 0xfa827dc16dd0360c 0xb9fa827dc16dd036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z954 : W := mkw 0x0208ffff09127f4c 0xed0208ffff09127f 0x00007fff80003f7e 0x3100007fff80003f

def z955 : W := mkw 0xffbbeefb00500208 0xf3ffbbeefb005002 0xffffffff807000fe 0x4bffffffff807000

def z956 : W := mkw 0x0208977c89127f60 0x4c0208977c89127f 0x00000ffc00003f5c 0x3100000ffc00003f

def z957 : W := mkw 0xfb207dc06dd0360c 0x2bfb207dc06dd036 0xfffc7fe07ff03f79 0xfffffc7fe07ff03f

def z958 : W := mkw 0xffbbeefb4440000c 0xf3ffbbeefb444000 0xffffffff800000fe 0x0bffffffff800000

def z959 : W := mkw 0xf9e27883fcc92437 0x1bf9e27883fcc924 0xc1c07003f8000023 0x00c1c07003f80000

def z960 : W := mkw 0x01284a1200000000 0x0301284a12000000 0x01fc7f1f80000076 0x0301fc7f1f800000

def z961 : W := mkw 0xffbbeefb20d14728 0xfbffbbeefb20d147 0xffffffff80f1c7fe 0xdbffffffff80f1c7

def z962 : W := mkw 0xa5f70000562d8003 0x12a5f70000562d80 0xffff80007fffc081 0xceffff80007fffc0

def z963 : W := mkw 0xffbbeefb00000000 0xf3ffbbeefb000000 0xc1ffffff800000fe 0x03c1ffffff800000

def z964 : W := mkw 0xffbbeefb20800000 0xf3ffbbeefb208000 0xfffffffff88000ff 0x8ffffffffff88000

def z965 : W := mkw 0xffbbeefb20f0c748 0xfbffbbeefb20f0c7 0xffffffff80f1c7fe 0xdbffffffff80f1c7

def z966 : W := mkw 0x0208977c89127b40 0x440208977c89127b 0x00007fff80003f7e 0x3100007fff80003f

def z967 : W := mkw 0xa3286ed200000000 0x23a3286ed2000000 0xe1fc7fff8000007e 0x0be1fc7fff800000

def z968 : W := mkw 0x020c877c03165b00 0x04020c877c03165b 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z969 : W := mkw 0xf9284a1200000000 0x03f9284a12000000 0xfffc7f1f80000076 0x0bfffc7f1f800000

def z970 : W := mkw 0xffbbeefb00000000 0xf3ffbbeefb000000 0xefffff1f800000b6 0x02efffff1f800000

def z971 : W := mkw 0x00441104ff8f3c35 0x0c00441104ff8f3c 0x000000007f0e3801 0x24000000007f0e38

def z972 : W := mkw 0xf80079806dc03404 0x09f80079806dc034 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z973 : W := mkw 0xf2007dc06d903604 0x09f2007dc06d9036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z974 : W := mkw 0xa16c5b16df6eb817 0x07a16c5b16df6eb8 0xe1fc7f1fff7e3877 0x6fe1fc7f1fff7e38

def z975 : W := mkw 0xffbbeefb20810420 0xfbffbbeefb208104 0xffffffff800000fe 0x0bffffffff800000

def z976 : W := mkw 0x00441104ffcf3817 0x0400441104ffcf38 0x000000007f0e3801 0x24000000007f0e38

def z977 : W := mkw 0x061d877f0336db40 0xc4061d877f0336db 0x3e3f8fff87ffffde 0xff3e3f8fff87ffff

def z978 : W := mkw 0xa739ce7a0030c340 0x43a739ce7a0030c3 0xffffffff80f1c7fe 0xdbffffffff80f1c7

def z979 : W := mkw 0x50c2a0ad308b4900 0x0050c2a0ad308b49 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z980 : W := mkw 0xa128eabb00000000 0x03a128eabb000000 0xe1fc7fff8000007e 0x0be1fc7fff800000

def z981 : W := mkw 0xadf7000076ed8003 0x12adf7000076ed80 0x2fff80007fffc081 0xc62fff80007fffc0

def z982 : W := mkw 0xaf3d4f5247749243 0xf7af3d4f52477492 0x2e3c0f0007700010 0x402e3c0f00077000

def z983 : W := mkw 0x50c6b1adff8f7d35 0x0c50c6b1adff8f7d 0x100380e07f8fff89 0xb4100380e07f8fff

def z984 : W := mkw 0x0200154029903600 0x0802001540299036 0x3e000fe07ff03f59 0xfd3e000fe07ff03f

def z985 : W := mkw 0xfa007dc029903600 0x29fa007dc0299036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z986 : W := mkw 0xf1aa6a9300000000 0x03f1aa6a93000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z987 : W := mkw 0x00441104df6eb817 0x0400441104df6eb8 0x000000007f7e3801 0x64000000007f7e38

def z988 : W := mkw 0x00441104ffffff63 0x0c00441104ffffff 0x000000007fffff01 0xf4000000007fffff

def z989 : W := mkw 0xfdf70001f6ed8023 0x12fdf70001f6ed80 0xffff8003ffffc083 0xceffff8003ffffc0

def z990 : W := mkw 0xa5394a1200000000 0x03a5394a12000000 0xffffff1f800000f6 0x0bffffff1f800000

def z991 : W := mkw 0x58c2b0adb8cb6d28 0x2858c2b0adb8cb6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z992 : W := mkw 0xfbaa6ed300000000 0xb3fbaa6ed3000000 0xfffc7fff8000007e 0x0bfffc7fff800000

def z993 : W := mkw 0x00481214980a2800 0x0000481214980a28 0xe1fc7f1ff80e3877 0x2fe1fc7f1ff80e38

def z994 : W := mkw 0xa16c5b16df0e7915 0x07a16c5b16df0e79 0xe1fc7f1fff8fff77 0xbfe1fc7f1fff8fff

def z995 : W := mkw 0xfdbb4a1220e18002 0x13fdbb4a1220e180 0xffffff1f80f1c0f6 0xcbffffff1f80f1c0

def z996 : W := mkw 0xa96c5b16df4e381d 0x27a96c5b16df4e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z997 : W := mkw 0xa575000076ed8003 0x02a575000076ed80 0xffff80007fffc081 0xceffff80007fffc0

def z998 : W := mkw 0xffbbeefb00608002 0xf3ffbbeefb006080 0xffffffff807000fe 0x4bffffffff807000

def z999 : W := mkw 0x061585680334d340 0x40061585680334d3 0x3e3f8fe007ffffd8 0xff3e3f8fe007ffff

def z1000 : W := mkw 0x061d867c0226c900 0x40061d867c0226c9 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z1001 : W := mkw 0x5e93a4e920810000 0xf05e93a4e9208100 0x1e0380e00081c088 0x801e0380e00081c0

def z1002 : W := mkw 0x5e93a4e920d14728 0xf85e93a4e920d147 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z1003 : W := mkw 0xfb207dc26dd0361d 0x2bfb207dc26dd036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z1004 : W := mkw 0x0208977c09127f4c 0x4c0208977c09127f 0x00000ffc00003f5c 0x3100000ffc00003f

def z1005 : W := mkw 0x00441104df0e7d35 0x0c00441104df0e7d 0x000000007f0e3f01 0x34000000007f0e3f

def z1006 : W := mkw 0xf9e27882fcc9241f 0x3bf9e27882fcc924 0xc1c07003f8000023 0x00c1c07003f80000

def z1007 : W := mkw 0x00441104df2fb817 0x0400441104df2fb8 0x000000007f0ff801 0x24000000007f0ff8

def z1008 : W := mkw 0x5a007dc06dd0360c 0x295a007dc06dd036 0x1e007fe07ff03f79 0xf51e007fe07ff03f

def z1009 : W := mkw 0x04550000122c8000 0x0004550000122c80 0xffff80007fffc081 0xceffff80007fffc0

def z1010 : W := mkw 0x52007dc02990360c 0x2952007dc0299036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z1011 : W := mkw 0xffbbeefb00004520 0xfbffbbeefb000045 0xffffffff800007fe 0x1bffffffff800007

def z1012 : W := mkw 0xa16c5b16df1e3e1d 0x0fa16c5b16df1e3e 0xe1fc7f1fff0e3f77 0x3fe1fc7f1fff0e3f

def z1013 : W := mkw 0xfdbbeabb00000000 0xf3fdbbeabb000000 0xe1ffff1f800000f6 0x0be1ffff1f800000

def z1014 : W := mkw 0x0415000066e48000 0x000415000066e480 0x3e3f80007fffc081 0xce3e3f80007fffc0

def z1015 : W := mkw 0xa1645906df0e3815 0x07a1645906df0e38 0x000000007f0e3801 0x24000000007f0e38

def z1016 : W := mkw 0x00441104df5e3a1d 0x0400441104df5e3a 0x000000007f7e3801 0x64000000007f7e38

def z1017 : W := mkw 0xfdf7480276ed8017 0x13fdf7480276ed80 0xffff80007fffc081 0xceffff80007fffc0

def z1018 : W := mkw 0x00441104df2eb815 0x0400441104df2eb8 0x000000007ffff801 0xe4000000007ffff8

def z1019 : W := mkw 0xa0441104df0e3815 0x04a0441104df0e38 0xe00000007f0e3801 0x2ce00000007f0e38

def z1020 : W := mkw 0xf9284a1264c00000 0x03f9284a1264c000 0xfffc7f1ffff00077 0xcffffc7f1ffff000

def z1021 : W := mkw 0xa5bb4a1200000000 0x13a5bb4a12000000 0xe1ffff1f800000f6 0x0be1ffff1f800000

def z1022 : W := mkw 0x5082b0ad28826d00 0x085082b0ad28826d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z1023 : W := mkw 0xffbbeefb00100608 0xfbffbbeefb001006 0xffffffff800007fe 0x1bffffffff800007

def z1024 : W := mkw 0x00441104df3eba55 0x0400441104df3eba 0x000000007f7e3801 0x64000000007f7e38

def z1025 : W := mkw 0xffbbce7a00000000 0x53ffbbce7a000000 0xffffffff800000fe 0x0bffffffff800000

def z1026 : W := mkw 0x041d833c0326d900 0x04041d833c0326d9 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z1027 : W := mkw 0xaf3d4f5247749257 0x57af3d4f52477492 0x2e3c0f0007700010 0x402e3c0f00077000

def z1028 : W := mkw 0xa16c5b16df2ef955 0x07a16c5b16df2ef9 0xe1fc7f1fff0ff877 0x2fe1fc7f1fff0ff8

def z1029 : W := mkw 0x0615856c0336db00 0x000615856c0336db 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z1030 : W := mkw 0x58c2b0adb88b6d20 0xb858c2b0adb88b6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z1031 : W := mkw 0xa16c5b16df1e7b55 0x07a16c5b16df1e7b 0xe1fc7f1fff0e3f77 0x3fe1fc7f1fff0e3f

def z1032 : W := mkw 0x5e93a4e920800400 0xf85e93a4e9208004 0x1e0380e000800788 0x901e0380e0008007

def z1033 : W := mkw 0xf5bbeabb00000000 0xd3f5bbeabb000000 0xf1ffffff800000fe 0x0bf1ffffff800000

def z1034 : W := mkw 0x00441104ffffff6c 0x0c00441104ffffff 0x000000007fffff01 0xf4000000007fffff

def z1035 : W := mkw 0xffbb6ed200000000 0x33ffbb6ed2000000 0xffffffff800000fe 0x0bffffffff800000

def z1036 : W := mkw 0x58c2b0adb8cb6d20 0x0858c2b0adb8cb6d 0xdfc3f0fff8ffffef 0xffdfc3f0fff8ffff

def z1037 : W := mkw 0xfdf70000562c8001 0x12fdf70000562c80 0xffff80007fffc081 0xceffff80007fffc0

def z1038 : W := mkw 0x5cd7000032ed8002 0x105cd7000032ed80 0xffff80007fffc081 0xceffff80007fffc0

def z1039 : W := mkw 0xfdf3000074c90000 0x12fdf3000074c900 0xffff80007fffc081 0xceffff80007fffc0

def z1040 : W := mkw 0x004411049b0e3815 0x04004411049b0e38 0x00000000000e3800 0x2000000000000e38

def z1041 : W := mkw 0xa16c4a16d60e0811 0x07a16c4a16d60e08 0xe1fc7f1fff0e0077 0x0fe1fc7f1fff0e00

def z1042 : W := mkw 0xf9e27883fcc9243d 0x2bf9e27883fcc924 0xc1c07003f8000023 0x00c1c07003f80000

def z1043 : W := mkw 0xfdf7208076ed8403 0x1afdf7208076ed84 0xffff80e07fffc789 0xdeffff80e07fffc7

def z1044 : W := mkw 0xffbbeefb20810000 0xf3ffbbeefb208100 0xffffffff8081c0fe 0x8bffffffff8081c0

def z1045 : W := mkw 0xfa006dc065d01200 0x21fa006dc065d012 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z1046 : W := mkw 0xa16c5a16de0e2801 0x03a16c5a16de0e28 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z1047 : W := mkw 0xa16c5b12df0c3015 0x07a16c5b12df0c30 0xe1fc7f1fff000077 0x0be1fc7f1fff0000

def z1048 : W := mkw 0xaa007dc04d50360c 0x29aa007dc04d5036 0xee007fe07f703f79 0x7dee007fe07f703f

def z1049 : W := mkw 0xa16c5b16df0e3815 0x07a16c5b16df0e38 0xc1fc7f1ff80e3877 0x23c1fc7f1ff80e38

def z1050 : W := mkw 0xfa007cc06cc02400 0x29fa007cc06cc024 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z1051 : W := mkw 0xaf39ce7a00000000 0xf3af39ce7a000000 0xffffffff800000fe 0x0bffffffff800000

def z1052 : W := mkw 0xf9e27881fcc9242f 0x3bf9e27881fcc924 0xc1c07003f8000023 0x00c1c07003f80000

def z1053 : W := mkw 0xa1286a9300000000 0xa3a1286a93000000 0xe1fc7f1f80000076 0x0be1fc7f1f800000

def z1054 : W := mkw 0x00441104ffffbe1f 0x0c00441104ffffbe 0x000000007fffff01 0xf4000000007fffff

def z1055 : W := mkw 0xfdf7208176ed8003 0xb2fdf7208176ed80 0xffff80007fffc081 0xceffff80007fffc0

def z1056 : W := mkw 0xa2007dc04d10360c 0x29a2007dc04d1036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z1057 : W := mkw 0xffbbeefb00104340 0xf3ffbbeefb001043 0xffffffff800007fe 0x1bffffffff800007

def z1058 : W := mkw 0x0455000032ad8000 0x000455000032ad80 0x3e3f80007fffc081 0xce3e3f80007fffc0

def z1059 : W := mkw 0xfdf7000032ad8000 0x12fdf7000032ad80 0xffff80007fffc081 0xceffff80007fffc0

def z1060 : W := mkw 0x00441104df1e7b55 0x0400441104df1e7b 0x000000007f0e3f01 0x34000000007f0e3f

def z1061 : W := mkw 0x05ff823d922fc963 0x5605ff823d922fc9 0x01ff801f800fc086 0x0201ff801f800fc0

def z1062 : W := mkw 0x061d075003349240 0x44061d0750033492 0x3e3f8fe007ffffd8 0xff3e3f8fe007ffff

def z1063 : W := mkw 0x04df823c122fc940 0x4404df823c122fc9 0x01ff801c000fc084 0x0201ff801c000fc0

def z1064 : W := mkw 0xfb207dc26dd0360c 0xbbfb207dc26dd036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z1065 : W := mkw 0xfc97000066e58002 0x10fc97000066e580 0xfe3f80007fffc081 0xcefe3f80007fffc0

def z1066 : W := mkw 0x0328eefb00000000 0xe30328eefb000000 0x01fc7fff8000007e 0x0301fc7fff800000

def z1067 : W := mkw 0xffbbeefb64d00608 0xfbffbbeefb64d006 0xfffffffffff007ff 0xdffffffffffff007

def z1068 : W := mkw 0xffbbeefb44400003 0xf3ffbbeefb444000 0xffffffff800000fe 0x0bffffffff800000

def z1069 : W := mkw 0x02007dc06dd0360c 0x2902007dc06dd036 0x3e007fe07ff03f79 0xfd3e007fe07ff03f

def z1070 : W := mkw 0xfdf7000376ed8003 0x92fdf7000376ed80 0xffff8003ffffc083 0xceffff8003ffffc0

def z1071 : W := mkw 0xa1285a124c002004 0x03a1285a124c0020 0xe1fc7f1ff8000077 0x0be1fc7f1ff80000

def z1072 : W := mkw 0x00441104ff8e3c15 0x0c00441104ff8e3c 0x000000007f8e3f01 0xb4000000007f8e3f

def z1073 : W := mkw 0xa7bbeefb00000000 0xf3a7bbeefb000000 0xe1ffffff800000fe 0x0be1ffffff800000

def z1074 : W := mkw 0x57bba6fb00000000 0xd257bba6fb000000 0xffffffff800000fe 0x0bffffffff800000

def z1075 : W := mkw 0xffb3ece900000000 0x33ffb3ece9000000 0xffffffff800000fe 0x0bffffffff800000

def z1076 : W := mkw 0xa96c5b16df4e3815 0x07a96c5b16df4e38 0xeffc7f1fff7e3877 0x6feffc7f1fff7e38

def z1077 : W := mkw 0xaa007dc06dd0360c 0x29aa007dc06dd036 0x2e007fe07ff03f79 0xf52e007fe07ff03f

def z1078 : W := mkw 0xfa004d4065d0120c 0x21fa004d4065d012 0xfe000fe07ff03f59 0xfdfe000fe07ff03f

def z1079 : W := mkw 0x5a0035c029d03608 0x285a0035c029d036 0xfe007fe07ff03f79 0xfdfe007fe07ff03f

def z1080 : W := mkw 0xfd35000066e48003 0x12fd35000066e480 0xfe3f80007fffc081 0xcefe3f80007fffc0

def z1081 : W := mkw 0xa16c5b16df2fb817 0x07a16c5b16df2fb8 0xe1fc7f1fff0ff877 0x2fe1fc7f1fff0ff8

def z1082 : W := mkw 0xa04c5b14df0e3804 0x05a04c5b14df0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z1083 : W := mkw 0x00441104ffce3815 0x0400441104ffce38 0x000000007ffe3801 0xe4000000007ffe38

def z1084 : W := mkw 0x00441104bb8f7d20 0x0c00441104bb8f7d 0x000000007f8fff01 0xb4000000007f8fff

def z1085 : W := mkw 0xa12c5b124f043015 0x07a12c5b124f0430 0xe1fc7f1fff003877 0x2fe1fc7f1fff0038

def z1086 : W := mkw 0x00441104ffdf7f3d 0x0c00441104ffdf7f 0x000000007fffff01 0xf4000000007fffff

def z1087 : W := mkw 0xffbbeefb00004100 0xf3ffbbeefb000041 0xffffffff8081c7fe 0x9bffffffff8081c7

def z1088 : W := mkw 0xa16c5b16df0e3815 0x07a16c5b16df0e38 0xe1fc7f1fff003877 0x21e1fc7f1fff0038

def z1089 : W := mkw 0xa3284e5200000000 0x03a3284e52000000 0xfffc7fff8000007e 0x0bfffc7fff800000

def z1090 : W := mkw 0x00441104ffce3c1d 0x0c00441104ffce3c 0x000000007f0e3801 0x24000000007f0e38

def z1091 : W := mkw 0xffbbeefb00100200 0xf3ffbbeefb001002 0xffffffff80f007fe 0xdbffffffff80f007

def z1092 : W := mkw 0x5040b0acb88a6d00 0x085040b0acb88a6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z1093 : W := mkw 0xab284e5200000000 0x23ab284e52000000 0xeffc7f1f80000076 0x0beffc7f1f800000

def z1094 : W := mkw 0xfdf7480276ed8003 0xb3fdf7480276ed80 0xffff80007fffc081 0xceffff80007fffc0

def z1095 : W := mkw 0xa16c5b16df2eb815 0x07a16c5b16df2eb8 0xe1fc7f1ffffff877 0xefe1fc7f1ffffff8

def z1096 : W := mkw 0x05ff823f922fc933 0x1605ff823f922fc9 0x01ff801f800fc086 0x0201ff801f800fc0

def z1097 : W := mkw 0x05ff823f922fc923 0xd205ff823f922fc9 0x01ff801f800fc086 0x0201ff801f800fc0

def z1098 : W := mkw 0x061d075403369a00 0x04061d075403369a 0x3e3f8ffc07ffffdc 0xff3e3f8ffc07ffff

def z1099 : W := mkw 0x50c23084b88b2c00 0x0850c23084b88b2c 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z1100 : W := mkw 0x016c13169b0e3811 0x06016c13169b0e38 0xe1fc7f1fff0e3877 0x2fe1fc7f1fff0e38

def z1101 : W := mkw 0xffbba6f900000000 0x52ffbba6f9000000 0xffffffff800000fe 0x0bffffffff800000

def z1102 : W := mkw 0xfb28eefb00000000 0xe3fb28eefb000000 0xfffc7fff8000007e 0x0bfffc7fff800000

def z1103 : W := mkw 0x5e93a4e920e1c522 0xf85e93a4e920e1c5 0x1e0380e000f1c788 0xd01e0380e000f1c7

def z1104 : W := mkw 0xa16c5b16df1e3a15 0x07a16c5b16df1e3a 0xe1fc7f1ffffe3f77 0xffe1fc7f1ffffe3f

def z1105 : W := mkw 0xfdf70002f6ed8013 0x12fdf70002f6ed80 0xffff8003ffffc083 0xceffff8003ffffc0

def z1106 : W := mkw 0xfdf7208076ed840b 0x3afdf7208076ed84 0xffff80007fffc081 0xceffff80007fffc0

def z1107 : W := mkw 0x58c2b0adb8cb6d22 0x1858c2b0adb8cb6d 0xd1c3f0fff88fffef 0xbfd1c3f0fff88fff

def z1108 : W := mkw 0xfc55000076ed8003 0x00fc55000076ed80 0xfe3f80007fffc081 0xcefe3f80007fffc0

def z1109 : W := mkw 0xa16c4b12570c1015 0x07a16c4b12570c10 0xe1fc7f1fff0e0077 0x0fe1fc7f1fff0e00

def z1110 : W := mkw 0xfbaaeefb00000000 0x23fbaaeefb000000 0xffffffff800000fe 0x0bffffffff800000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z4,z7,z6]),(0,[z8,z0,z1,z2,z3,z4,z6]),(1,[z9,z0,z1,z2,z3,z4]),(0,[z10,z0,z1,z2,z3,z4,z6])],[(0,[z11,z12,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z13,z4,z6]),(0,[z1,z2,z14,z15,z3,z4,z6]),(0,[z16,z0,z1,z2,z17,z3,z6]),(0,[z18,z0,z1,z2,z3,z4,z6]),(0,[z19,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z20,z3,z4,z6])],[(0,[z21,z0,z22,z2,z3,z4,z6]),(0,[z23,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z24,z2,z3,z4,z6]),(0,[z25,z0,z1,z26,z3,z4,z6])],[(1,[z27,z0,z1,z2,z4,z6])],[(0,[z28,z0,z1,z2,z29,z3,z6]),(0,[z30,z0,z1,z2,z3,z4,z6])],[(0,[z31,z0,z32,z1,z2,z4,z6]),(0,[z0,z1,z33,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z34,z4,z6]),(0,[z0,z1,z35,z2,z3,z4,z6])],[(0,[z0,z1,z36,z37,z2,z3,z4]),(0,[z38,z0,z1,z39,z3,z4,z6]),(0,[z0,z1,z2,z40,z3,z4,z6]),(0,[z0,z41,z1,z2,z3,z4,z6])],[(0,[z42,z43,z0,z1,z2,z3,z4]),(0,[z0,z44,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z45,z4,z6]),(0,[z0,z1,z46,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z47,z4,z6])]],
   [[(0,[z0,z1,z2,z48,z3,z4,z6]),(0,[z0,z1,z2,z49,z3,z4,z6])],[(0,[z43,z0,z1,z2,z15,z3,z4]),(0,[z0,z1,z2,z50,z3,z4,z6]),(0,[z0,z1,z2,z51,z3,z4,z6]),(0,[z0,z1,z52,z2,z3,z4,z6])],[(0,[z0,z1,z53,z2,z3,z4,z6]),(0,[z54,z0,z32,z1,z2,z4,z6]),(0,[z43,z0,z1,z2,z14,z3,z4]),(0,[z0,z1,z26,z55,z3,z4,z6]),(0,[z0,z1,z56,z3,z4,z6,z57])],[(0,[z31,z58,z0,z1,z2,z4,z6]),(0,[z0,z1,z59,z2,z3,z4,z6])],[(0,[z0,z1,z60,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z61,z4,z6]),(0,[z62,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z63,z3,z4,z6]),(0,[z0,z1,z2,z64,z3,z4,z6]),(0,[z0,z22,z2,z3,z4,z6,z65]),(0,[z0,z1,z35,z2,z3,z4,z66]),(0,[z0,z1,z2,z67,z3,z4,z6])],[(0,[z0,z1,z2,z68,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z69,z6]),(0,[z43,z0,z1,z2,z3,z4,z65]),(0,[z0,z1,z35,z2,z3,z4,z70])],[(0,[z0,z1,z2,z3,z4,z6,z71]),(0,[z0,z1,z2,z3,z72,z4,z6]),(0,[z0,z1,z73,z2,z3,z4,z6])],[(0,[z0,z1,z74,z2,z3,z4,z6]),(0,[z75,z0,z1,z2,z3,z4,z6]),(0,[z76,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z2,z3,z4]),(0,[z0,z1,z77,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z78]),(0,[z0,z79,z1,z2,z3,z4,z6]),(0,[z54,z58,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z80,z3,z4,z6]),(1,[z81,z0,z1,z2,z3,z4]),(0,[z82,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z83,z68,z3,z6]),(0,[z0,z1,z84,z2,z3,z4,z6]),(1,[z0,z1,z85,z3,z4,z6]),(1,[z11,z0,z1,z35,z3,z4]),(0,[z86,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z87]),(0,[z0,z1,z88,z2,z3,z4,z6]),(0,[z0,z1,z2,z89,z3,z4,z6]),(0,[z0,z1,z2,z3,z90,z4,z6]),(0,[z0,z1,z55,z3,z4,z6,z66])],[(0,[z81,z0,z1,z2,z51,z3,z4])],[(0,[z43,z91,z0,z1,z2,z3,z4]),(0,[z0,z92,z1,z2,z3,z4,z6]),(0,[z93,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z94,z4,z6])],[(0,[z0,z1,z2,z95,z3,z4,z6]),(0,[z11,z0,z1,z35,z2,z3,z4]),(0,[z96,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z97,z6])],[(1,[z98,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z99]),(0,[z0,z1,z100,z2,z3,z4,z6]),(0,[z101,z0,z1,z2,z3,z4,z6]),(0,[z102,z1,z2,z3,z4,z6,z103])],[(0,[z104,z0,z105,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z106]),(0,[z25,z0,z1,z2,z3,z107,z6])],[(0,[z0,z1,z2,z3,z4,z108,z6]),(0,[z0,z1,z2,z3,z4,z6,z109]),(0,[z12,z0,z1,z35,z2,z3,z4])]],
   [[(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z110,z111,z0,z1,z2,z3,z6]),(0,[z0,z1,z112,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z113]),(0,[z114,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z115,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z116]),(0,[z0,z117,z1,z2,z3,z4,z6]),(0,[z0,z1,z26,z2,z3,z4,z118]),(0,[z0,z1,z119,z35,z2,z3,z4])],[(0,[z0,z1,z2,z120,z3,z4,z6]),(1,[z0,z1,z2,z3,z121,z6]),(0,[z122,z0,z1,z2,z3,z4,z6]),(0,[z123,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z124])],[(0,[z0,z1,z125,z2,z3,z4,z6]),(0,[z111,z0,z126,z1,z2,z3,z6]),(0,[z127,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z128,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z129,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z130,z6]),(0,[z0,z131,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z45,z6]),(0,[z43,z132,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z133,z3,z4,z6]),(0,[z1,z2,z15,z3,z4,z6,z134]),(0,[z0,z135,z1,z2,z3,z4,z6]),(0,[z136,z43,z0,z1,z2,z3,z4]),(1,[z110,z137,z0,z1,z2,z3])],[(0,[z0,z1,z2,z3,z4,z138,z6]),(0,[z0,z1,z2,z139,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z140,z6]),(0,[z137,z0,z1,z2,z3,z4,z6]),(0,[z141,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z142,z3,z4,z6]),(0,[z43,z0,z1,z2,z143,z3,z4]),(0,[z137,z132,z0,z1,z2,z3,z4])]],
   [[(0,[z11,z0,z1,z35,z3,z4,z6]),(0,[z0,z144,z1,z105,z3,z4,z6]),(0,[z43,z96,z0,z1,z2,z3,z4]),(0,[z0,z1,z35,z35,z2,z3,z4]),(0,[z0,z1,z145,z2,z3,z4,z6]),(0,[z0,z146,z1,z2,z3,z4,z6]),(0,[z147,z0,z1,z2,z3,z4,z6])],[(0,[z148,z111,z0,z1,z2,z3,z6]),(0,[z0,z1,z35,z2,z3,z4,z103]),(0,[z0,z1,z2,z149,z3,z4,z6]),(0,[z150,z0,z1,z2,z3,z4,z6])],[(0,[z151,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z152,z2,z3,z4,z6]),(0,[z0,z1,z153,z2,z3,z4,z6]),(0,[z0,z1,z2,z154,z3,z4,z6]),(0,[z0,z1,z2,z155,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z66]),(0,[z0,z1,z156,z2,z3,z4,z6])],[(0,[z1,z39,z2,z68,z3,z4,z6]),(0,[z0,z1,z2,z157,z4,z6,z134]),(0,[z0,z1,z2,z3,z4,z6,z158]),(0,[z159,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z160,z6]),(0,[z0,z161,z1,z2,z3,z4,z6])],[(0,[z162,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z163,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z164,z6]),(0,[z0,z1,z2,z3,z4,z6,z165])],[(0,[z0,z1,z166,z2,z3,z4,z6]),(0,[z167,z0,z1,z2,z3,z4,z6])],[(0,[z0,z168,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z169]),(0,[z0,z1,z2,z3,z4,z170,z6]),(0,[z137,z0,z1,z2,z3,z4,z57])],[(0,[z0,z1,z171,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z172]),(0,[z173,z0,z1,z2,z3,z4,z6]),(0,[z62,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z2,z174,z3,z4,z6])]],
   [[(1,[z11,z0,z51,z3,z4,z6]),(0,[z0,z1,z2,z175,z3,z4,z6])],[(0,[z176,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z83,z3,z4,z6]),(0,[z0,z1,z177,z2,z3,z4,z6]),(0,[z178,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z179,z2,z3,z4,z6])],[(1,[z0,z1,z2,z180,z3,z4]),(0,[z0,z126,z2,z3,z4,z69,z6]),(0,[z0,z1,z2,z181,z3,z4,z6]),(0,[z0,z1,z2,z182,z3,z4,z6])],[(0,[z0,z1,z183,z37,z2,z4,z6]),(0,[z184,z0,z1,z2,z3,z4,z6]),(0,[z185,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z186,z4,z6,z57])],[(0,[z0,z1,z2,z187,z3,z4,z6]),(0,[z0,z1,z35,z2,z188,z3,z4]),(0,[z0,z1,z2,z3,z189,z4,z6]),(0,[z43,z137,z0,z1,z2,z3,z4])],[(0,[z31,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z35,z2,z3,z190,z4]),(1,[z0,z1,z2,z3,z90,z4])],[(0,[z0,z1,z2,z3,z4,z6,z191]),(0,[z0,z1,z2,z3,z4,z192,z6]),(0,[z11,z0,z2,z51,z3,z4,z6]),(0,[z193,z0,z1,z2,z3,z4,z6]),(0,[z194,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z195,z2,z175,z3,z4]),(0,[z196,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z2,z3,z197,z4,z6])],[(0,[z0,z1,z2,z198,z3,z4,z6]),(0,[z0,z1,z199,z2,z3,z4,z6]),(0,[z0,z32,z2,z3,z190,z4,z6]),(0,[z0,z1,z35,z2,z3,z4,z69]),(0,[z0,z1,z200,z3,z4,z107,z6]),(0,[z0,z1,z2,z201,z3,z4,z6]),(0,[z0,z202,z1,z2,z3,z4,z6])]],
   [[(0,[z203,z91,z1,z2,z3,z4,z6]),(0,[z11,z0,z1,z51,z3,z4,z6]),(0,[z194,z0,z1,z2,z204,z4,z6]),(0,[z101,z0,z1,z35,z2,z3,z4])],[(1,[z54,z1,z2,z14,z4,z6]),(0,[z111,z0,z1,z2,z29,z3,z6])],[(0,[z54,z0,z1,z2,z3,z4,z6]),(0,[z205,z0,z1,z2,z3,z4,z6]),(0,[z206,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z207,z2,z3,z4,z6]),(0,[z43,z0,z1,z195,z2,z3,z4]),(0,[z0,z1,z35,z2,z186,z3,z4])],[(1,[z208,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z180,z3,z4,z6]),(0,[z0,z1,z2,z209,z3,z4,z6]),(0,[z0,z210,z1,z2,z3,z4,z6]),(0,[z0,z1,z56,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z211]),(0,[z194,z0,z1,z2,z190,z4,z6]),(0,[z212,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z50,z3,z4,z6]),(0,[z203,z0,z1,z2,z17,z3,z4]),(0,[z213,z0,z1,z2,z3,z4,z6]),(0,[z123,z0,z1,z35,z2,z3,z4])],[(0,[z38,z1,z2,z68,z3,z4,z6]),(0,[z194,z0,z2,z204,z3,z4,z6]),(0,[z0,z1,z2,z188,z3,z4,z6]),(0,[z214,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z35,z2,z3,z4])],[(0,[z12,z0,z1,z68,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z103]),(0,[z110,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z31,z111,z1,z2,z3,z4,z6]),(0,[z215,z0,z1,z2,z17,z4,z6]),(0,[z216,z0,z1,z35,z2,z3,z4]),(0,[z217,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z218,z6])],[(0,[z219,z0,z1,z2,z3,z4,z6]),(0,[z137,z0,z1,z35,z2,z3,z4]),(0,[z132,z0,z1,z2,z4,z6,z57])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(0,[z220,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z221,z6]),(0,[z0,z1,z2,z222,z3,z4,z6]),(0,[z223,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z224,z2,z3,z4,z6])],[(0,[z38,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z55,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z225])],[(0,[z226,z0,z1,z2,z3,z4,z6]),(1,[z227,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z228,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z4,z6]),(0,[z11,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z229,z4,z6]),(0,[z230,z0,z1,z2,z3,z4,z6])],[(0,[z0,z105,z2,z51,z3,z4,z6]),(0,[z0,z1,z2,z231,z3,z4,z6]),(0,[z0,z1,z2,z232,z3,z4,z6]),(0,[z233,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z234,z4,z6]),(0,[z0,z1,z235,z2,z3,z4,z6])],[(1,[z236,z0,z1,z3,z4,z6]),(0,[z237,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z35,z2,z3,z4,z134]),(0,[z0,z1,z238,z2,z3,z4,z6]),(0,[z0,z1,z239,z2,z34,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z240])],[(0,[z0,z1,z183,z2,z3,z4,z6]),(0,[z12,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z241,z3,z4,z6]),(0,[z91,z0,z22,z1,z2,z3,z4]),(0,[z0,z1,z2,z242,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z57,z70])]],
   [[(0,[z0,z1,z35,z68,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z243]),(0,[z244,z0,z1,z2,z3,z4,z6]),(0,[z0,z245,z1,z2,z3,z4,z6]),(0,[z148,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z200,z3,z107,z6]),(0,[z0,z1,z2,z246,z3,z4,z6]),(0,[z247,z0,z1,z35,z2,z3,z4])],[(1,[z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z248,z4,z6]),(0,[z96,z54,z0,z1,z2,z4,z6]),(0,[z249,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z119,z2,z3,z4,z6])],[(0,[z0,z250,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z188,z3,z4]),(0,[z0,z1,z251,z2,z3,z4,z6]),(0,[z0,z1,z35,z2,z3,z4,z107]),(0,[z43,z0,z1,z35,z3,z4,z6]),(0,[z0,z1,z2,z252,z3,z4,z6])],[(0,[z31,z0,z1,z2,z4,z192,z6]),(0,[z0,z1,z2,z253,z3,z4,z6]),(0,[z0,z1,z2,z3,z254,z4,z6]),(0,[z43,z0,z1,z2,z3,z190,z4]),(0,[z0,z1,z2,z255,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z256]),(0,[z0,z1,z177,z35,z2,z3,z4]),(0,[z0,z1,z2,z257,z3,z4,z6]),(0,[z0,z258,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z259,z4,z6])],[(0,[z260,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z69])],[(0,[z0,z1,z2,z261,z3,z4,z6]),(0,[z0,z1,z262,z2,z3,z4,z6]),(0,[z31,z0,z1,z2,z14,z4,z6])],[(0,[z263,z0,z1,z2,z3,z4,z6]),(0,[z264,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z265,z2,z3,z4,z6])]],
   [[(0,[z266,z0,z1,z2,z68,z4,z6]),(0,[z31,z0,z1,z35,z2,z3,z4]),(0,[z54,z0,z1,z2,z4,z192,z6]),(0,[z267,z0,z1,z2,z3,z4,z6]),(0,[z268,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z186,z3,z4]),(0,[z110,z137,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z269,z6]),(1,[z31,z1,z2,z4,z192,z6]),(0,[z111,z1,z2,z14,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z270]),(0,[z194,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z2,z3,z271,z4,z6]),(1,[z96,z0,z1,z195,z4,z6]),(0,[z0,z1,z272,z3,z4,z6,z70])],[(0,[z236,z0,z1,z37,z3,z4,z6]),(0,[z273,z0,z1,z2,z3,z4,z6]),(0,[z208,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z274,z3,z4,z6])],[(0,[z0,z1,z275,z2,z3,z4,z6]),(0,[z54,z0,z1,z2,z14,z4,z6]),(0,[z0,z1,z2,z3,z276,z4,z6])],[(0,[z0,z126,z1,z2,z3,z69,z6]),(0,[z0,z1,z277,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z278])],[(0,[z54,z0,z1,z35,z2,z3,z4]),(0,[z28,z0,z1,z2,z3,z6,z70]),(1,[z0,z1,z2,z279,z3,z4]),(0,[z0,z1,z2,z3,z4,z280,z6]),(0,[z0,z22,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z281,z4,z6])],[],[(0,[z203,z0,z1,z85,z3,z4,z6]),(0,[z0,z1,z2,z3,z282,z4,z6]),(0,[z21,z0,z2,z255,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z283,z3,z4,z6]),(0,[z284,z0,z1,z2,z3,z4,z6]),(0,[z285,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z35,z2,z3,z4,z57]),(0,[z58,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z286]),(0,[z0,z287,z1,z2,z29,z3,z4])],[(0,[z288,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z289,z2,z3,z4,z6]),(0,[z110,z0,z1,z35,z2,z3,z4])],[(0,[z162,z0,z1,z37,z2,z4,z6]),(0,[z43,z0,z168,z1,z2,z3,z4]),(0,[z0,z290,z1,z2,z3,z4,z6]),(0,[z0,z1,z291,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z107,z6]),(0,[z0,z1,z2,z3,z4,z6,z292])],[(0,[z0,z1,z293,z2,z3,z4,z6]),(0,[z43,z31,z0,z1,z2,z3,z4]),(0,[z43,z0,z1,z2,z3,z4,z134]),(0,[z294,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z295,z2,z3,z4,z6]),(0,[z0,z1,z2,z296,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z118]),(0,[z0,z1,z2,z297,z3,z4,z6]),(0,[z43,z0,z298,z1,z2,z3,z4]),(0,[z0,z1,z299,z2,z3,z4,z6])],[(0,[z11,z104,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z300,z3,z4,z6]),(0,[z301,z0,z1,z2,z3,z4,z6]),(0,[z0,z302,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z303]),(0,[z0,z1,z2,z29,z3,z4,z124]),(0,[z0,z1,z304,z2,z3,z4,z6])],[(0,[z0,z1,z2,z305,z68,z3,z4]),(1,[z12,z1,z39,z3,z4,z6]),(0,[z25,z111,z0,z1,z2,z3,z6]),(0,[z11,z43,z0,z1,z2,z3,z4]),(0,[z0,z1,z55,z35,z2,z3,z4]),(0,[z196,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z306,z70])],[(0,[z0,z1,z2,z3,z4,z6,z307]),(0,[z308,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z195,z2,z3,z4,z309]),(0,[z0,z1,z35,z200,z2,z3,z4]),(0,[z43,z310,z0,z1,z2,z3,z4]),(0,[z196,z132,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z311,z4,z6])]],
   [[(0,[z215,z0,z1,z2,z3,z4,z6]),(0,[z0,z144,z1,z55,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z107]),(0,[z0,z1,z312,z2,z3,z4,z6])],[(0,[z28,z0,z1,z2,z15,z3,z6]),(0,[z0,z313,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z26,z2,z3,z4]),(0,[z0,z1,z238,z35,z2,z3,z4]),(0,[z0,z1,z314,z2,z3,z4,z6])],[(0,[z42,z11,z0,z2,z3,z4,z6]),(0,[z315,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z316,z2,z3,z4,z6]),(0,[z0,z1,z317,z2,z3,z4,z6]),(0,[z0,z1,z2,z318,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z319])],[(0,[z0,z1,z2,z320,z3,z4,z6]),(0,[z38,z0,z1,z68,z3,z4,z6]),(0,[z196,z54,z0,z1,z2,z4,z6]),(0,[z321,z0,z1,z2,z3,z4,z6]),(0,[z148,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z322,z2,z3,z4,z6])],[(0,[z38,z11,z0,z1,z3,z4,z6]),(0,[z227,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z323,z4,z6]),(0,[z96,z31,z0,z1,z2,z4,z6]),(0,[z324,z0,z1,z2,z3,z4,z6]),(0,[z11,z0,z144,z2,z3,z4,z6]),(0,[z0,z1,z2,z325,z3,z4,z6]),(1,[z0,z1,z35,z2,z3,z4]),(0,[z326,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z85,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z327,z6]),(0,[z0,z1,z2,z3,z4,z6,z328]),(1,[z102,z1,z2,z3,z4,z6])],[(0,[z329,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z330,z4,z6]),(0,[z0,z1,z35,z2,z68,z3,z4]),(1,[z215,z0,z1,z2,z4,z6]),(0,[z0,z331,z1,z2,z3,z4,z6]),(0,[z19,z43,z0,z1,z2,z3,z4]),(0,[z196,z0,z1,z2,z3,z4,z57])],[(0,[z332,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z333,z3,z4,z6]),(0,[z0,z2,z255,z3,z4,z6,z65]),(0,[z96,z0,z1,z195,z3,z4,z6]),(0,[z0,z1,z334,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z335]),(0,[z0,z1,z2,z336,z3,z4,z6]),(0,[z216,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z337,z2,z3,z4,z6]),(0,[z0,z1,z2,z338,z3,z4,z6])],[(0,[z339,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z340,z3,z4,z6]),(0,[z341,z0,z1,z2,z3,z4,z6]),(0,[z342,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z256]),(0,[z0,z1,z2,z3,z190,z4,z6])],[(0,[z0,z1,z2,z3,z4,z343,z6]),(0,[z0,z1,z2,z3,z4,z6,z344]),(0,[z0,z345,z1,z2,z3,z4,z6])],[(0,[z38,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z346,z2,z3,z4,z6]),(0,[z0,z1,z2,z347,z3,z4,z6]),(0,[z0,z1,z2,z348,z3,z4,z6]),(0,[z349,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z350,z3,z4,z6]),(0,[z81,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z35,z200,z3,z4,z6]),(0,[z0,z1,z2,z3,z351,z4,z6])],[(0,[z0,z1,z39,z2,z3,z4,z6]),(0,[z31,z1,z2,z3,z4,z192,z6]),(0,[z352,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z353])],[(0,[z354,z0,z1,z2,z3,z4,z6]),(0,[z12,z0,z144,z1,z3,z4,z6]),(0,[z0,z1,z35,z105,z2,z3,z4]),(0,[z0,z355,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z356,z6]),(0,[z273,z0,z1,z35,z2,z3,z4])],[(0,[z111,z1,z2,z3,z4,z6,z134]),(0,[z0,z1,z2,z357,z3,z4,z6]),(0,[z0,z358,z1,z2,z3,z4,z6]),(0,[z0,z359,z1,z2,z3,z4,z6]),(0,[z0,z1,z360,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z57]),(0,[z0,z1,z2,z3,z4,z6,z70])],[(0,[z0,z1,z35,z2,z255,z3,z4]),(0,[z0,z1,z361,z2,z3,z4,z6])]],
   [[(0,[z247,z0,z1,z2,z3,z4,z6]),(1,[z266,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z362]),(1,[z0,z126,z2,z3,z69,z6]),(0,[z0,z22,z1,z35,z2,z3,z4])],[(0,[z12,z1,z39,z2,z3,z4,z6]),(0,[z0,z1,z195,z55,z3,z4,z6])],[(0,[z363,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z364,z2,z3,z4,z6]),(0,[z365,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z366,z2,z3,z4,z6]),(0,[z367,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z368,z2,z3,z4,z6]),(0,[z0,z1,z2,z369,z3,z4,z6])],[(0,[z42,z1,z37,z2,z3,z4,z6]),(0,[z370,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z234,z4]),(0,[z58,z0,z1,z35,z2,z3,z4])],[(1,[z0,z1,z2,z254,z4,z6]),(0,[z0,z1,z239,z35,z2,z3,z4])],[(0,[z0,z1,z371,z2,z3,z4,z6]),(0,[z43,z111,z0,z1,z2,z3,z4]),(0,[z43,z0,z1,z200,z2,z3,z4]),(0,[z0,z1,z2,z3,z372,z4,z6])],[(0,[z373,z0,z1,z2,z3,z4,z6]),(0,[z374,z0,z1,z2,z3,z4,z6]),(0,[z375,z0,z1,z2,z3,z4,z6]),(0,[z376,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z377,z6])],[(0,[z0,z1,z2,z3,z4,z6,z378]),(0,[z0,z1,z2,z379,z3,z4,z6]),(1,[z0,z1,z35,z3,z4,z66])]],
   [[(0,[z380,z0,z1,z2,z3,z4,z6]),(0,[z381,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z55,z2,z3,z4])],[],[(0,[z0,z2,z187,z68,z3,z4,z6]),(0,[z31,z1,z2,z15,z3,z4,z6]),(0,[z0,z382,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z383,z4,z6])],[(0,[z384,z0,z1,z2,z3,z4,z6]),(0,[z203,z0,z1,z50,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z385,z6]),(0,[z386,z0,z1,z2,z3,z4,z6])],[(0,[z387,z0,z1,z37,z2,z3,z4]),(0,[z43,z0,z1,z2,z68,z3,z4]),(1,[z111,z1,z2,z3,z6,z134]),(0,[z0,z1,z314,z35,z2,z3,z4])],[(0,[z388,z0,z1,z2,z3,z4,z6]),(0,[z0,z389,z1,z2,z3,z4,z6]),(0,[z390,z0,z1,z2,z3,z4,z6]),(0,[z25,z0,z1,z2,z3,z4,z6]),(0,[z0,z287,z1,z2,z3,z4,z6])],[(0,[z0,z1,z55,z68,z3,z4,z6]),(0,[z31,z0,z1,z2,z29,z4,z6]),(0,[z194,z54,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z391])],[(0,[z0,z1,z392,z2,z3,z4,z6]),(0,[z27,z0,z1,z2,z4,z6,z134])]],
   [[(0,[z43,z0,z144,z1,z2,z3,z4]),(0,[z43,z43,z0,z1,z2,z3,z4])],[(0,[z0,z1,z35,z2,z155,z3,z4]),(0,[z393,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z14,z3,z4,z6]),(0,[z111,z0,z1,z2,z3,z6,z70]),(0,[z28,z0,z1,z200,z2,z3,z6]),(0,[z0,z1,z394,z2,z3,z4,z6]),(0,[z43,z0,z22,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z234,z4,z107]),(0,[z0,z1,z2,z395,z3,z4,z6]),(0,[z0,z1,z396,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z124])],[(0,[z0,z1,z2,z3,z4,z6,z397]),(0,[z54,z0,z1,z2,z29,z4,z6]),(0,[z43,z0,z1,z105,z2,z3,z4]),(0,[z0,z1,z2,z3,z398,z4,z6])],[(0,[z236,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z399,z3,z4,z6]),(1,[z28,z1,z2,z15,z3,z6]),(0,[z400,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z29,z3,z4,z6])],[(0,[z43,z0,z1,z2,z255,z3,z4]),(0,[z96,z0,z1,z195,z2,z4,z6])],[(0,[z0,z1,z401,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z402,z4,z6]),(0,[z403,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z195,z35,z3,z4]),(1,[z0,z1,z2,z201,z3,z4])],[(0,[z203,z0,z1,z2,z3,z4,z6]),(0,[z404,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z405,z3,z4,z6]),(0,[z0,z1,z406,z2,z3,z4,z6]),(0,[z407,z0,z1,z2,z3,z4,z6]),(0,[z310,z58,z0,z1,z2,z4,z6])],[(0,[z408,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z409,z3,z4,z6]),(0,[z0,z410,z1,z2,z3,z4,z6]),(1,[z0,z144,z1,z35,z3,z4]),(0,[z0,z1,z26,z35,z2,z3,z4]),(0,[z196,z132,z0,z1,z2,z4,z6]),(0,[z411,z0,z1,z2,z3,z4,z6])],[(0,[z42,z0,z1,z35,z2,z3,z4]),(1,[z0,z1,z36,z2,z3,z4]),(0,[z0,z22,z1,z2,z3,z4,z65]),(0,[z412,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z413,z4,z6])],[(0,[z310,z111,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z414,z6])],[(0,[z0,z1,z2,z17,z3,z121,z6]),(0,[z0,z1,z2,z3,z415,z4,z6]),(0,[z0,z1,z239,z3,z34,z4,z6]),(0,[z416,z0,z1,z2,z3,z4,z6]),(0,[z417,z0,z1,z2,z3,z4,z6]),(0,[z0,z418,z1,z2,z3,z4,z6])],[(0,[z12,z0,z1,z2,z419,z3,z4]),(0,[z420,z0,z1,z2,z3,z4,z6]),(0,[z25,z0,z1,z26,z2,z3,z6]),(0,[z0,z421,z1,z2,z3,z4,z6])],[(0,[z111,z0,z1,z2,z15,z3,z6]),(0,[z43,z0,z32,z1,z2,z3,z4]),(0,[z0,z422,z1,z2,z3,z4,z6]),(0,[z0,z1,z423,z2,z3,z4,z6])],[(0,[z0,z1,z36,z2,z3,z4,z6]),(1,[z0,z1,z2,z419,z3,z4]),(0,[z0,z1,z52,z3,z4,z6,z65]),(0,[z0,z1,z2,z29,z3,z6,z103]),(0,[z110,z0,z1,z2,z3,z306,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z424,z6]),(0,[z110,z28,z0,z1,z2,z3,z6]),(0,[z425,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z426,z2,z3,z4,z6]),(1,[z0,z1,z272,z3,z4,z6])],[(0,[z38,z0,z144,z1,z3,z4,z6]),(0,[z0,z1,z2,z427,z3,z4,z6])],[(0,[z0,z1,z26,z200,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z121,z6]),(0,[z0,z1,z2,z428,z3,z4,z6]),(0,[z193,z43,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z143,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z429,z6]),(0,[z0,z1,z430,z2,z3,z4,z6])],[(0,[z431,z0,z1,z2,z3,z4,z6]),(0,[z432,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z239,z34,z4,z6]),(0,[z43,z58,z0,z1,z2,z3,z4]),(0,[z0,z1,z433,z2,z3,z4,z6])],[(0,[z0,z434,z1,z2,z3,z4,z6]),(0,[z0,z1,z26,z35,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z435])],[(0,[z42,z0,z37,z2,z3,z4,z6]),(0,[z0,z1,z436,z2,z3,z4,z6]),(0,[z0,z1,z2,z437,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z438])],[]],
   [[(0,[z0,z1,z439,z2,z3,z4,z6]),(0,[z0,z440,z1,z2,z3,z4,z6]),(1,[z38,z1,z68,z3,z4,z6]),(0,[z0,z441,z1,z2,z3,z4,z6]),(0,[z25,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z35,z2,z3,z4,z130])],[(0,[z194,z31,z0,z1,z2,z4,z6]),(0,[z148,z28,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z442,z6]),(0,[z0,z1,z2,z443,z3,z4,z6]),(0,[z0,z1,z2,z444,z3,z4,z6]),(0,[z0,z1,z445,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z446,z4,z6])],[(0,[z0,z1,z35,z2,z3,z4,z192]),(0,[z0,z1,z2,z447,z3,z4,z6]),(0,[z0,z1,z448,z2,z3,z4,z6]),(0,[z449,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z200,z2,z3,z107,z6]),(0,[z9,z0,z1,z2,z3,z4,z6]),(0,[z102,z0,z1,z2,z3,z4,z6])],[(0,[z450,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z65]),(0,[z0,z1,z2,z3,z451,z4,z6])],[(0,[z0,z1,z239,z2,z3,z4,z6]),(0,[z110,z43,z0,z1,z2,z3,z4])],[(0,[z21,z91,z0,z1,z2,z3,z4]),(1,[z0,z1,z2,z29,z6,z103]),(0,[z0,z1,z2,z3,z4,z6,z452]),(0,[z453,z0,z1,z2,z3,z4,z6])],[(0,[z91,z0,z1,z2,z17,z3,z4]),(0,[z454,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z455,z3,z4,z6]),(0,[z0,z456,z1,z2,z3,z4,z6])],[(0,[z91,z0,z1,z2,z3,z4,z99])]],
   [[(0,[z0,z1,z2,z3,z4,z457,z6]),(1,[z0,z22,z2,z3,z4,z65]),(0,[z0,z458,z1,z2,z3,z4,z6]),(0,[z0,z459,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z460,z4,z6]),(1,[z0,z2,z187,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z461,z3,z4,z6]),(0,[z0,z1,z55,z200,z3,z4,z6]),(0,[z0,z462,z1,z2,z3,z4,z6])],[(0,[z0,z1,z463,z2,z3,z4,z6]),(0,[z203,z0,z1,z35,z2,z3,z4]),(0,[z464,z0,z1,z2,z3,z4,z6]),(0,[z96,z0,z1,z239,z3,z4,z6]),(0,[z0,z1,z2,z186,z3,z4,z6])],[(0,[z465,z0,z1,z2,z3,z4,z6]),(0,[z466,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z467,z3,z4,z6]),(0,[z0,z1,z2,z3,z468,z4,z6]),(0,[z237,z43,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z469,z3,z4,z6])],[(1,[z42,z37,z2,z3,z4,z6]),(0,[z0,z1,z470,z2,z3,z4,z6]),(0,[z0,z1,z35,z39,z2,z3,z4]),(0,[z471,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z472,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z473,z6]),(0,[z0,z1,z2,z474,z3,z4,z6]),(0,[z475,z0,z1,z2,z3,z4,z6]),(0,[z412,z43,z0,z1,z2,z3,z4]),(0,[z476,z0,z1,z2,z3,z4,z6]),(1,[z310,z58,z0,z1,z2,z6]),(0,[z0,z1,z2,z3,z306,z6,z70])],[(0,[z11,z0,z1,z55,z3,z4,z6]),(0,[z148,z43,z0,z1,z2,z3,z4]),(0,[z21,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z52,z3,z4,z6]),(0,[z0,z1,z477,z2,z3,z4,z6])],[(1,[z0,z1,z35,z39,z3,z4]),(0,[z0,z1,z2,z478,z3,z4,z6]),(1,[z43,z0,z1,z2,z3,z4])],[(0,[z0,z479,z1,z2,z3,z4,z6]),(0,[z194,z0,z32,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z133,z68,z4,z6]),(0,[z480,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z481,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z482,z6])],[(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z483,z0,z1,z2,z3,z4,z6])],[(0,[z484,z0,z1,z2,z3,z4,z6]),(0,[z148,z0,z2,z188,z3,z4,z6]),(0,[z485,z0,z1,z2,z3,z4,z6]),(0,[z260,z43,z0,z1,z2,z3,z4]),(0,[z310,z0,z1,z2,z3,z4,z6]),(0,[z310,z58,z0,z1,z2,z3,z6])],[(1,[z0,z1,z439,z2,z3,z6]),(0,[z486,z0,z1,z2,z3,z4,z6]),(0,[z96,z0,z1,z2,z34,z4,z6]),(0,[z0,z1,z26,z2,z201,z3,z4]),(0,[z487,z0,z1,z2,z3,z4,z6])],[(0,[z28,z111,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z157,z3,z4,z6]),(0,[z488,z0,z1,z2,z3,z4,z6]),(0,[z489,z0,z1,z2,z3,z4,z6])],[(0,[z42,z0,z168,z2,z3,z4,z6]),(1,[z0,z1,z2,z83,z3,z6]),(0,[z1,z2,z17,z3,z4,z6,z99]),(0,[z0,z1,z2,z3,z4,z490,z6]),(0,[z0,z1,z2,z491,z3,z4,z6]),(1,[z0,z1,z26,z35,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z492]),(0,[z0,z1,z2,z493,z3,z4,z6])],[(0,[z0,z494,z1,z2,z3,z4,z6]),(0,[z111,z0,z1,z200,z2,z3,z6]),(0,[z0,z126,z1,z2,z188,z3,z6]),(0,[z0,z1,z2,z3,z4,z240,z6])]],
   [[(0,[z495,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z192]),(0,[z11,z0,z1,z105,z3,z4,z6]),(0,[z0,z496,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z66]),(1,[z0,z287,z1,z2,z3,z4]),(0,[z132,z0,z1,z2,z3,z4,z6])],[(0,[z497,z0,z1,z2,z3,z4,z6]),(0,[z498,z0,z1,z2,z3,z4,z6]),(0,[z0,z499,z1,z2,z3,z4,z6]),(1,[z91,z1,z2,z3,z4,z99]),(0,[z0,z1,z26,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z57])],[(0,[z42,z0,z1,z2,z3,z4,z6]),(0,[z500,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z175,z3,z4]),(1,[z25,z0,z1,z26,z3,z6]),(0,[z501,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z17,z3,z4,z6]),(0,[z0,z1,z502,z2,z3,z4,z6])],[(0,[z0,z1,z2,z503,z3,z4,z6]),(0,[z504,z0,z1,z2,z3,z34,z4])],[(0,[z0,z1,z505,z2,z3,z4,z6]),(1,[z148,z0,z2,z188,z3,z6]),(0,[z310,z0,z1,z2,z3,z6,z103]),(0,[z196,z0,z1,z2,z186,z4,z6]),(0,[z0,z1,z2,z3,z306,z4,z70])],[(1,[z506,z0,z1,z2,z3,z6]),(0,[z12,z0,z1,z2,z3,z4,z78]),(0,[z0,z1,z507,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z508,z6]),(0,[z509,z0,z1,z2,z3,z4,z6])],[(0,[z510,z0,z1,z2,z3,z4,z6]),(0,[z0,z22,z1,z2,z255,z3,z4])]],
   [[(0,[z0,z511,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z78]),(1,[z16,z0,z1,z2,z3,z6]),(0,[z512,z0,z1,z2,z3,z4,z6]),(0,[z513,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z239,z2,z3,z4]),(0,[z514,z0,z1,z2,z3,z4,z6]),(0,[z132,z0,z1,z2,z3,z4,z70])],[(0,[z0,z1,z2,z515,z3,z4,z6]),(0,[z0,z1,z2,z516,z3,z4,z6]),(0,[z0,z1,z517,z2,z3,z4,z6]),(0,[z0,z1,z2,z518,z3,z4,z6]),(0,[z43,z150,z0,z1,z2,z3,z4]),(0,[z0,z519,z1,z2,z3,z4,z6])],[(0,[z387,z0,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z39,z2,z3,z4]),(0,[z0,z1,z2,z520,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z4,z6]),(0,[z0,z1,z2,z3,z4,z521,z6]),(1,[z0,z1,z35,z200,z3,z4]),(0,[z0,z1,z35,z2,z149,z3,z4]),(0,[z301,z43,z0,z1,z2,z3,z4]),(0,[z58,z0,z1,z2,z4,z6,z103])],[(0,[z0,z1,z522,z37,z3,z4,z6]),(0,[z523,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z524,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z525]),(0,[z196,z43,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z526,z3,z4,z6])],[(0,[z0,z1,z2,z527,z3,z4,z6]),(1,[z162,z0,z1,z2,z4,z6]),(0,[z43,z104,z0,z1,z2,z3,z4]),(0,[z528,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z529,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z530]),(0,[z28,z0,z1,z35,z2,z3,z4]),(0,[z0,z144,z1,z2,z3,z4,z6]),(0,[z0,z1,z35,z2,z51,z3,z4]),(0,[z0,z531,z1,z2,z3,z4,z6])],[(0,[z227,z0,z1,z2,z68,z3,z4]),(0,[z54,z1,z2,z14,z3,z4,z6]),(0,[z27,z0,z1,z2,z3,z4,z6]),(0,[z532,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z533,z2,z3,z4,z6]),(0,[z534,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z535,z3,z4,z6]),(0,[z0,z144,z1,z2,z3,z4,z256]),(0,[z536,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z537,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z538]),(0,[z0,z1,z2,z3,z539,z4,z6])]],
   [[(0,[z540,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z541,z6]),(1,[z0,z32,z2,z190,z4,z6]),(0,[z21,z0,z1,z35,z2,z3,z4])],[(0,[z42,z104,z1,z2,z3,z4,z6]),(0,[z98,z0,z2,z68,z3,z4,z6]),(0,[z196,z31,z0,z1,z2,z4,z6]),(0,[z0,z1,z542,z2,z3,z4,z6]),(1,[z0,z1,z239,z35,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z543]),(0,[z0,z1,z2,z544,z3,z4,z6]),(1,[z21,z0,z2,z255,z3,z4]),(0,[z0,z1,z2,z3,z545,z4,z6]),(0,[z43,z0,z546,z1,z2,z3,z4])],[(0,[z0,z1,z35,z2,z17,z3,z4]),(0,[z0,z1,z239,z35,z3,z4,z6]),(0,[z58,z0,z1,z2,z29,z3,z6])],[(0,[z0,z1,z547,z2,z3,z4,z6]),(0,[z370,z0,z1,z37,z2,z3,z6]),(0,[z0,z1,z2,z548,z3,z4,z6]),(0,[z549,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z35,z2,z3,z4,z99]),(0,[z16,z0,z1,z2,z3,z4,z6])],[(0,[z0,z32,z1,z35,z2,z3,z4]),(0,[z550,z0,z1,z2,z3,z4,z6]),(0,[z310,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z103]),(0,[z0,z1,z2,z551,z3,z4,z6])],[(0,[z0,z1,z2,z3,z552,z4,z6]),(0,[z31,z0,z1,z2,z4,z6,z57]),(0,[z0,z1,z553,z2,z3,z4,z6]),(0,[z0,z1,z2,z554,z3,z4,z6]),(1,[z504,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z555,z3,z4,z6])],[(0,[z556,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z557,z4,z6]),(0,[z0,z558,z1,z2,z3,z4,z6]),(0,[z0,z298,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z55,z3,z4,z6]),(0,[z0,z1,z559,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z560,z3,z4,z6]),(0,[z38,z43,z0,z1,z2,z3,z4]),(0,[z0,z144,z1,z2,z279,z3,z4]),(0,[z136,z0,z1,z2,z3,z4,z6]),(0,[z561,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z35,z68,z3,z4]),(0,[z31,z54,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z6,z134]),(1,[z0,z1,z368,z3,z4,z6])],[(0,[z0,z1,z35,z2,z3,z34,z4])],[(0,[z98,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z562]),(0,[z54,z0,z1,z2,z4,z6,z57]),(0,[z0,z1,z2,z3,z563,z4,z6]),(0,[z132,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z2,z564,z3,z4,z6])],[(1,[z0,z1,z183,z2,z4,z6]),(0,[z0,z565,z1,z2,z3,z4,z6]),(1,[z43,z0,z1,z35,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z566]),(0,[z266,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z567,z2,z3,z4,z6]),(0,[z0,z1,z2,z568,z3,z4,z6]),(0,[z0,z1,z195,z2,z3,z4,z6]),(0,[z0,z569,z1,z2,z3,z4,z6]),(0,[z247,z43,z0,z1,z2,z3,z4])],[(0,[z168,z1,z37,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z45,z192,z6]),(0,[z208,z0,z1,z2,z3,z192,z6]),(0,[z111,z0,z1,z2,z3,z4,z6]),(0,[z25,z28,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z570,z4,z6]),(0,[z0,z1,z35,z2,z3,z306,z4])],[(0,[z0,z1,z2,z3,z4,z6,z571]),(0,[z0,z1,z2,z3,z572,z4,z6]),(0,[z0,z1,z195,z239,z2,z4,z6]),(0,[z573,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z42,z0,z105,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z574,z6]),(0,[z0,z1,z575,z2,z3,z4,z6])],[(0,[z148,z0,z126,z2,z3,z4,z6]),(0,[z0,z126,z1,z35,z2,z3,z4]),(0,[z0,z576,z1,z2,z3,z4,z6])],[(0,[z43,z0,z1,z2,z51,z3,z4]),(0,[z577,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z35,z2,z3,z545,z4])],[(1,[z387,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z578,z3,z4,z6]),(0,[z579,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z580,z3,z4,z6]),(0,[z0,z1,z2,z581,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z582,z6]),(0,[z0,z583,z1,z2,z3,z4,z6]),(1,[z203,z1,z2,z17,z3,z4]),(0,[z584,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z188,z3,z4,z69,z6])],[(0,[z585,z0,z1,z2,z3,z4,z6]),(0,[z506,z0,z1,z2,z68,z3,z6]),(0,[z586,z0,z1,z2,z3,z4,z6]),(0,[z587,z0,z1,z2,z3,z4,z6]),(1,[z0,z144,z105,z3,z4,z6]),(0,[z0,z1,z588,z2,z3,z4,z6]),(0,[z0,z1,z2,z589,z3,z4,z6])],[(0,[z0,z1,z2,z3,z90,z34,z4])],[(0,[z590,z0,z1,z2,z3,z4,z6]),(0,[z0,z144,z1,z35,z2,z3,z4]),(0,[z0,z1,z2,z591,z3,z4,z6]),(0,[z9,z0,z1,z2,z3,z4,z107])]],
   [[(0,[z104,z0,z1,z35,z2,z3,z4]),(0,[z0,z1,z592,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z593])],[(0,[z0,z1,z2,z3,z594,z4,z6]),(0,[z43,z0,z1,z2,z17,z3,z4]),(0,[z0,z1,z2,z3,z4,z595,z6])],[(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z4,z99]),(0,[z0,z144,z105,z2,z3,z4,z6]),(0,[z21,z0,z1,z2,z3,z4,z65]),(0,[z25,z43,z0,z1,z2,z3,z4]),(0,[z137,z0,z1,z2,z3,z6,z70])],[(0,[z0,z1,z37,z35,z2,z3,z4]),(0,[z203,z21,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z596]),(1,[z0,z1,z2,z3,z4,z309]),(0,[z25,z0,z1,z200,z3,z4,z6]),(0,[z597,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z598,z2,z3,z4,z6]),(0,[z0,z599,z1,z2,z3,z4,z6])],[(0,[z0,z1,z1,z2,z3,z4,z6]),(0,[z43,z12,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z600,z4,z6]),(0,[z0,z1,z2,z601,z3,z4,z6])],[(0,[z38,z12,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z602,z3,z4,z6]),(0,[z603,z0,z1,z2,z3,z4,z6]),(0,[z132,z0,z1,z2,z186,z3,z4])],[(0,[z604,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z17,z254,z4,z6]),(0,[z0,z1,z100,z3,z4,z6,z65]),(0,[z0,z546,z1,z2,z3,z4,z6]),(1,[z0,z1,z56,z3,z4,z6])],[(0,[z0,z605,z1,z2,z3,z4,z6]),(0,[z43,z194,z0,z1,z2,z3,z4]),(0,[z110,z137,z0,z1,z2,z3,z6])]],
   [[(0,[z606,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z419,z3,z4,z6]),(1,[z0,z1,z2,z157,z4,z6]),(0,[z0,z1,z2,z607,z3,z4,z6]),(0,[z0,z1,z608,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z34,z4])],[(0,[z0,z1,z609,z2,z3,z4,z6]),(0,[z0,z1,z2,z610,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z134]),(0,[z0,z1,z2,z3,z611,z4,z6]),(0,[z612,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z613,z3,z4,z6]),(0,[z0,z144,z1,z35,z3,z4,z6]),(0,[z0,z1,z35,z3,z4,z6,z66])],[(0,[z104,z0,z37,z2,z3,z4,z6]),(0,[z203,z43,z0,z1,z2,z3,z4]),(0,[z614,z0,z1,z2,z3,z4,z6]),(0,[z615,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z204,z3,z4,z6]),(0,[z0,z1,z55,z239,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z306,z4])],[(0,[z43,z0,z1,z37,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z616]),(0,[z0,z1,z2,z3,z617,z4,z6]),(0,[z43,z28,z0,z1,z2,z3,z4]),(0,[z618,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z619,z6]),(0,[z0,z1,z35,z2,z204,z3,z4]),(0,[z407,z43,z0,z1,z2,z3,z4]),(0,[z0,z1,z620,z2,z3,z4,z6])],[(0,[z0,z1,z2,z621,z3,z4,z6]),(0,[z0,z1,z55,z39,z3,z4,z6]),(0,[z622,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z623,z2,z3,z4,z6]),(0,[z28,z1,z2,z15,z3,z4,z6]),(0,[z624,z0,z1,z2,z3,z4,z6]),(0,[z203,z0,z22,z1,z2,z3,z4]),(0,[z625,z0,z1,z2,z3,z4,z6]),(0,[z148,z0,z1,z2,z3,z69,z6]),(0,[z0,z1,z2,z29,z4,z6,z103])],[(0,[z626,z0,z1,z2,z3,z4,z6]),(0,[z137,z0,z1,z2,z3,z306,z4])]],
   [[(0,[z627,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z628,z4,z6]),(0,[z0,z1,z2,z3,z4,z629,z6]),(0,[z91,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z195,z35,z2,z3,z4]),(0,[z43,z0,z1,z2,z3,z4,z70]),(0,[z0,z630,z1,z2,z3,z4,z6])],[(0,[z0,z1,z439,z37,z2,z3,z6]),(1,[z0,z1,z2,z133,z4,z6]),(0,[z111,z0,z1,z35,z2,z3,z4]),(0,[z43,z0,z126,z1,z2,z3,z4]),(0,[z0,z1,z35,z2,z29,z3,z4])],[(0,[z0,z1,z2,z631,z3,z4,z6]),(0,[z12,z0,z1,z39,z3,z4,z6]),(0,[z0,z1,z2,z3,z632,z4,z6]),(0,[z0,z1,z2,z180,z51,z3,z4]),(0,[z0,z1,z2,z3,z4,z633,z6]),(1,[z0,z1,z100,z3,z4,z6])],[(0,[z634,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z635]),(1,[z0,z1,z2,z186,z4,z57])],[(1,[z0,z1,z522,z3,z4,z6]),(0,[z104,z168,z1,z2,z3,z4,z6]),(0,[z0,z1,z60,z35,z2,z3,z4]),(0,[z0,z576,z1,z35,z2,z3,z4]),(0,[z0,z1,z2,z3,z636,z4,z6])],[(0,[z0,z1,z522,z2,z3,z4,z6]),(0,[z506,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z637,z3,z4,z6]),(0,[z0,z1,z2,z279,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z638,z6]),(0,[z0,z32,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z186,z3,z4,z57]),(0,[z0,z639,z1,z2,z3,z4,z6])],[(0,[z640,z0,z1,z2,z3,z4,z6])],[(0,[z0,z32,z1,z2,z204,z4,z6]),(0,[z641,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z26,z3,z4,z107,z6])]],
   [[(0,[z642,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z643,z3,z4,z6]),(0,[z0,z1,z2,z644,z3,z4,z6]),(0,[z0,z1,z2,z3,z306,z4,z6])],[(0,[z0,z1,z2,z645,z3,z4,z6]),(0,[z0,z1,z646,z2,z3,z4,z6]),(0,[z43,z0,z1,z2,z3,z351,z4]),(0,[z0,z1,z2,z3,z4,z647,z6])],[(0,[z0,z1,z2,z3,z4,z648,z6]),(0,[z0,z1,z649,z2,z3,z4,z6]),(0,[z0,z650,z1,z2,z3,z4,z6]),(0,[z651,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z652,z4,z6])],[(0,[z0,z1,z2,z3,z4,z653,z6]),(0,[z0,z1,z2,z3,z4,z654,z6]),(0,[z0,z1,z35,z39,z3,z4,z6]),(0,[z0,z1,z655,z2,z3,z4,z6]),(0,[z656,z0,z1,z2,z3,z4,z6]),(0,[z0,z144,z1,z51,z3,z4,z6]),(0,[z0,z32,z1,z2,z190,z4,z6]),(0,[z657,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z658,z3,z4,z6]),(0,[z310,z0,z1,z2,z29,z4,z6]),(1,[z196,z132,z0,z1,z2,z4])],[(0,[z31,z0,z1,z239,z2,z4,z6]),(0,[z659,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z195,z35,z3,z4,z6]),(0,[z0,z1,z2,z660,z3,z4,z6])],[(0,[z661,z0,z1,z2,z3,z4,z6]),(0,[z662,z0,z1,z2,z3,z4,z6])],[(0,[z111,z0,z1,z2,z3,z6,z134]),(0,[z28,z0,z126,z1,z2,z3,z6])],[(0,[z663,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z664,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z665]),(0,[z0,z666,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z667,z3,z4,z6]),(0,[z504,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z668]),(1,[z43,z0,z1,z55,z3,z4]),(0,[z0,z1,z322,z3,z4,z6,z57])]],
   [[(1,[z0,z1,z2,z305,z3,z4]),(0,[z0,z1,z2,z669,z3,z4,z6]),(0,[z203,z1,z2,z17,z3,z4,z6]),(0,[z0,z1,z2,z670,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z309])],[(0,[z0,z1,z2,z3,z4,z6,z671]),(0,[z672,z0,z1,z2,z3,z4,z6]),(0,[z673,z0,z1,z2,z3,z4,z6]),(0,[z54,z0,z1,z239,z2,z4,z6]),(0,[z0,z1,z2,z3,z674,z4,z6]),(0,[z0,z126,z1,z2,z3,z4,z6]),(0,[z675,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z200,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z676,z4,z6]),(0,[z0,z1,z2,z677,z3,z4,z6])],[(0,[z0,z1,z105,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z678,z6])],[(0,[z0,z1,z2,z679,z3,z4,z6]),(0,[z104,z0,z168,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z680]),(0,[z1,z2,z14,z3,z4,z192,z6]),(0,[z310,z28,z0,z1,z2,z3,z6]),(0,[z0,z1,z35,z2,z15,z3,z4]),(0,[z203,z0,z1,z2,z3,z4,z99]),(0,[z43,z0,z1,z2,z204,z3,z4]),(0,[z0,z1,z129,z35,z2,z3,z4]),(0,[z0,z1,z2,z681,z3,z4,z6])],[(1,[z370,z0,z1,z2,z3,z6]),(0,[z0,z1,z35,z2,z14,z3,z4]),(1,[z0,z1,z2,z3,z4,z118])],[(0,[z682,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z683,z6]),(0,[z0,z1,z684,z2,z3,z4,z6]),(1,[z0,z1,z322,z3,z4,z6])],[(0,[z43,z54,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z685,z3,z4,z6]),(0,[z686,z0,z1,z2,z3,z4,z6]),(0,[z148,z0,z1,z2,z188,z3,z6]),(0,[z0,z1,z687,z2,z3,z4,z6])],[(0,[z688,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z204,z3,z190,z4,z6]),(0,[z0,z1,z35,z2,z3,z4,z65]),(0,[z0,z1,z2,z3,z4,z6,z689]),(0,[z43,z0,z1,z2,z3,z652,z4]),(0,[z43,z0,z1,z2,z29,z3,z4]),(0,[z0,z1,z690,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z691,z6])]],
   [[(0,[z104,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z195,z3,z34,z4,z6]),(0,[z692,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z272,z2,z3,z4,z6])],[(0,[z96,z0,z1,z2,z3,z4,z6]),(0,[z693,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z35,z2,z2,z3,z4]),(0,[z694,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z681,z3,z4,z6,z103])],[(0,[z695,z0,z1,z2,z3,z4,z6]),(0,[z21,z43,z0,z1,z2,z3,z4]),(1,[z1,z2,z681,z3,z4,z6])],[(0,[z0,z1,z37,z2,z3,z4,z6]),(0,[z0,z696,z1,z2,z3,z4,z6]),(0,[z91,z0,z1,z35,z2,z3,z4])],[(0,[z0,z697,z1,z2,z3,z4,z6]),(0,[z698,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z699,z3,z4,z6]),(0,[z43,z0,z1,z477,z2,z3,z4]),(0,[z700,z0,z1,z2,z3,z4,z6]),(0,[z110,z0,z1,z2,z3,z4,z70])],[(0,[z0,z1,z2,z305,z3,z4,z6])],[(0,[z0,z168,z1,z35,z2,z3,z4]),(0,[z701,z0,z1,z2,z3,z4,z6]),(0,[z91,z1,z2,z3,z4,z6,z99]),(0,[z0,z702,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z703]),(0,[z704,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z705,z4,z6]),(0,[z706,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z368,z3,z4,z6,z70])],[(0,[z21,z0,z1,z2,z255,z3,z4])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z11,z104,z0,z35,z3,z4]),(0,[z38,z1,z305,z68,z3,z4]),(0,[z0,z1,z2,z3,z45,z6]),(0,[z215,z16,z0,z1,z2,z6]),(0,[z707,z0,z1,z2,z3,z4]),(0,[z0,z1,z35,z423,z3,z4]),(0,[z0,z1,z2,z3,z306,z130])],[(0,[z0,z1,z2,z708,z3,z4]),(0,[z111,z0,z1,z35,z200,z3]),(0,[z1,z2,z15,z157,z4,z6]),(0,[z0,z1,z406,z35,z3,z4])],[(0,[z98,z506,z0,z2,z3,z6]),(0,[z0,z1,z709,z3,z4,z6])],[(0,[z162,z0,z1,z439,z2,z6]),(0,[z0,z1,z710,z3,z4,z6]),(0,[z0,z32,z35,z2,z190,z4]),(0,[z412,z0,z1,z35,z3,z4]),(0,[z0,z1,z2,z3,z4,z711])],[(0,[z0,z1,z712,z3,z4,z6]),(0,[z713,z37,z2,z3,z4,z6]),(0,[z43,z31,z1,z2,z4,z192]),(0,[z367,z0,z1,z35,z3,z4]),(0,[z0,z1,z714,z2,z3,z6]),(0,[z715,z0,z1,z2,z4,z6])],[(0,[z1,z710,z68,z3,z4,z6]),(0,[z0,z1,z35,z3,z4,z109]),(0,[z0,z1,z2,z3,z716,z4]),(0,[z0,z1,z35,z52,z3,z4]),(0,[z0,z1,z2,z3,z4,z717]),(0,[z0,z1,z35,z3,z4,z319]),(0,[z0,z569,z1,z35,z3,z4]),(0,[z0,z1,z35,z2,z718,z4]),(0,[z0,z576,z177,z2,z3,z4]),(0,[z0,z1,z35,z3,z197,z4]),(0,[z19,z0,z1,z2,z143,z4])],[(0,[z0,z1,z2,z3,z4,z719]),(0,[z0,z1,z720,z2,z3,z6]),(0,[z0,z2,z721,z3,z4,z6]),(0,[z722,z0,z1,z2,z3,z6]),(0,[z31,z1,z2,z45,z4,z6]),(0,[z0,z1,z125,z35,z3,z4]),(0,[z136,z0,z1,z35,z3,z4]),(0,[z9,z0,z1,z200,z3,z107])],[(0,[z0,z1,z2,z3,z4,z723])]],
   [[(0,[z387,z162,z0,z1,z2,z4]),(0,[z0,z1,z724,z2,z3,z6]),(0,[z0,z1,z2,z725,z4,z6]),(0,[z27,z0,z1,z35,z2,z4]),(0,[z0,z1,z2,z726,z3,z4]),(0,[z0,z1,z727,z2,z4,z6])],[(0,[z162,z0,z1,z522,z4,z6]),(0,[z0,z1,z2,z3,z4,z728]),(0,[z0,z35,z187,z68,z3,z4]),(0,[z0,z2,z729,z3,z4,z6]),(0,[z0,z1,z730,z3,z4,z6])],[(0,[z0,z1,z35,z83,z68,z3]),(0,[z111,z1,z2,z157,z4,z6]),(0,[z0,z1,z2,z731,z3,z4]),(0,[z0,z1,z732,z2,z3,z4]),(0,[z0,z1,z2,z186,z4,z57]),(0,[z132,z0,z1,z2,z369,z4])],[(0,[z21,z0,z366,z2,z3,z4])],[(0,[z38,z43,z1,z68,z3,z4]),(0,[z11,z0,z51,z3,z4,z6]),(0,[z733,z0,z1,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z734]),(0,[z0,z1,z314,z35,z200,z3])],[(0,[z0,z1,z735,z3,z4,z6]),(0,[z0,z1,z35,z133,z68,z4]),(0,[z0,z1,z35,z578,z3,z4])],[(0,[z0,z1,z26,z736,z3,z6])]],
   [[(0,[z0,z1,z2,z3,z737,z6]),(0,[z0,z1,z2,z738,z3,z4]),(0,[z0,z1,z239,z399,z4,z6]),(0,[z0,z1,z35,z50,z3,z4])],[(0,[z739,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z740]),(0,[z0,z1,z2,z3,z90,z4])],[(0,[z0,z1,z35,z470,z3,z4]),(0,[z506,z0,z1,z35,z68,z3]),(0,[z489,z1,z68,z3,z4,z6]),(0,[z741,z0,z2,z3,z4,z6]),(0,[z0,z1,z742,z2,z3,z6]),(0,[z0,z1,z35,z85,z3,z4]),(0,[z0,z743,z2,z3,z4,z6]),(0,[z587,z0,z1,z2,z29,z6]),(0,[z0,z1,z744,z2,z3,z4])],[(0,[z0,z1,z183,z439,z2,z6]),(0,[z0,z1,z745,z3,z4,z6]),(0,[z0,z1,z746,z2,z3,z4]),(0,[z0,z1,z2,z747,z3,z4]),(0,[z0,z1,z2,z3,z4,z748]),(0,[z31,z1,z2,z4,z97,z6]),(0,[z96,z0,z1,z347,z4,z6]),(0,[z111,z1,z35,z2,z3,z134]),(0,[z0,z359,z1,z35,z3,z4]),(0,[z0,z1,z749,z3,z4,z6]),(0,[z750,z0,z1,z2,z4,z6])],[(0,[z751,z0,z1,z2,z3,z6]),(0,[z0,z1,z752,z2,z3,z4]),(0,[z98,z0,z35,z2,z3,z4]),(0,[z111,z421,z1,z2,z3,z6]),(0,[z753,z0,z1,z2,z3,z4]),(0,[z132,z0,z1,z272,z3,z4])],[(0,[z43,z506,z0,z1,z2,z3]),(0,[z54,z1,z2,z14,z4,z6]),(0,[z0,z126,z46,z2,z3,z6]),(0,[z754,z0,z1,z2,z3,z6])],[(0,[z0,z1,z755,z2,z3,z4]),(0,[z0,z1,z756,z3,z4,z6]),(0,[z0,z1,z2,z757,z4,z6]),(0,[z43,z0,z1,z2,z3,z45]),(0,[z758,z0,z2,z3,z4,z6]),(0,[z43,z0,z1,z55,z3,z4])],[(0,[z38,z1,z710,z3,z4,z6]),(0,[z0,z1,z2,z133,z305,z4]),(0,[z208,z0,z1,z2,z3,z6]),(0,[z0,z1,z759,z3,z4,z6]),(0,[z760,z0,z1,z2,z4,z6]),(0,[z0,z144,z35,z105,z3,z4]),(0,[z0,z1,z761,z3,z4,z6]),(0,[z137,z754,z0,z1,z2,z3])]],
   [[(0,[z0,z1,z762,z3,z4,z6]),(0,[z0,z1,z763,z3,z4,z6]),(0,[z0,z1,z35,z115,z3,z4]),(0,[z764,z1,z2,z3,z4,z6]),(0,[z43,z0,z1,z368,z3,z4])],[(0,[z0,z1,z765,z3,z4,z6]),(0,[z0,z1,z183,z522,z4,z6]),(0,[z0,z1,z2,z766,z4,z6]),(0,[z0,z1,z35,z3,z4,z218]),(0,[z43,z750,z0,z1,z2,z4])],[(0,[z0,z1,z35,z95,z3,z4]),(0,[z96,z0,z1,z727,z4,z6]),(0,[z0,z1,z714,z35,z2,z3]),(1,[z767,z0,z1,z2,z4])],[(0,[z370,z0,z1,z2,z3,z6]),(0,[z768,z0,z1,z3,z4,z6]),(0,[z0,z1,z769,z3,z4,z6]),(0,[z215,z0,z1,z2,z121,z6]),(0,[z770,z0,z1,z2,z3,z4]),(0,[z771,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z29,z124,z103])],[(0,[z506,z0,z1,z2,z305,z3]),(0,[z772,z0,z1,z2,z3,z4]),(0,[z0,z1,z773,z3,z4,z6]),(0,[z0,z1,z2,z774,z3,z6]),(0,[z0,z1,z322,z3,z4,z6]),(0,[z0,z1,z238,z2,z545,z4])],[(0,[z38,z98,z0,z3,z4,z6]),(0,[z0,z2,z83,z187,z3,z6]),(0,[z110,z0,z1,z2,z3,z572]),(0,[z196,z767,z0,z1,z2,z4]),(0,[z754,z0,z1,z2,z3,z70])],[(0,[z775,z0,z1,z2,z3,z4]),(0,[z0,z440,z1,z35,z3,z4]),(0,[z0,z1,z2,z776,z3,z6]),(1,[z754,z0,z1,z2,z3])],[(0,[z777,z1,z2,z3,z4,z6])]],
   [[(0,[z227,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z778]),(0,[z0,z1,z2,z3,z4,z779]),(0,[z1,z2,z780,z3,z4,z6])],[(0,[z1,z2,z681,z3,z4,z6]),(0,[z0,z1,z35,z781,z3,z4]),(0,[z782,z0,z1,z2,z3,z6])],[(0,[z236,z0,z1,z3,z4,z6]),(0,[z54,z0,z1,z322,z4,z6]),(0,[z111,z0,z1,z2,z3,z124]),(0,[z783,z1,z2,z3,z4,z6])],[(0,[z0,z1,z439,z35,z2,z3]),(0,[z784,z1,z2,z3,z4,z6]),(0,[z110,z754,z0,z1,z2,z3])],[(0,[z1,z713,z2,z3,z4,z6]),(0,[z0,z1,z2,z785,z4,z6]),(0,[z54,z1,z35,z2,z14,z4]),(0,[z0,z1,z200,z3,z107,z6])],[(0,[z43,z0,z1,z439,z2,z3]),(0,[z0,z1,z2,z786,z4,z6]),(0,[z0,z1,z35,z262,z3,z4])],[(0,[z0,z1,z787,z3,z4,z6]),(0,[z0,z1,z35,z2,z157,z4]),(0,[z43,z0,z1,z88,z3,z4])],[(0,[z43,z370,z0,z1,z2,z3]),(0,[z0,z1,z2,z3,z788,z6]),(0,[z54,z531,z1,z2,z4,z6]),(0,[z122,z0,z1,z35,z3,z4]),(0,[z0,z287,z1,z2,z29,z103])]],
   [[(0,[z789,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z256]),(0,[z0,z1,z277,z35,z3,z4]),(0,[z0,z1,z742,z35,z2,z3]),(0,[z0,z1,z35,z3,z652,z4])],[(0,[z0,z1,z35,z2,z254,z4]),(0,[z0,z1,z2,z254,z121,z6]),(0,[z790,z0,z1,z2,z3,z6]),(0,[z0,z105,z729,z3,z4,z6]),(0,[z791,z0,z1,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z792]),(0,[z604,z111,z1,z2,z3,z6]),(0,[z28,z1,z2,z3,z793,z6]),(0,[z0,z2,z774,z3,z69,z6]),(0,[z0,z1,z2,z3,z4,z794]),(0,[z795,z0,z1,z2,z3,z6])],[(0,[z150,z1,z2,z3,z4,z99]),(0,[z0,z1,z796,z2,z3,z4]),(0,[z0,z1,z55,z797,z3,z4])],[(0,[z31,z1,z35,z2,z4,z192]),(0,[z111,z1,z2,z157,z3,z6]),(0,[z0,z1,z195,z727,z4,z6]),(0,[z0,z1,z59,z35,z3,z4])],[(0,[z0,z1,z55,z83,z3,z6]),(0,[z1,z39,z710,z3,z4,z6]),(0,[z31,z1,z2,z4,z192,z6]),(0,[z301,z0,z1,z35,z3,z4]),(0,[z0,z1,z2,z798,z3,z4]),(0,[z0,z1,z2,z3,z799,z6]),(0,[z0,z1,z736,z200,z3,z6]),(0,[z0,z1,z272,z3,z306,z4])],[(0,[z506,z0,z1,z35,z2,z3]),(0,[z101,z1,z39,z3,z4,z6]),(0,[z137,z0,z1,z322,z3,z4])],[(0,[z1,z35,z39,z68,z3,z4]),(0,[z227,z266,z0,z1,z2,z4]),(0,[z111,z0,z1,z2,z157,z6]),(0,[z0,z1,z2,z3,z4,z800]),(0,[z0,z1,z200,z3,z130,z6])]],
   [[(0,[z0,z801,z1,z68,z3,z4]),(0,[z0,z1,z2,z802,z3,z6]),(0,[z803,z0,z1,z2,z4,z6])],[(0,[z370,z162,z0,z1,z2,z6]),(0,[z0,z1,z2,z279,z3,z4]),(0,[z767,z0,z1,z2,z3,z4])],[(0,[z1,z2,z804,z3,z4,z6])],[(0,[z0,z1,z805,z3,z4,z6]),(0,[z806,z0,z1,z2,z3,z6]),(0,[z0,z1,z807,z3,z4,z6]),(0,[z137,z0,z1,z314,z2,z3]),(0,[z0,z2,z808,z3,z4,z6])],[(0,[z38,z434,z1,z3,z4,z6]),(0,[z0,z1,z2,z809,z4,z6]),(0,[z54,z0,z1,z239,z35,z4]),(0,[z62,z0,z2,z155,z3,z4])],[(0,[z0,z1,z2,z810,z4,z6]),(0,[z273,z1,z2,z149,z3,z4]),(0,[z0,z1,z2,z182,z4,z57])],[(0,[z31,z1,z2,z601,z4,z6]),(0,[z1,z2,z29,z681,z6,z103])],[(0,[z81,z0,z1,z2,z3,z4]),(0,[z811,z0,z1,z2,z3,z4]),(0,[z25,z0,z1,z26,z35,z3]),(0,[z110,z0,z1,z2,z3,z240]),(0,[z0,z1,z812,z2,z3,z4])]],
   [[(0,[z0,z1,z85,z3,z4,z6]),(0,[z0,z1,z813,z2,z4,z6]),(0,[z25,z0,z1,z95,z3,z6]),(0,[z11,z0,z1,z35,z3,z4]),(0,[z0,z2,z814,z3,z4,z6]),(0,[z230,z0,z1,z35,z3,z4]),(0,[z25,z0,z1,z736,z3,z6])],[(0,[z815,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z816,z4,z6]),(0,[z132,z0,z1,z129,z2,z4])],[(0,[z0,z1,z817,z3,z4,z6]),(0,[z0,z1,z2,z818,z4,z6]),(1,[z0,z1,z35,z133,z4]),(0,[z227,z0,z1,z2,z133,z4]),(1,[z102,z1,z2,z29,z6])],[(0,[z0,z1,z439,z522,z3,z6]),(0,[z819,z0,z1,z2,z3,z6]),(0,[z91,z1,z481,z2,z3,z4]),(0,[z93,z0,z1,z35,z3,z4]),(0,[z0,z1,z820,z3,z4,z124])],[(0,[z98,z0,z2,z3,z4,z6]),(0,[z0,z1,z35,z142,z3,z4]),(0,[z0,z1,z2,z821,z3,z4])],[(0,[z387,z236,z0,z1,z3,z4]),(0,[z0,z1,z35,z275,z3,z4]),(1,[z1,z2,z3,z793,z6])],[(0,[z0,z2,z255,z822,z3,z4]),(0,[z237,z546,z1,z2,z3,z4])],[(0,[z0,z1,z2,z823,z3,z4]),(0,[z0,z1,z824,z3,z4,z6])]],
   [[(0,[z0,z1,z35,z2,z3,z4]),(0,[z825,z0,z1,z2,z3,z4]),(0,[z1,z2,z14,z826,z4,z6]),(0,[z54,z1,z2,z338,z4,z6]),(0,[z0,z1,z129,z239,z35,z4]),(0,[z0,z1,z827,z3,z4,z6]),(0,[z828,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z3,z829,z6]),(0,[z0,z1,z2,z830,z4,z6]),(0,[z101,z1,z2,z17,z3,z4]),(0,[z25,z0,z1,z26,z3,z118]),(0,[z0,z1,z2,z3,z4,z124])],[(0,[z0,z1,z831,z3,z4,z6]),(0,[z832,z0,z1,z2,z4,z6]),(0,[z0,z833,z2,z3,z4,z6])],[(0,[z236,z0,z1,z439,z3,z6]),(0,[z0,z1,z2,z834,z3,z4]),(0,[z835,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z3,z4,z836]),(0,[z0,z837,z2,z3,z4,z6]),(0,[z110,z137,z0,z1,z2,z3])],[(0,[z236,z370,z0,z1,z3,z6]),(0,[z0,z1,z838,z2,z3,z4]),(0,[z0,z1,z2,z839,z4,z6])],[(0,[z227,z0,z1,z35,z3,z4]),(0,[z840,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z841,z3,z4]),(0,[z132,z767,z0,z1,z2,z4])],[(0,[z43,z0,z1,z52,z3,z4])]],
   [[(0,[z54,z0,z1,z2,z45,z6]),(0,[z0,z1,z35,z555,z3,z4])],[(0,[z0,z1,z842,z2,z3,z4]),(0,[z370,z0,z1,z36,z2,z3]),(0,[z0,z1,z843,z2,z4,z6]),(0,[z0,z22,z1,z52,z3,z4]),(0,[z0,z1,z322,z186,z3,z4])],[(0,[z38,z1,z133,z68,z4,z6]),(0,[z11,z0,z1,z180,z3,z4])],[(0,[z0,z1,z844,z3,z4,z6]),(0,[z21,z0,z1,z85,z3,z4]),(0,[z0,z1,z35,z174,z3,z4])],[(0,[z0,z1,z2,z3,z4,z845]),(0,[z42,z43,z37,z2,z3,z4]),(0,[z0,z126,z2,z3,z69,z6]),(0,[z0,z1,z56,z3,z4,z309]),(0,[z0,z1,z26,z3,z6,z278])],[(0,[z0,z1,z2,z3,z4,z846]),(0,[z213,z0,z1,z35,z3,z4])],[(0,[z42,z434,z2,z3,z4,z6]),(0,[z0,z1,z35,z3,z4,z335]),(0,[z0,z1,z847,z3,z4,z6])],[(0,[z0,z1,z2,z848,z4,z6]),(0,[z0,z1,z35,z3,z4,z256])]],
   [[(0,[z0,z1,z293,z35,z3,z4]),(0,[z0,z1,z2,z254,z4,z6]),(0,[z0,z1,z2,z3,z4,z849]),(0,[z0,z1,z361,z35,z3,z4]),(0,[z0,z1,z35,z395,z3,z4]),(0,[z0,z1,z35,z143,z3,z4])],[(0,[z0,z1,z2,z850,z4,z6]),(0,[z0,z1,z39,z419,z3,z4]),(0,[z31,z1,z537,z2,z4,z6]),(0,[z43,z27,z0,z1,z2,z4]),(0,[z0,z1,z2,z180,z3,z4]),(0,[z0,z1,z851,z3,z4,z6]),(0,[z0,z1,z35,z551,z3,z4])],[(0,[z43,z111,z1,z2,z3,z134]),(0,[z43,z0,z1,z50,z3,z4]),(0,[z0,z1,z35,z64,z3,z4]),(0,[z43,z852,z0,z1,z2,z3])],[(0,[z0,z1,z2,z853,z4,z6]),(0,[z0,z2,z854,z3,z4,z6]),(0,[z1,z2,z14,z563,z4,z6]),(0,[z0,z1,z2,z3,z4,z855]),(0,[z0,z1,z35,z3,z4,z66])],[(0,[z0,z1,z856,z3,z4,z6]),(0,[z387,z370,z0,z1,z2,z3]),(0,[z43,z0,z1,z85,z3,z4]),(0,[z614,z0,z1,z35,z3,z4]),(0,[z0,z1,z2,z857,z3,z4]),(0,[z0,z1,z736,z3,z4,z6])],[(0,[z0,z858,z1,z2,z3,z4]),(0,[z111,z27,z1,z2,z6,z134]),(0,[z0,z1,z2,z859,z3,z6]),(0,[z0,z1,z860,z3,z4,z6]),(0,[z0,z1,z2,z861,z3,z4]),(0,[z96,z0,z1,z195,z175,z4])],[(0,[z0,z1,z2,z83,z305,z3]),(0,[z43,z12,z1,z39,z3,z4]),(0,[z0,z1,z2,z3,z600,z70]),(0,[z0,z22,z1,z85,z3,z4]),(0,[z0,z1,z862,z3,z4,z6]),(0,[z0,z298,z2,z3,z4,z65])],[(0,[z0,z1,z863,z3,z4,z6])]],
   [[(0,[z43,z0,z1,z183,z2,z4]),(0,[z111,z1,z2,z3,z6,z134]),(0,[z0,z1,z864,z2,z3,z4]),(0,[z0,z1,z2,z3,z865,z4]),(0,[z767,z0,z1,z2,z186,z4])],[(0,[z0,z1,z2,z3,z4,z866]),(0,[z0,z1,z813,z35,z2,z4]),(0,[z43,z0,z1,z564,z3,z4])],[(0,[z0,z1,z35,z2,z133,z4]),(0,[z0,z867,z1,z2,z3,z4])],[(0,[z0,z1,z55,z3,z4,z309])],[(0,[z98,z0,z1,z35,z3,z4]),(0,[z0,z1,z50,z3,z4,z6]),(0,[z102,z1,z35,z2,z3,z4]),(0,[z260,z150,z1,z2,z3,z4]),(1,[z0,z868,z1,z2,z6]),(0,[z0,z1,z56,z186,z4,z57])],[(0,[z266,z0,z1,z2,z83,z6]),(0,[z0,z1,z869,z3,z4,z6]),(0,[z0,z1,z35,z2,z3,z121])],[(0,[z0,z1,z727,z239,z4,z6])],[(0,[z0,z1,z2,z3,z870,z6]),(0,[z0,z1,z812,z3,z4,z124])]],
   [[(0,[z871,z0,z2,z3,z4,z6]),(0,[z28,z1,z2,z15,z3,z6]),(0,[z0,z1,z35,z493,z3,z4]),(0,[z21,z0,z477,z2,z3,z4]),(0,[z0,z1,z35,z2,z3,z872])],[(0,[z0,z1,z2,z3,z4,z873]),(0,[z656,z31,z1,z2,z4,z6]),(0,[z43,z54,z1,z2,z14,z4]),(0,[z0,z1,z289,z35,z3,z4])],[(0,[z0,z1,z2,z874,z3,z4]),(0,[z0,z1,z875,z3,z4,z6]),(0,[z0,z1,z876,z3,z4,z6]),(0,[z0,z1,z195,z35,z3,z4]),(0,[z0,z1,z2,z201,z3,z4]),(0,[z0,z1,z812,z29,z3,z4]),(0,[z0,z1,z820,z3,z4,z6])],[(0,[z387,z0,z1,z522,z3,z4]),(0,[z0,z1,z877,z3,z4,z6]),(0,[z98,z0,z35,z3,z4,z6]),(0,[z31,z0,z1,z2,z45,z6]),(0,[z0,z1,z2,z3,z878,z6]),(0,[z0,z144,z1,z781,z3,z4]),(0,[z879,z0,z1,z2,z3,z4])],[(0,[z0,z1,z35,z83,z3,z4]),(0,[z880,z0,z1,z2,z4,z6]),(0,[z28,z0,z1,z272,z3,z6])],[(0,[z11,z0,z142,z3,z4,z6]),(0,[z42,z162,z37,z2,z4,z6]),(0,[z0,z32,z84,z2,z4,z6])],[(0,[z0,z1,z36,z2,z3,z4]),(0,[z881,z0,z1,z2,z4,z6]),(0,[z266,z0,z2,z187,z4,z6]),(0,[z0,z1,z2,z882,z3,z4])],[(0,[z0,z1,z2,z883,z3,z6]),(0,[z0,z1,z2,z3,z884,z4]),(0,[z54,z117,z1,z2,z4,z6]),(0,[z0,z1,z2,z885,z4,z6]),(0,[z0,z1,z2,z886,z4,z6]),(0,[z0,z1,z179,z35,z3,z4]),(0,[z43,z795,z0,z1,z2,z3])]],
   [[(0,[z0,z1,z2,z3,z4,z6]),(0,[z11,z0,z155,z3,z4,z6]),(0,[z0,z1,z239,z545,z4,z6])],[(0,[z887,z0,z1,z3,z4,z6]),(1,[z0,z1,z35,z83,z3]),(0,[z0,z1,z55,z133,z4,z6]),(0,[z227,z0,z1,z2,z83,z3]),(0,[z0,z1,z2,z888,z3,z4]),(0,[z0,z1,z35,z445,z3,z4])],[(0,[z111,z1,z426,z2,z3,z6]),(0,[z148,z43,z0,z2,z188,z3]),(0,[z0,z1,z2,z889,z3,z4])],[(0,[z408,z0,z1,z35,z3,z4]),(0,[z0,z1,z2,z890,z3,z4]),(0,[z43,z0,z1,z2,z254,z4]),(0,[z0,z1,z35,z274,z3,z4]),(0,[z0,z345,z1,z35,z3,z4])],[(0,[z0,z1,z35,z399,z3,z4]),(0,[z0,z1,z272,z3,z4,z6])],[(0,[z0,z1,z891,z3,z4,z6]),(0,[z0,z1,z35,z207,z3,z4]),(0,[z25,z0,z1,z26,z201,z3])],[(0,[z0,z1,z2,z3,z892,z6]),(1,[z98,z0,z35,z3,z4]),(0,[z0,z2,z893,z3,z4,z6]),(0,[z54,z355,z1,z2,z4,z6]),(0,[z43,z0,z1,z591,z3,z4])],[(0,[z0,z1,z2,z894,z3,z4])]],
   [[(0,[z895,z0,z1,z2,z4,z6]),(0,[z0,z1,z896,z3,z4,z6]),(0,[z897,z0,z1,z2,z3,z6]),(0,[z227,z506,z0,z1,z2,z3]),(0,[z208,z0,z1,z35,z2,z3]),(0,[z28,z1,z35,z2,z15,z3]),(0,[z11,z0,z35,z155,z3,z4]),(0,[z0,z1,z2,z898,z4,z6]),(0,[z0,z1,z2,z3,z4,z899]),(0,[z96,z0,z1,z195,z4,z6]),(0,[z0,z1,z35,z2,z3,z878]),(0,[z43,z0,z1,z272,z3,z4])],[(0,[z227,z0,z1,z55,z3,z4]),(0,[z28,z0,z1,z35,z200,z3]),(0,[z1,z2,z900,z3,z4,z99])],[(0,[z0,z1,z2,z3,z901,z6]),(0,[z902,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z903,z3,z4])],[(0,[z0,z1,z2,z904,z4,z6]),(0,[z905,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z906,z4,z6])],[(0,[z370,z0,z1,z35,z2,z3]),(0,[z0,z105,z560,z3,z4,z6]),(0,[z38,z1,z68,z3,z4,z6]),(0,[z907,z0,z1,z2,z4,z6]),(0,[z1,z2,z908,z3,z4,z6]),(0,[z852,z0,z1,z2,z3,z6]),(0,[z0,z1,z272,z3,z4,z57])],[(0,[z12,z1,z710,z3,z4,z6]),(0,[z1,z2,z826,z4,z192,z6]),(0,[z0,z1,z35,z554,z3,z4])],[(0,[z0,z1,z909,z3,z4,z6]),(0,[z0,z1,z2,z29,z6,z543]),(0,[z910,z0,z1,z2,z3,z6])],[(0,[z0,z1,z195,z3,z90,z4])]],
   [[(0,[z38,z1,z83,z68,z3,z6]),(0,[z43,z16,z0,z1,z2,z3]),(0,[z0,z1,z2,z911,z3,z4]),(0,[z912,z0,z1,z2,z3,z4])],[(0,[z42,z370,z37,z2,z3,z6]),(0,[z98,z0,z35,z68,z3,z4]),(0,[z0,z729,z51,z3,z4,z6]),(0,[z0,z1,z2,z913,z3,z4]),(0,[z43,z0,z126,z2,z3,z69]),(0,[z25,z43,z0,z1,z26,z3]),(0,[z101,z1,z60,z2,z3,z4]),(0,[z0,z1,z797,z35,z3,z4]),(0,[z0,z1,z2,z29,z6,z103]),(0,[z0,z1,z2,z3,z4,z914])],[(0,[z0,z1,z2,z3,z915,z6]),(0,[z0,z1,z2,z916,z4,z6]),(0,[z0,z144,z684,z3,z4,z6]),(0,[z0,z1,z2,z3,z917,z6]),(0,[z475,z0,z1,z35,z3,z4]),(0,[z43,z0,z1,z322,z3,z4])],[(0,[z42,z522,z37,z3,z4,z6]),(0,[z918,z0,z2,z3,z4,z6]),(0,[z111,z1,z2,z3,z6,z543]),(0,[z0,z1,z919,z3,z4,z6]),(0,[z0,z1,z2,z3,z920,z4]),(0,[z0,z1,z195,z3,z865,z4]),(0,[z193,z0,z298,z2,z3,z4])],[(0,[z0,z144,z567,z3,z4,z6]),(0,[z0,z22,z2,z3,z4,z65]),(0,[z0,z1,z239,z90,z34,z4]),(0,[z0,z1,z55,z3,z4,z118])],[(0,[z12,z1,z39,z3,z4,z6]),(0,[z16,z0,z1,z2,z254,z6]),(0,[z0,z1,z295,z35,z3,z4]),(0,[z0,z1,z2,z3,z306,z70])],[(0,[z921,z0,z1,z2,z3,z4]),(0,[z0,z1,z35,z3,z4,z596]),(0,[z11,z43,z0,z51,z3,z4]),(0,[z0,z2,z188,z774,z3,z6])],[(0,[z0,z1,z2,z3,z922,z6]),(0,[z0,z1,z2,z923,z4,z6]),(0,[z0,z1,z35,z3,z865,z4]),(0,[z0,z1,z924,z2,z3,z4])]],
   [[(0,[z31,z0,z1,z322,z4,z6])],[(0,[z0,z1,z2,z925,z3,z4]),(0,[z310,z0,z1,z2,z674,z6]),(0,[z0,z1,z52,z3,z4,z6]),(0,[z0,z1,z272,z3,z306,z70])],[(0,[z0,z1,z926,z3,z4,z6]),(0,[z0,z1,z35,z39,z3,z4]),(0,[z0,z126,z35,z2,z3,z69]),(0,[z407,z0,z1,z2,z3,z652])],[(0,[z38,z187,z68,z3,z4,z6]),(0,[z1,z35,z39,z149,z3,z4]),(0,[z1,z2,z14,z3,z45,z6]),(0,[z91,z1,z2,z149,z3,z4]),(0,[z0,z1,z927,z3,z4,z6])],[(0,[z102,z1,z2,z3,z4,z6]),(0,[z1,z2,z15,z3,z582,z6]),(0,[z928,z1,z2,z3,z4,z6]),(0,[z0,z298,z1,z35,z3,z4]),(0,[z0,z1,z2,z186,z545,z4])],[(0,[z0,z1,z35,z655,z3,z4]),(0,[z215,z0,z1,z2,z4,z6]),(0,[z244,z0,z1,z35,z3,z4])],[(0,[z0,z1,z929,z3,z4,z6]),(0,[z0,z1,z2,z3,z930,z6]),(0,[z0,z1,z100,z3,z4,z256]),(0,[z485,z0,z1,z35,z3,z4]),(0,[z43,z102,z1,z2,z3,z4]),(0,[z0,z1,z812,z3,z4,z6]),(0,[z754,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z931]),(0,[z0,z932,z2,z3,z4,z6]),(0,[z933,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z934,z2,z3,z4,z6])],[(0,[z0,z1,z2,z935,z3,z6]),(0,[z0,z1,z35,z2,z83,z3]),(0,[z54,z0,z1,z2,z4,z124]),(0,[z43,z28,z1,z2,z15,z3]),(0,[z0,z1,z55,z3,z4,z256]),(0,[z0,z1,z26,z35,z3,z4])],[(0,[z0,z713,z2,z3,z4,z6]),(0,[z42,z11,z0,z35,z3,z4]),(0,[z936,z0,z1,z2,z3,z4]),(0,[z91,z1,z2,z900,z3,z4]),(0,[z0,z1,z2,z3,z937,z4]),(0,[z512,z0,z1,z35,z3,z4]),(0,[z1,z35,z2,z681,z3,z4]),(0,[z102,z1,z2,z29,z4,z6])],[(0,[z0,z1,z2,z3,z938,z6]),(0,[z0,z1,z2,z3,z4,z939])],[(0,[z370,z0,z1,z522,z3,z6]),(0,[z940,z1,z2,z3,z4,z6])],[(0,[z91,z1,z2,z3,z4,z99]),(0,[z1,z2,z17,z900,z3,z4]),(0,[z0,z1,z941,z2,z3,z6])],[(1,[z1,z2,z826,z4,z6]),(0,[z0,z479,z1,z35,z3,z4]),(0,[z0,z1,z2,z175,z3,z4]),(0,[z25,z0,z1,z26,z3,z6]),(0,[z137,z0,z1,z2,z644,z3])],[(0,[z0,z1,z2,z3,z4,z942]),(0,[z266,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z943]),(0,[z28,z1,z2,z67,z3,z6]),(0,[z0,z1,z2,z3,z4,z944]),(0,[z148,z0,z2,z774,z3,z6]),(0,[z0,z1,z35,z2,z785,z4])]],
   [[(0,[z0,z1,z945,z2,z3,z4]),(0,[z0,z1,z2,z946,z4,z6]),(0,[z0,z1,z2,z947,z4,z6]),(0,[z0,z1,z35,z670,z3,z4]),(0,[z0,z1,z77,z35,z3,z4])],[(0,[z43,z266,z0,z1,z2,z4]),(0,[z0,z1,z35,z2,z3,z45]),(0,[z148,z0,z575,z2,z3,z6]),(0,[z148,z0,z2,z188,z3,z6]),(0,[z0,z1,z56,z35,z3,z4])],[(0,[z0,z1,z948,z2,z4,z6]),(0,[z949,z0,z1,z2,z3,z4]),(0,[z31,z208,z1,z2,z192,z6]),(0,[z31,z0,z1,z239,z35,z4]),(0,[z0,z1,z950,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z124]),(0,[z0,z1,z2,z3,z234,z4]),(0,[z412,z0,z1,z322,z3,z4])],[(0,[z0,z1,z2,z951,z4,z6]),(0,[z0,z1,z2,z952,z3,z6]),(0,[z0,z1,z35,z154,z3,z4])],[(0,[z266,z0,z1,z35,z68,z4]),(0,[z0,z1,z2,z953,z4,z6]),(0,[z954,z0,z1,z2,z3,z6]),(0,[z58,z0,z1,z2,z5,z6]),(0,[z54,z1,z2,z826,z4,z6]),(0,[z16,z0,z1,z2,z3,z6]),(0,[z0,z1,z35,z3,z229,z4]),(0,[z0,z1,z2,z3,z4,z955]),(0,[z956,z0,z1,z2,z3,z6]),(0,[z0,z1,z727,z34,z4,z6]),(0,[z0,z1,z2,z957,z4,z6])],[(0,[z0,z1,z2,z3,z4,z958]),(0,[z387,z0,z1,z439,z2,z3]),(0,[z1,z2,z959,z3,z4,z6]),(0,[z102,z1,z2,z29,z6,z103]),(0,[z0,z868,z1,z2,z4,z6])],[(0,[z0,z1,z35,z687,z3,z4]),(0,[z0,z1,z35,z200,z3,z4]),(0,[z960,z0,z1,z2,z3,z4]),(0,[z0,z1,z797,z2,z3,z4])],[(0,[z12,z1,z291,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z961]),(0,[z148,z0,z35,z2,z188,z3])]],
   [[(0,[z162,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z962,z3,z6]),(0,[z0,z1,z2,z3,z4,z963]),(0,[z0,z1,z2,z3,z4,z964]),(0,[z216,z0,z1,z129,z2,z4]),(0,[z0,z1,z35,z2,z29,z103]),(0,[z0,z1,z2,z3,z652,z70])],[(0,[z98,z0,z2,z133,z4,z6]),(0,[z0,z1,z664,z35,z3,z4]),(0,[z0,z1,z2,z3,z4,z965]),(0,[z203,z1,z2,z17,z254,z4]),(0,[z203,z546,z1,z2,z3,z4]),(0,[z966,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z967,z3,z4])],[(0,[z968,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z969,z3,z4])],[(0,[z0,z1,z2,z3,z4,z970]),(0,[z42,z37,z35,z2,z3,z4]),(0,[z971,z0,z1,z2,z3,z4]),(0,[z11,z81,z0,z51,z3,z4]),(0,[z0,z1,z368,z3,z4,z118])],[(0,[z43,z0,z2,z187,z3,z4]),(0,[z43,z0,z1,z2,z133,z4]),(0,[z0,z1,z2,z29,z629,z6]),(0,[z203,z496,z1,z2,z3,z4]),(0,[z0,z1,z2,z972,z4,z6])],[(0,[z0,z1,z2,z973,z4,z6]),(0,[z98,z0,z55,z3,z4,z6]),(0,[z0,z1,z974,z3,z4,z6]),(0,[z0,z1,z100,z35,z3,z4])],[(0,[z0,z1,z183,z36,z2,z4]),(0,[z0,z1,z2,z3,z4,z975]),(0,[z266,z0,z1,z2,z305,z4]),(0,[z21,z0,z2,z255,z3,z4]),(0,[z0,z1,z334,z35,z3,z4]),(0,[z0,z1,z2,z143,z4,z57]),(0,[z767,z0,z1,z2,z4,z6])],[(0,[z0,z1,z522,z35,z3,z4]),(0,[z28,z0,z1,z2,z157,z6]),(0,[z43,z0,z1,z2,z3,z121])]],
   [[(0,[z98,z0,z2,z83,z3,z6]),(0,[z82,z0,z1,z35,z3,z4]),(0,[z0,z868,z1,z2,z6,z103])],[(0,[z42,z236,z37,z3,z4,z6]),(0,[z98,z12,z0,z3,z4,z6]),(0,[z506,z266,z0,z1,z2,z6]),(0,[z0,z1,z35,z3,z4,z525])],[(0,[z31,z111,z1,z2,z29,z6]),(0,[z976,z0,z1,z2,z3,z4]),(0,[z0,z458,z1,z35,z3,z4]),(0,[z504,z0,z1,z2,z3,z4]),(0,[z0,z1,z35,z3,z372,z4]),(0,[z0,z1,z797,z3,z4,z6]),(0,[z977,z1,z2,z3,z4,z6])],[(0,[z31,z519,z1,z2,z4,z6]),(0,[z43,z0,z1,z153,z3,z4]),(0,[z260,z0,z1,z85,z3,z4]),(1,[z0,z729,z3,z4,z6])],[(0,[z0,z1,z522,z708,z3,z4]),(0,[z0,z1,z2,z978,z3,z4]),(0,[z31,z0,z1,z2,z4,z124]),(0,[z11,z0,z144,z35,z3,z4])],[(0,[z0,z1,z35,z68,z3,z4]),(0,[z0,z2,z305,z187,z3,z4]),(0,[z101,z1,z35,z39,z3,z4]),(0,[z0,z979,z2,z3,z4,z6]),(0,[z0,z126,z2,z774,z3,z6]),(0,[z0,z1,z980,z2,z3,z4]),(0,[z0,z1,z35,z200,z3,z107])],[(0,[z0,z1,z68,z419,z3,z4]),(0,[z215,z0,z1,z35,z2,z4]),(0,[z0,z1,z2,z981,z3,z6]),(1,[z0,z1,z736,z3,z6]),(0,[z0,z1,z35,z2,z885,z4]),(0,[z0,z1,z35,z49,z3,z4]),(0,[z767,z0,z1,z2,z4,z57])],[(0,[z11,z0,z1,z419,z3,z4]),(0,[z0,z2,z982,z3,z4,z6]),(0,[z0,z1,z983,z2,z3,z4]),(0,[z984,z0,z1,z2,z4,z6]),(0,[z0,z1,z35,z128,z3,z4]),(0,[z0,z868,z1,z2,z29,z6])]],
   [[(0,[z0,z1,z183,z2,z4,z6]),(0,[z98,z0,z2,z305,z3,z4]),(0,[z0,z144,z1,z35,z3,z4]),(0,[z43,z0,z1,z35,z3,z4])],[(0,[z42,z439,z37,z2,z3,z6]),(0,[z0,z1,z2,z985,z4,z6]),(0,[z0,z1,z35,z560,z3,z4]),(0,[z0,z1,z2,z986,z3,z4]),(0,[z987,z0,z1,z2,z3,z4]),(0,[z0,z1,z797,z3,z4,z66]),(0,[z43,z715,z0,z1,z2,z4])],[(0,[z988,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z989,z6]),(0,[z0,z1,z2,z990,z3,z4]),(1,[z1,z2,z900,z3,z4]),(1,[z0,z2,z822,z3,z4])],[(0,[z0,z991,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z992,z4]),(0,[z43,z0,z1,z2,z157,z4]),(0,[z993,z0,z1,z3,z4,z6]),(0,[z43,z215,z0,z1,z2,z4]),(0,[z0,z576,z2,z255,z3,z4]),(1,[z0,z1,z797,z3,z4])],[(0,[z0,z1,z994,z3,z4,z6]),(0,[z506,z0,z2,z187,z3,z6]),(0,[z0,z1,z85,z3,z4,z99])],[(0,[z0,z35,z2,z187,z3,z4]),(0,[z196,z0,z1,z2,z13,z4]),(0,[z0,z1,z2,z3,z995,z4])],[(0,[z236,z0,z1,z183,z4,z6]),(0,[z370,z0,z1,z183,z2,z6]),(0,[z0,z1,z996,z3,z4,z6]),(0,[z0,z1,z2,z419,z3,z4]),(0,[z0,z801,z1,z35,z3,z4]),(0,[z0,z1,z2,z997,z3,z6]),(0,[z194,z0,z553,z2,z4,z6]),(0,[z203,z1,z2,z900,z3,z4])],[(0,[z31,z1,z2,z826,z4,z6]),(0,[z0,z1,z2,z3,z793,z6]),(0,[z0,z1,z35,z516,z3,z4])]],
   [[(0,[z0,z1,z522,z3,z4,z734]),(0,[z38,z227,z1,z68,z3,z4]),(0,[z266,z0,z1,z35,z2,z4]),(0,[z0,z1,z35,z609,z3,z4]),(0,[z0,z1,z2,z3,z4,z998]),(0,[z999,z1,z2,z3,z4,z6]),(0,[z0,z1,z35,z200,z3,z130])],[(0,[z1000,z1,z2,z3,z4,z6])],[(0,[z28,z459,z1,z2,z3,z6]),(0,[z0,z1,z239,z3,z90,z4]),(0,[z196,z0,z1,z322,z3,z4])],[(0,[z0,z1,z1001,z3,z4,z6]),(0,[z23,z0,z1,z35,z3,z4]),(0,[z0,z1,z239,z34,z4,z6]),(0,[z0,z1,z195,z239,z35,z4])],[(0,[z0,z144,z105,z3,z4,z256]),(0,[z0,z1,z1002,z3,z4,z6]),(1,[z0,z2,z774,z3,z6]),(0,[z0,z1,z119,z2,z3,z130])],[],[(0,[z98,z266,z0,z2,z4,z6])],[(0,[z0,z1,z522,z36,z3,z4]),(0,[z651,z11,z0,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z309])]],
   [[(0,[z0,z1,z2,z1003,z4,z6]),(0,[z1004,z0,z1,z2,z3,z6])],[(0,[z162,z0,z1,z35,z2,z4]),(0,[z38,z1,z35,z68,z3,z4]),(0,[z0,z1,z35,z608,z3,z4]),(0,[z1005,z0,z1,z2,z3,z4]),(0,[z1,z2,z1006,z3,z4,z6])],[(0,[z111,z1,z2,z3,z793,z6]),(1,[z111,z1,z2,z157,z6]),(0,[z0,z22,z152,z2,z3,z4]),(0,[z0,z144,z1,z180,z3,z4]),(0,[z0,z1,z56,z3,z4,z6]),(0,[z1007,z0,z1,z2,z3,z4])],[(0,[z11,z0,z729,z3,z4,z6]),(0,[z0,z22,z2,z155,z3,z4]),(0,[z0,z1,z195,z4,z429,z6]),(0,[z0,z1,z1008,z2,z4,z6])],[(0,[z0,z1,z35,z347,z3,z4]),(0,[z1009,z0,z1,z2,z3,z6]),(0,[z0,z2,z898,z3,z4,z6]),(0,[z0,z1,z200,z3,z234,z107]),(0,[z0,z1,z35,z2,z3,z938])],[(0,[z0,z1,z1010,z2,z4,z6]),(0,[z0,z1,z2,z826,z4,z6]),(0,[z0,z1,z2,z718,z4,z6]),(0,[z0,z1,z2,z3,z4,z1011]),(0,[z0,z144,z105,z279,z3,z4])],[(0,[z42,z713,z2,z3,z4,z6]),(0,[z0,z1,z322,z186,z4,z57])],[(0,[z0,z1,z436,z35,z3,z4]),(0,[z0,z1,z35,z242,z3,z4]),(0,[z43,z0,z1,z100,z3,z4]),(0,[z43,z0,z1,z239,z34,z4]),(0,[z96,z0,z1,z195,z4,z309]),(0,[z0,z1,z368,z35,z3,z4])]],
   [[(0,[z0,z2,z187,z3,z4,z6]),(0,[z0,z1,z1012,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1013,z4]),(0,[z1014,z0,z1,z2,z3,z6]),(0,[z754,z0,z1,z2,z3,z306])],[(0,[z0,z1,z1015,z2,z3,z4]),(0,[z0,z1,z35,z133,z3,z4]),(0,[z0,z1,z2,z3,z872,z6]),(0,[z0,z2,z898,z190,z4,z6]),(0,[z1016,z0,z1,z2,z3,z4])],[(0,[z42,z37,z2,z3,z4,z6]),(0,[z12,z1,z39,z419,z3,z4]),(0,[z203,z1,z85,z17,z3,z4]),(0,[z310,z58,z0,z1,z2,z6]),(0,[z310,z0,z868,z1,z2,z6])],[(0,[z0,z1,z2,z3,z1017,z6]),(0,[z1018,z0,z1,z2,z3,z4]),(0,[z0,z1,z1019,z2,z3,z4]),(0,[z102,z0,z1,z2,z29,z6]),(0,[z58,z102,z1,z2,z4,z6])],[(0,[z43,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z133,z4,z6]),(0,[z31,z1,z2,z45,z192,z6]),(0,[z0,z1,z33,z35,z3,z4]),(0,[z0,z1,z2,z1020,z3,z4]),(0,[z0,z1,z2,z1021,z3,z4])],[(0,[z0,z1022,z2,z3,z4,z6]),(0,[z0,z1,z100,z3,z4,z6]),(0,[z0,z2,z822,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1023])],[(0,[z1024,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1025]),(0,[z1026,z1,z2,z3,z4,z6]),(0,[z0,z1,z239,z35,z34,z4]),(0,[z43,z0,z1,z677,z3,z4])]],
   [[(0,[z0,z1,z522,z3,z4,z6]),(0,[z387,z0,z1,z183,z2,z4]),(0,[z0,z2,z1027,z3,z4,z6]),(0,[z0,z1,z1028,z3,z4,z6]),(0,[z1,z2,z3,z793,z4,z6]),(0,[z0,z1,z729,z3,z4,z6]),(0,[z1029,z1,z2,z3,z4,z6])],[(0,[z921,z236,z0,z1,z3,z4]),(0,[z0,z1,z183,z35,z2,z4]),(0,[z0,z1030,z2,z3,z4,z6])],[(0,[z0,z1,z439,z2,z3,z6]),(1,[z31,z1,z2,z45,z6])],[(0,[z0,z801,z1,z2,z3,z4]),(0,[z43,z0,z1,z2,z83,z3]),(0,[z0,z1,z623,z35,z3,z4]),(0,[z0,z1,z1031,z3,z4,z6]),(0,[z43,z0,z32,z2,z190,z4])],[(0,[z0,z1,z2,z83,z3,z6]),(0,[z0,z1,z1032,z3,z4,z6]),(0,[z301,z0,z1,z52,z3,z4])],[(0,[z43,z236,z0,z1,z3,z4]),(0,[z203,z1,z2,z17,z3,z121])],[(0,[z42,z36,z37,z2,z3,z4]),(0,[z236,z0,z1,z36,z3,z4]),(0,[z98,z227,z0,z2,z3,z4]),(0,[z0,z1,z2,z1033,z3,z4]),(0,[z136,z0,z1,z272,z3,z4])],[(0,[z0,z1,z35,z171,z3,z4]),(0,[z0,z1,z317,z35,z3,z4]),(0,[z513,z0,z1,z35,z3,z4]),(0,[z0,z2,z774,z3,z4,z6]),(0,[z0,z1,z2,z822,z3,z4]),(0,[z0,z1,z239,z35,z545,z4]),(0,[z0,z287,z1,z2,z3,z4]),(0,[z196,z132,z0,z1,z2,z4])]],
   [[(0,[z1034,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1035]),(0,[z0,z1036,z2,z3,z4,z6])],[(0,[z162,z0,z1,z36,z2,z4]),(0,[z0,z1,z2,z3,z1037,z6])],[(0,[z0,z1,z1038,z2,z3,z6]),(0,[z0,z1,z2,z3,z1039,z6]),(0,[z0,z1,z35,z20,z3,z4]),(0,[z1040,z0,z1,z2,z3,z4]),(0,[z0,z1,z1041,z3,z4,z6])],[(0,[z0,z1,z346,z35,z3,z4]),(0,[z1,z2,z1042,z3,z4,z6]),(0,[z0,z1,z2,z3,z1043,z6]),(0,[z0,z1,z2,z3,z4,z1044])],[(1,[z1,z710,z3,z4,z6]),(0,[z0,z1,z2,z305,z3,z4]),(0,[z0,z144,z1,z419,z3,z4]),(0,[z0,z1,z200,z578,z3,z6]),(0,[z0,z1,z2,z1045,z4,z6]),(0,[z0,z1,z35,z3,z995,z4]),(1,[z0,z1,z812,z3,z4])],[(0,[z936,z236,z0,z1,z3,z4]),(0,[z506,z0,z1,z2,z3,z6]),(0,[z111,z1,z2,z3,z97,z6]),(0,[z412,z0,z1,z2,z351,z4]),(0,[z136,z0,z1,z2,z3,z240]),(0,[z43,z1,z2,z681,z3,z4])],[(0,[z0,z1,z2,z133,z83,z6]),(0,[z43,z0,z1,z394,z3,z4]),(0,[z0,z1,z1046,z3,z4,z6]),(0,[z0,z1,z35,z235,z3,z4])],[(0,[z0,z1,z1047,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z78]),(0,[z28,z92,z1,z2,z3,z6]),(0,[z203,z215,z1,z2,z17,z4]),(0,[z0,z1,z2,z1048,z4,z6]),(0,[z0,z1,z736,z2,z3,z6]),(0,[z0,z1,z35,z2,z3,z917])]],
   [[(0,[z0,z1,z1049,z3,z4,z6]),(0,[z0,z1,z2,z1050,z4,z6]),(0,[z0,z22,z52,z3,z4,z65]),(0,[z0,z1,z2,z3,z4,z118]),(0,[z0,z1,z35,z2,z957,z4])],[(0,[z0,z1,z2,z1051,z3,z4]),(0,[z0,z1,z2,z900,z3,z4]),(0,[z11,z0,z576,z35,z3,z4]),(0,[z1,z2,z1052,z3,z4,z6])],[(0,[z0,z1,z1053,z2,z3,z4]),(0,[z0,z22,z100,z3,z4,z65]),(0,[z1054,z0,z1,z2,z3,z4]),(0,[z43,z0,z1,z2,z29,z103])],[(0,[z43,z162,z0,z1,z2,z4]),(0,[z38,z266,z1,z68,z4,z6]),(0,[z0,z1,z2,z3,z1055,z6])],[(0,[z0,z1,z2,z1056,z4,z6]),(0,[z0,z1,z2,z3,z4,z1057]),(0,[z1058,z0,z1,z2,z3,z6]),(0,[z0,z1,z26,z3,z234,z4]),(0,[z0,z1,z1008,z35,z2,z4]),(0,[z0,z1,z2,z3,z94,z70])],[],[(0,[z0,z1,z2,z3,z1059,z6]),(0,[z1,z2,z710,z3,z4,z6]),(0,[z1,z2,z3,z826,z4,z6]),(0,[z1060,z0,z1,z2,z3,z4]),(0,[z0,z1,z35,z3,z4,z309])],[(0,[z31,z1,z2,z4,z629,z6]),(0,[z0,z32,z2,z190,z4,z6]),(0,[z504,z0,z1,z239,z34,z4])]],
   [[(0,[z0,z410,z1,z35,z3,z4]),(0,[z0,z1,z239,z35,z3,z4])],[(0,[z1061,z0,z1,z2,z4,z6]),(0,[z0,z32,z2,z898,z4,z6]),(0,[z1062,z1,z2,z3,z4,z6]),(0,[z1063,z0,z1,z2,z4,z6]),(0,[z96,z0,z1,z195,z35,z4]),(0,[z0,z1,z322,z3,z4,z70])],[(0,[z0,z1,z2,z1064,z4,z6]),(0,[z0,z1,z2,z3,z1065,z6]),(0,[z1066,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z1067])],[(0,[z0,z1,z35,z529,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1068]),(0,[z38,z506,z1,z68,z3,z6]),(0,[z1069,z0,z1,z2,z4,z6]),(0,[z9,z0,z1,z2,z3,z4])],[(0,[z11,z0,z180,z51,z3,z4])],[(0,[z0,z1,z35,z443,z3,z4]),(0,[z21,z0,z2,z822,z3,z4])],[(0,[z98,z43,z0,z2,z3,z4]),(0,[z27,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z1070,z6]),(0,[z0,z1,z1071,z3,z4,z6]),(0,[z203,z1,z50,z17,z3,z4]),(0,[z203,z16,z1,z2,z17,z3]),(0,[z43,z0,z1,z200,z3,z107]),(0,[z123,z0,z1,z314,z2,z3])]],
   [[(0,[z0,z144,z729,z3,z4,z6]),(0,[z43,z0,z144,z105,z3,z4]),(0,[z1072,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1073,z3,z4]),(0,[z0,z1,z368,z3,z4,z6])],[(0,[z42,z236,z0,z3,z4,z6]),(0,[z0,z1,z1074,z2,z3,z4]),(0,[z28,z313,z1,z2,z3,z6]),(0,[z0,z1,z35,z405,z3,z4]),(0,[z0,z1,z2,z3,z4,z1075])],[(0,[z236,z104,z0,z3,z4,z6]),(0,[z0,z1,z1076,z3,z4,z6]),(0,[z0,z1,z2,z1077,z4,z6]),(1,[z0,z1,z727,z4,z6]),(0,[z0,z1,z727,z3,z4,z6]),(0,[z0,z546,z1,z35,z3,z4])],[(0,[z0,z1,z35,z272,z3,z4]),(0,[z0,z1,z35,z73,z3,z4])],[(0,[z0,z1,z35,z133,z4,z6]),(0,[z12,z1,z39,z3,z4,z78]),(0,[z0,z1,z364,z35,z3,z4])],[(0,[z0,z1,z2,z1078,z4,z6]),(0,[z16,z0,z1,z35,z2,z3]),(0,[z0,z1,z26,z35,z200,z3]),(0,[z43,z0,z1,z56,z3,z4]),(0,[z110,z0,z1,z272,z3,z4])],[(0,[z236,z162,z0,z1,z4,z6]),(0,[z0,z1,z1079,z2,z4,z6]),(0,[z0,z1,z2,z3,z1080,z6]),(0,[z0,z1,z85,z17,z3,z4]),(0,[z11,z0,z35,z51,z3,z4]),(0,[z301,z0,z477,z2,z3,z4]),(0,[z0,z1,z1081,z3,z4,z6])],[(0,[z0,z1,z1082,z3,z4,z6]),(0,[z0,z2,z133,z187,z4,z6]),(0,[z506,z0,z1,z2,z133,z6]),(0,[z111,z1,z2,z157,z6,z134]),(0,[z1083,z0,z1,z2,z3,z4]),(0,[z102,z1,z2,z29,z3,z6])]],
   [[(0,[z1084,z0,z1,z2,z3,z4]),(0,[z227,z0,z1,z50,z3,z4]),(0,[z43,z208,z0,z1,z2,z3]),(0,[z1,z2,z3,z793,z6,z134]),(0,[z0,z1,z1085,z3,z4,z6]),(0,[z0,z1,z200,z3,z234,z4]),(0,[z764,z1,z35,z2,z3,z4]),(0,[z43,z0,z1,z797,z3,z4])],[(0,[z1086,z0,z1,z2,z3,z4]),(0,[z0,z22,z2,z822,z3,z4]),(0,[z0,z1,z35,z297,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1087]),(0,[z387,z0,z1,z2,z3,z4]),(0,[z31,z1,z2,z3,z45,z6]),(0,[z0,z1,z2,z617,z4,z57])],[(0,[z0,z1,z35,z463,z3,z4]),(0,[z42,z183,z37,z2,z4,z6]),(0,[z42,z387,z37,z2,z3,z4]),(0,[z43,z0,z1,z522,z3,z4]),(0,[z11,z388,z0,z3,z4,z6]),(0,[z0,z1,z35,z83,z3,z6]),(0,[z0,z1,z533,z35,z3,z4]),(0,[z0,z1,z35,z74,z3,z4]),(0,[z203,z1,z2,z17,z3,z4]),(0,[z43,z0,z1,z559,z3,z4])],[(0,[z0,z1,z1088,z3,z4,z6]),(0,[z12,z1,z35,z39,z3,z4]),(0,[z0,z1,z2,z1089,z3,z4]),(0,[z1090,z0,z1,z2,z3,z4]),(0,[z111,z0,z1,z272,z3,z6]),(0,[z1,z2,z15,z3,z793,z6]),(0,[z0,z144,z105,z3,z4,z6]),(0,[z310,z102,z1,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z1091]),(0,[z0,z1,z35,z322,z3,z4]),(0,[z0,z1,z736,z3,z107,z6]),(0,[z196,z0,z1,z2,z351,z4])],[(0,[z0,z1092,z2,z3,z4,z6])],[(0,[z227,z0,z2,z187,z3,z4]),(0,[z260,z0,z1,z35,z3,z4]),(0,[z0,z434,z1,z35,z3,z4]),(0,[z0,z1,z2,z1093,z3,z4]),(0,[z0,z1,z26,z3,z995,z4])]],
   [[(0,[z0,z1,z439,z36,z2,z3]),(0,[z0,z1,z2,z3,z1094,z6]),(0,[z11,z0,z53,z3,z4,z6]),(0,[z58,z0,z868,z1,z2,z6])],[(0,[z236,z0,z1,z35,z3,z4]),(0,[z0,z1,z1095,z3,z4,z6]),(0,[z1096,z0,z1,z2,z4,z6]),(0,[z1097,z0,z1,z2,z4,z6]),(0,[z1098,z1,z2,z3,z4,z6]),(0,[z0,z1099,z2,z3,z4,z6])],[(0,[z1100,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1101]),(0,[z0,z1,z2,z781,z3,z4]),(0,[z0,z1,z2,z3,z1102,z4]),(0,[z0,z1,z35,z610,z3,z4]),(0,[z0,z868,z1,z2,z3,z6])],[(0,[z0,z1,z401,z35,z3,z4]),(0,[z0,z1,z1103,z3,z4,z6]),(0,[z0,z2,z822,z3,z4,z65]),(0,[z21,z0,z1,z52,z3,z4]),(0,[z784,z1,z35,z2,z3,z4])],[(0,[z0,z1,z1104,z3,z4,z6]),(0,[z0,z1,z291,z35,z3,z4])],[(0,[z0,z1,z2,z3,z1105,z6]),(0,[z1,z2,z900,z3,z4,z6]),(0,[z43,z0,z1,z156,z3,z4]),(0,[z0,z1,z368,z3,z306,z70])],[(0,[z0,z1,z2,z3,z1106,z6]),(0,[z0,z1107,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1108,z6]),(0,[z111,z1,z2,z555,z3,z6]),(0,[z0,z1,z2,z3,z121,z6]),(0,[z0,z1,z1109,z3,z4,z6]),(0,[z0,z1,z35,z601,z3,z4])],[(0,[z38,z98,z68,z3,z4,z6]),(0,[z0,z1,z2,z157,z4,z6]),(0,[z0,z1,z2,z3,z1110,z4]),(0,[z0,z1,z35,z3,z4,z118])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 527) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 527).take 519) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1046).take 140) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1186)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [527, 519, 140] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 112).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 112).take 101).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 213).take 43).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [112, 101, 43] = true :=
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

end PEqualNP.Outside.L_meta_89868

theorem PEqualNP.Outside.L_meta_89868 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3934816256) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3934816256) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_89868.solve
