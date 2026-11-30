import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87381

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
  Nat.testBit (4008372928 * 2 ^ 32 + 4008241152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x100562be00e1b86c#64 ++ 0x040158af80386e1b#64 ++ 0xf44fe7fe11e3f8fe#64 ++ 0xfd13f9ff8478fe3f#64 : BitVec 256),
   (0x21930986c62c5b14#64 ++ 0x0864c261b18b16c5#64 ++ 0xfbb3198fee3c7f1f#64 ++ 0xfeecc663fb8f1fc7#64 : BitVec 256),
   (0x8c2c160b70368da0#64 ++ 0x230b0582dc0da368#64 ++ 0xdc3c1e0ff03f8fe3#64 ++ 0x770f0783fc0fe3f8#64 : BitVec 256),
   (0x0ec01d503b4006d8#64 ++ 0x43b007540ed001b6#64 ++ 0xafc01ff03fc00fff#64 ++ 0xebf007fc0ff003ff#64 : BitVec 256),
   (0x4f7aa0003d9b6000#64 ++ 0x93dea8000f66d800#64 ++ 0xffffe0003ffff003#64 ++ 0xbffff8000ffffc00#64 : BitVec 256),
   (0x4fffdfed80000001#64 ++ 0x13fff7fb60000000#64 ++ 0x4fffffffc0000003#64 ++ 0xd3fffffff0000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00801d50024006d8 0x40200754009001b6 0x00001ff000000ffc 0x400007fc000003ff

def z1 : W := mkw 0x0e40000039000000 0x039000000e400000 0xafc000003fc00003 0xabf000000ff00000

def z2 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0xf44fe7fe11e3f8fe 0xfd13f9ff8478fe3f

def z3 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0xfbb3198fee3c7f1f 0xfeecc663fb8f1fc7

def z4 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0xffffe0003ffff003 0xbffff8000ffffc00

def z5 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x4fffffffc0000003 0xd3fffffff0000000

def z6 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z7 : W := mkw 0x0001008600201804 0x0000402180080601 0xf003018e0020781e 0xfc00c06380081e07

def z8 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z9 : W := mkw 0x21920900c60c4310 0x08648240318310c4 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z10 : W := mkw 0x4f7a800000000000 0x13dea00000000000 0x4fffe00000000003 0x93fff80000000000

def z11 : W := mkw 0x4f7aa0103ddb6048 0x93dea8040f76d812 0xffffe7f03ffff8ff 0xfffff9fc0ffffe3f

def z12 : W := mkw 0xc13fc2afc0368921 0x304ff0abf00da248 0x503fe00fc03f8000 0x140ff803f00fe000

def z13 : W := mkw 0x200000127f6c5fdc 0x480000049fdb17f7 0xb00000003ffc7ffc 0x2c0000000fff1fff

def z14 : W := mkw 0x8ee81d417b160790 0x63ba07505ec581e4 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z15 : W := mkw 0x4eeddfed80000001 0x13bb77fb60000000 0x044cffffc0000000 0x41133ffff0000000

def z16 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0x2043e7fe01c078fc 0xc810f9ff80701e3f

def z17 : W := mkw 0x0c28000030120000 0x030a00000c048000 0xdc3c0000303f8003 0x370f00000c0fe000

def z18 : W := mkw 0xcf7eb60b7dbfeda0 0xb3dfad82df6ffb68 0xfffffe0fffffffe3 0xffffff83fffffff8

def z19 : W := mkw 0x0e40200039812000 0x039008000e604800 0xffcfe0003fe3f003 0xbff3f8000ff8fc00

def z20 : W := mkw 0x0000000039000000 0x000000000e400000 0xa00000003fc00000 0x280000000ff00000

def z21 : W := mkw 0x4ffabd503fdb66d8 0xd3feaf540ff6d9b6 0xfffffff03fffffff 0xfffffffc0fffffff

def z22 : W := mkw 0x0004021a00608868 0x000100868018221a 0xf44c07fe11e388fe 0xfd1301ff8478e23f

def z23 : W := mkw 0x000542ac00000000 0x000150ab00000000 0x444fe7fe00000002 0xd113f9ff80000000

def z24 : W := mkw 0x1000201200e1b86c 0x0400080480386e1b 0xb000000011e3f8fc 0x2c0000000478fe3f

def z25 : W := mkw 0x80855fefc0248da1 0x202157fbf0092368 0x00001fffc0000fe0 0x400007fff00003f8

def z26 : W := mkw 0x100542be0060986c 0x040150af8018261b 0x000007fe000008fc 0x400001ff8000023f

def z27 : W := mkw 0x5f7fe2be3dfbf86c 0x97dff8af8f7efe1b 0xffffe7fe3ffff8ff 0xfffff9ff8ffffe3f

def z28 : W := mkw 0x100562bc00c1b06c 0x040158af00306c1b 0x244fe7f011c3f0fc 0x8913f9fc0470fc3f

def z29 : W := mkw 0x4f7a80003d1a4000 0x93dea0000f469000 0x0bb000002e1c0001 0x02ec00000b870000

def z30 : W := mkw 0x4352a0000d896000 0x90d4a80003625800 0xfbf3e0002ffc7003 0xbefcf8000bff1c00

def z31 : W := mkw 0x8ec41f5b7b648ff8 0x63b107d6ded923fe 0xafc01fffffc00fff 0xebf007fffff003ff

def z32 : W := mkw 0x100562ae00a1b824 0x040158ab80286e09 0xf44fe00e11e3f002 0xbd13f8038478fc00

def z33 : W := mkw 0x100562ae00a1b824 0x040158ab80286e09 0xd40fe60e1023f8e2 0x7503f9838408fe38

def z34 : W := mkw 0x21920902c62c4b10 0x08648240b18b12c4 0xdbb0180fee3c0f03 0x76ec0603fb8f03c0

def z35 : W := mkw 0x0112000004084000 0x0044800001021000 0xfbb300002e3c7003 0xbeecc0000b8f1c00

def z36 : W := mkw 0x4e68a00039932000 0x939a28000e64c800 0x044ce00011c38000 0x011338000470e000

def z37 : W := mkw 0xa13f028fc43ed924 0x284fc0a3f10fb649 0x503f000fc03ff000 0x140fc003f00ffc00

def z38 : W := mkw 0x5f7fe2be00e1b86c 0x17dff8af80386e1b 0xffffe7fe11e3f8ff 0xfffff9ff8478fe3f

def z39 : W := mkw 0x0000001000400048 0x0000000400100012 0xa44007f011c008fe 0xe91001fc0470023f

def z40 : W := mkw 0x4fffdffdbb4006d9 0x53fff7ff6ed001b6 0xefffffffffc00fff 0xfbfffffffff003ff

def z41 : W := mkw 0x4fffffedbd9b6001 0x93fffffb6f66d800 0xfffffffffffff003 0xfffffffffffffc00

def z42 : W := mkw 0x0ec03d503fdb66d8 0xc3b00f540ff6d9b6 0xbfc01ff03fffffff 0xeff007fc0fffffff

def z43 : W := mkw 0x100562ae00a1b824 0x040158ab80286e09 0x500fe00e0023f000 0x1403f8038008fc00

def z44 : W := mkw 0x1ec57ffe3be1befc 0x47b15fff8ef86fbf 0xffcffffe3fe3ffff 0xfff3ffff8ff8ffff

def z45 : W := mkw 0x0e40000039000000 0x039000000e400000 0x0440000011c00000 0x0110000004700000

def z46 : W := mkw 0x4ffb898480000000 0x13fee26120000000 0x4ffff98fc0000003 0xd3fffe63f0000000

def z47 : W := mkw 0x4f7aa0027dbf6900 0x93dea8009f6fda40 0xfffff80fffffff03 0xfffffe03ffffffc0

def z48 : W := mkw 0x63d3c9e6c62c5b15 0x18f4f279b18b16c5 0xfbf3f9ffee3c7f1f 0xfefcfe7ffb8f1fc7

def z49 : W := mkw 0x311762bec4edf96c 0x0c45d8afb13b7e5b 0xf47fe7ffd1fff8fe 0xfd1ff9fff47ffe3f

def z50 : W := mkw 0x0113008480000000 0x0044c02120000000 0x4033000fc0000000 0x100cc003f0000000

def z51 : W := mkw 0x4352a0000d896000 0x90d4a80003625800 0x23c3e0000fc07000 0x88f0f80003f01c00

def z52 : W := mkw 0x43ffcbed80000001 0x10fff2fb60000000 0x43ffe1ffc0000000 0x90fff87ff0000000

def z53 : W := mkw 0x9000201270f7bdec 0x240008049c3def7b 0xb000000031fffffc 0x2c0000000c7fffff

def z54 : W := mkw 0x9c2d76bf70f7bdec 0x270b5dafdc3def7b 0xfc7ffffff1ffffff 0xff1ffffffc7fffff

def z55 : W := mkw 0x0c2820003d9b6000 0x830a08000f66d800 0xfc3c00003ffff003 0x3f0f00000ffffc00

def z56 : W := mkw 0x4e68a00039932000 0x939a28000e64c800 0xafcce0003fc38003 0xabf338000ff0e000

def z57 : W := mkw 0x0ec55fed80000001 0x03b157fb60000000 0x0fc01fffc0000003 0xc3f007fff0000000

def z58 : W := mkw 0xcffa9d41f0160581 0x33fea7507c058160 0x0bb01801e01c0701 0x02ec0600780701c0

def z59 : W := mkw 0x0ec01d4030000480 0x03b007500c000120 0x8fc01ff030000fe3 0xe3f007fc0c0003f8

def z60 : W := mkw 0x0000000000000000 0x0000000000000000 0xa00001800000081e 0xe800006000000207

def z61 : W := mkw 0x000000003b000690 0x400000000ec001a4 0x000000002e000700 0x000000000b8001c0

def z62 : W := mkw 0x4f7fc2ac00000000 0x13dff0ab00000000 0x4fffe7fe00000003 0xd3fff9ff80000000

def z63 : W := mkw 0x1ec55ffe3b609efc 0x47b157ff8ed827bf 0xafc01ffe3fc00fff 0xebf007ff8ff003ff

def z64 : W := mkw 0x6fffdfefc62c5b15 0x1bfff7fbf18b16c5 0xffffffffee3c7f1f 0xfffffffffb8f1fc7

def z65 : W := mkw 0x1000603000c12048 0x0400180c00304812 0x0040e07001c00000 0x0010381c00700000

def z66 : W := mkw 0x2193098686285a14 0x0864c261a18a1685 0xf383018e0e20781e 0xfce0c06383881e07

def z67 : W := mkw 0x4e6cf66939932001 0x939b3d9a4e64c800 0x044ce67011c38000 0x0113399c0470e000

def z68 : W := mkw 0x8004160b40248da0 0x20010582d0092368 0x00001e0fc0000fe0 0x40000783f00003f8

def z69 : W := mkw 0x0000000200201804 0x0000000080080601 0xb00000000020781c 0x2c00000000081e07

def z70 : W := mkw 0x4fffdfed84084001 0x13fff7fb61021000 0xffffffffee3c7003 0xfffffffffb8f1c00

def z71 : W := mkw 0x413aa000049b6000 0x904ea8000126d800 0xfbbfe0002e3ff003 0xbeeff8000b8ffc00

def z72 : W := mkw 0x4e6cd66900000001 0x139b359a40000000 0x044ce67000000000 0x0113399c00000000

def z73 : W := mkw 0x100562be3dfbf86c 0x840158af8f7efe1b 0xf44fe7fe3ffff8fe 0xfd13f9ff8ffffe3f

def z74 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z75 : W := mkw 0x0112200004896000 0x0044880001225800 0xffffe0003ffff003 0xbffff8000ffffc00

def z76 : W := mkw 0x0080090002000210 0x0020024000800084 0xab8019802e000f1f 0xeae006600b8003c7

def z77 : W := mkw 0x2fd31dd6ff6c5fdc 0x4bf4c775bfdb17f7 0xfff31ffffffc7fff 0xfffcc7ffffff1fff

def z78 : W := mkw 0x4eecdf6900000001 0x13bb37da40000000 0x0fccfff000000003 0xc3f33ffc00000000

def z79 : W := mkw 0x0e4014503b4006d8 0x439005140ed001b6 0xa44006703fc00ffc 0x2910019c0ff003ff

def z80 : W := mkw 0x00855fed80000001 0x002157fb60000000 0x00001fffc0000000 0x400007fff0000000

def z81 : W := mkw 0x30854bbec2649b7c 0x0c2152efb09926df 0x00001fffc0000ffc 0x400007fff00003ff

def z82 : W := mkw 0x31976bbec6edfb7c 0x0c65daefb1bb7edf 0xffffffffffffffff 0xffffffffffffffff

def z83 : W := mkw 0x9eed7fff7bf7bffc 0x67bb5fffdefdefff 0xffffffffffffffff 0xffffffffffffffff

def z84 : W := mkw 0x00000010394004c8 0x400000040e500132 0x0000000011c000e0 0x0000000004700038

def z85 : W := mkw 0x0e401450394004c8 0x439005140e500132 0x0440067011c000e0 0x0110019c04700038

def z86 : W := mkw 0x21130086c42c5904 0x0844c021b10b1641 0x5033000fc03c7000 0x140cc003f00f1c00

def z87 : W := mkw 0x4ffa9d403f1a4690 0xd3fea7500fc691a4 0x0bb018002e1c0701 0x02ec06000b8701c0

def z88 : W := mkw 0x4f7fe2adbd9b6001 0x93dff8ab6f66d800 0xffffe00ffffff003 0xbffff803fffffc00

def z89 : W := mkw 0x20810986c2241b14 0x08204261b08906c5 0x0000198fc0000f1c 0x40000663f00003c7

def z90 : W := mkw 0x6ffba986ffbf7b14 0x9bfeea61bfefdec5 0xfffff98fffffff1f 0xfffffe63ffffffc7

def z91 : W := mkw 0x8c2c1609301284a0 0x230b05824c04a128 0x4c3c1e0fd00380e3 0x530f0783f400e038

def z92 : W := mkw 0x8eec1f593b5286f8 0x63bb07d64ed4a1be 0xafcc1ff03fc38fff 0xebf307fc0ff0e3ff

def z93 : W := mkw 0x43d3c9e480000001 0x10f4f27920000000 0x4bf3f9ffc0000003 0xd2fcfe7ff0000000

def z94 : W := mkw 0x8c2c1609301284a0 0x230b05824c04a128 0x040c0600100380e0 0x010301800400e038

def z95 : W := mkw 0x802c020b40368920 0x200b0082d00da248 0x503c000fc03f8000 0x140f0003f00fe000

def z96 : W := mkw 0x8eec1f5b7b768ff8 0x63bb07d6dedda3fe 0xfffc1fffffff8fff 0xffff07ffffffe3ff

def z97 : W := mkw 0x0080090242240b10 0x00200240908902c4 0xfbb0198fee3c0f1f 0xfeec0663fb8f03c7

def z98 : W := mkw 0xcfffdfeff0368da1 0x33fff7fbfc0da368 0xdffffffff03f8fe3 0xf7fffffffc0fe3f8

def z99 : W := mkw 0x413fc2ad80000001 0x104ff0ab60000000 0x403fe00fc0000000 0x100ff803f0000000

def z100 : W := mkw 0x1004623800c1a068 0x0401188e0030681a 0x044ce67011c380e0 0x0113399c0470e038

def z101 : W := mkw 0x1000201000c1304c 0x0400080400304c13 0x2000000001c0701c 0x0800000000701c07

def z102 : W := mkw 0x0e401450394004c8 0x439005140e500132 0xafc006703fc000e3 0xabf0019c0ff00038

def z103 : W := mkw 0x100542be0060986c 0x040150af8018261b 0x444fe7fe000008fe 0xd113f9ff8000023f

def z104 : W := mkw 0x1000201000c1a068 0x040008040030681a 0x0000000011c380e0 0x000000000470e038

def z105 : W := mkw 0x4ffa9d4180000001 0x13fea75060000000 0x0bb01801c0000001 0x02ec060070000000

def z106 : W := mkw 0x01120002442c4900 0x00448000910b1240 0xfbb3180fee3c7f03 0xfeecc603fb8f1fc0

def z107 : W := mkw 0x43d3c9e480000001 0x10f4f27920000000 0x03c3e1f000000000 0x80f0f87c00000000

def z108 : W := mkw 0x6f7ba086fdbf7904 0x9bdee821bf6fde41 0xffffe00ffffff003 0xbffff803fffffc00

def z109 : W := mkw 0x0028000000120000 0x000a000000048000 0x503c0000003f8000 0x140f0000000fe000

def z110 : W := mkw 0x43d3c9f48b400259 0x50f4f27d22d00096 0x23c3e1f00fc0001c 0x88f0f87c03f00007

def z111 : W := mkw 0x0004020a40248920 0x0001008290092248 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z112 : W := mkw 0x0000200000812000 0x0000080000204800 0x044ce00011c38000 0x011338000470e000

def z113 : W := mkw 0x0080095002400258 0x4020025400900096 0x000001f00000001c 0x0000007c00000007

def z114 : W := mkw 0x4fffdffdb94004c9 0x53fff7ff6e500132 0x4fffffffd1c000e3 0xd3fffffff4700038

def z115 : W := mkw 0x0c00000030000000 0x030000000c000000 0x8c00000030000003 0x230000000c000000

def z116 : W := mkw 0x8c2c160b40248da0 0x230b0582d0092368 0x4c3c1e0fc0000fe3 0x530f0783f00003f8

def z117 : W := mkw 0x10856bbe02e1ba7c 0x04215aef80b86e9f 0xffcffffe3fe3ffff 0xfff3ffff8ff8ffff

def z118 : W := mkw 0x0ec01d4000000000 0x03b0075000000000 0x0fc01ff000000003 0xc3f007fc00000000

def z119 : W := mkw 0x6fffdfedc60c4311 0x1bfff7fb718310c4 0x4fffffffee1c0703 0xd3fffffffb8701c0

def z120 : W := mkw 0x6ffa8900ff1e4310 0x9bfea2403fc790c4 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z121 : W := mkw 0x4e6cd66900000001 0x139b359a40000000 0x4c7cfe7fc0000003 0x531f3f9ff0000000

def z122 : W := mkw 0xdffffffff0f7bded 0x37fffffffc3def7b 0xfffffffff1ffffff 0xfffffffffc7fffff

def z123 : W := mkw 0x902d62af40b7b924 0x240b58abd02dee49 0x503fe00fc03ff000 0x140ff803f00ffc00

def z124 : W := mkw 0x0004566900000001 0x0001159a40000000 0x0000067000000000 0x0000019c00000000

def z125 : W := mkw 0x2081098482001214 0x0820426120800485 0x000001800000001c 0x0000006000000007

def z126 : W := mkw 0xce6cb6093993a4a0 0xb39b2d824e64e928 0x044ce60011c380e0 0x011339800470e038

def z127 : W := mkw 0x4f7aa000049b6000 0x93dea8000126d800 0x5fffe000003ff003 0x97fff800000ffc00

def z128 : W := mkw 0x0192090080000000 0x0064824020000000 0x0bb01801c0000001 0x02ec060070000000

def z129 : W := mkw 0x0000000240240900 0x0000000090090240 0x0000180fc0000f00 0x40000603f00003c0

def z130 : W := mkw 0x20000002462c5b14 0x08000000918b16c5 0xb00000002e3c7f1c 0x2c0000000b8f1fc7

def z131 : W := mkw 0x413a800180000001 0x104ea00060000000 0x00300001c0000000 0x000c000070000000

def z132 : W := mkw 0x0000201000c12048 0x0000080400304812 0xf44fe7f011e3f8fe 0xfd13f9fc0478fe3f

def z133 : W := mkw 0x4fffdfedb0000481 0x13fff7fb6c000120 0xcffffffff0000fe3 0xf3fffffffc0003f8

def z134 : W := mkw 0x43d2894080000001 0x10f4a25020000000 0x0380000000000000 0x00e0000000000000

def z135 : W := mkw 0x0000000240240900 0x0000000090090240 0xd830180fe03c0f03 0x760c0603f80f03c0

def z136 : W := mkw 0xadbf1f8ff63edfb4 0x2b6fc7e3fd8fb7ed 0xffbf1f8ffe3fffff 0xffefc7e3ff8fffff

def z137 : W := mkw 0x000542ac00000000 0x000150ab00000000 0x400fe00e00000000 0x1003f80380000000

def z138 : W := mkw 0x413aa000049b6000 0x904ea8000126d800 0x503fe000003ff000 0x140ff800000ffc00

def z139 : W := mkw 0x0004220a00a1a820 0x0001088280286a08 0xf44fe60e11e3f8e2 0xfd13f9838478fe38

def z140 : W := mkw 0x2193098486085214 0x0864c26121821485 0xfbb301802e3c701f 0xbeecc0600b8f1c07

def z141 : W := mkw 0x4f7fd6ed80000001 0x13dff5bb60000000 0x447fe67fc0000000 0x111ff99ff0000000

def z142 : W := mkw 0x8e6c160b79368da0 0x239b0582de4da368 0xfffc1e0fffff8fe3 0xffff0783ffffe3f8

def z143 : W := mkw 0x0c00140030000480 0x030005000c000120 0x8c001e0030000fe3 0x630007800c0003f8

def z144 : W := mkw 0x4fffffed80812001 0x13fffffb60204800 0xffffffffd1e3f003 0xfffffffff478fc00

def z145 : W := mkw 0x5fffffff80e1b86d 0x17ffffffe0386e1b 0xffffffffd1e3f8ff 0xfffffffff478fe3f

def z146 : W := mkw 0x2193098486085214 0x0864c26121821485 0x238301800e00701c 0x88e0c06003801c07

def z147 : W := mkw 0x8000000270368da0 0x200000009c0da368 0x90000000303f8fe0 0x240000000c0fe3f8

def z148 : W := mkw 0x5357e2be0de9f86c 0x94d5f8af837a7e1b 0xf7cfe7fe1fe3f8fe 0xfdf3f9ff87f8fe3f

def z149 : W := mkw 0x413a8000041a4000 0x904ea00001069000 0x00300000001c0000 0x000c000000070000

def z150 : W := mkw 0x1c2d62be30f3b86c 0x070b58af8c3cee1b 0xfc7fe7fe31fff8ff 0xff1ff9ff8c7ffe3f

def z151 : W := mkw 0x6ffb8986c62c5b14 0x1bfee261b18b16c5 0xfffff98fee3c7f1f 0xfffffe63fb8f1fc7

def z152 : W := mkw 0x4d3fd6ad80000001 0x134ff5ab60000000 0x4c3ffe0fc0000003 0x530fff83f0000000

def z153 : W := mkw 0xcf7ea20b7dbfe920 0xb3dfa882df6ffa48 0xffffe00ffffff003 0xbffff803fffffc00

def z154 : W := mkw 0x0ec55ffc3b4006d8 0x43b157ff0ed001b6 0xefcffffe3fc00fff 0xfbf3ffff8ff003ff

def z155 : W := mkw 0x0000000004084000 0x0000000001021000 0xb00000002e3c7000 0x2c0000000b8f1c00

def z156 : W := mkw 0x0004020a00208820 0x0001008280082208 0x500c000e00238000 0x140300038008e000

def z157 : W := mkw 0x41bfdfed80000001 0x106ff7fb60000000 0x403fffffc0000000 0x500ffffff0000000

def z158 : W := mkw 0x0ec01d4039000000 0x03b007500e400000 0xafc01ff03fc00003 0xebf007fc0ff00000

def z159 : W := mkw 0x20810986c2241b14 0x08204261b08906c5 0xd830198fe03c0f1f 0x760c0663f80f03c7

def z160 : W := mkw 0x4f7aa00000812000 0x13dea80000204800 0xffffe00011e3f003 0xbffff8000478fc00

def z161 : W := mkw 0x4fffdfef80201805 0x13fff7fbe0080601 0xffffffffc020781f 0xfffffffff0081e07

def z162 : W := mkw 0x4f7ea20a3dbbe820 0x93dfa8828f6efa08 0xffffe60e3ffff8e3 0xfffff9838ffffe38

def z163 : W := mkw 0x0c2c160900000000 0x030b058240000000 0x4c3c1e0fc0000003 0x530f0783f0000000

def z164 : W := mkw 0x0e40001039400048 0x039000040e500012 0xafc007f03fc008ff 0xebf001fc0ff0023f

def z165 : W := mkw 0x21932986c6ad7b14 0x0864ca61b1ab5ec5 0xfffff98fffffff1f 0xfffffe63ffffffc7

def z166 : W := mkw 0x0c2d56ad00000000 0x030b55ab40000000 0x4c7fffffc0000003 0xd31ffffff0000000

def z167 : W := mkw 0x7fffffffc6edfb7d 0x1ffffffff1bb7edf 0xffffffffffffffff 0xffffffffffffffff

def z168 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0xb00007fe11e3f8fc 0x6c0001ff8478fe3f

def z169 : W := mkw 0x21930986c42c5904 0x0864c261b10b1641 0x5bb3198fc03c7003 0xd6ecc663f00f1c00

def z170 : W := mkw 0x4f7a80003d1a4000 0x93dea0000f469000 0xfbb300002e3c7003 0xbeecc0000b8f1c00

def z171 : W := mkw 0x21130086c62c5b14 0x0844c021b18b16c5 0xf033000fee3c7f1c 0x3c0cc003fb8f1fc7

def z172 : W := mkw 0x0000200000812000 0x0000080000204800 0xf44fe00011e3f002 0xbd13f8000478fc00

def z173 : W := mkw 0x100020123dfbf86c 0x840008048f7efe1b 0xb00000003ffff8fc 0x2c0000000ffffe3f

def z174 : W := mkw 0x2ec01d527f6c5fdc 0x4bb007549fdb17f7 0xbfc01ff03ffc7fff 0xeff007fc0fff1fff

def z175 : W := mkw 0x0ee81d503b5206d8 0x43ba07540ed481b6 0xfffc1ff03fff8fff 0xffff07fc0fffe3ff

def z176 : W := mkw 0x0004020a00208820 0x0001008280082208 0xd40c060e102388e2 0x750301838408e238

def z177 : W := mkw 0x0c0014103b4006d8 0x430005040ed001b6 0xac001e003fc00fff 0x6b0007800ff003ff

def z178 : W := mkw 0x4ffbe9e4bd9b6001 0x93fefa792f66d800 0xffffe1f03ffff003 0xbffff87c0ffffc00

def z179 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x583c180fe03f8701 0x160f0603f80fe1c0

def z180 : W := mkw 0x000000103b4006d8 0x400000040ed001b6 0xa00000003fc00ffc 0x280000000ff003ff

def z181 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0x5bbfe0002e3ff001 0x16eff8000b8ffc00

def z182 : W := mkw 0x21120000c40c4100 0x0844800031031040 0x00300001c01c0000 0x000c000070070000

def z183 : W := mkw 0x0e4020003d9b6000 0x839008000f66d800 0xbfc000003ffff003 0xaff000000ffffc00

def z184 : W := mkw 0xa1bf0b8fc63edb34 0x286fc2e3f18fb6cd 0xfbbf198fee3fff1f 0xfeefc663fb8fffc7

def z185 : W := mkw 0x8c28140170160580 0x230a05005c058160 0x08301801e01c0701 0x020c0600780701c0

def z186 : W := mkw 0xefffbf8fffbfffb4 0xbbffefe3ffefffed 0xffffff8fffffffff 0xffffffe3ffffffff

def z187 : W := mkw 0x437aa0000d9b6000 0x90dea8000366d800 0x73ffe0000ffff000 0x9cfff80003fffc00

def z188 : W := mkw 0x00855fed80000001 0x002157fb60000000 0x444fffffc0000002 0xd113fffff0000000

def z189 : W := mkw 0x0ec01d403b000690 0x43b007500ec001a4 0x0fc01ff02e000703 0xc3f007fc0b8001c0

def z190 : W := mkw 0x0193098480000000 0x0064c26120000000 0x4bb3198fc0000003 0xd2ecc663f0000000

def z191 : W := mkw 0x0ec03d503bc126d8 0x43b00f540ef049b6 0xffcffff03fe3ffff 0xfff3fffc0ff8ffff

def z192 : W := mkw 0x0c001410304004c8 0x030005040c100132 0xac401ff031c00fff 0xeb1007fc0c7003ff

def z193 : W := mkw 0xcd3eb60b74bfeda0 0xb34fad82dd2ffb68 0xdc3ffe0ff03fffe3 0x770fff83fc0ffff8

def z194 : W := mkw 0x0001008600201804 0x0000402180080601 0x0000018e0000081c 0x4000006380000207

def z195 : W := mkw 0x319369b486c9725c 0x0c64da6d21b25c97 0x23c3e1f00fc0701c 0x88f0f87c03f01c07

def z196 : W := mkw 0x0000000240240900 0x0000000090090240 0x5030000fc03c0000 0x140c0003f00f0000

def z197 : W := mkw 0x02c01d500b4006d8 0x40b0075402d001b6 0x23c01ff00fc00ffc 0xc8f007fc03f003ff

def z198 : W := mkw 0x53d7ebfe80e1b86d 0x14f5faffa0386e1b 0xf7cfe7fe11e3f8fe 0xfdf3f9ff8478fe3f

def z199 : W := mkw 0x20000002462c5b14 0x08000000918b16c5 0xf830180fee3c7f1f 0x7e0c0603fb8f1fc7

def z200 : W := mkw 0x4ffa9d41bb000691 0x53fea7506ec001a4 0x0bb01801ee000701 0x02ec06007b8001c0

def z201 : W := mkw 0x800020027dbfeda0 0xa00008009f6ffb68 0xb00000003fffffe0 0x2c0000000ffffff8

def z202 : W := mkw 0x0ec01d403b000690 0x43b007500ec001a4 0x0b8018002e000701 0x02e006000b8001c0

def z203 : W := mkw 0x100160b600e1384c 0x0400582d80384e13 0xf043e1fe01e0781e 0xfc10f87f80781e07

def z204 : W := mkw 0x4352800000000000 0x10d4a00000000000 0x03c3e00000000000 0x80f0f80000000000

def z205 : W := mkw 0x9c2c763b70f7ade8 0x270b1d8edc3deb7a 0xdc7cfe7ff1ff8fe3 0x771f3f9ffc7fe3f8

def z206 : W := mkw 0x8c2c360b70b7ada0 0x230b0d82dc2deb68 0xfc7ffe0ff1ffffe3 0xff1fff83fc7ffff8

def z207 : W := mkw 0x4ffba984bd9b6000 0x93feea612f66d800 0xfffff98ffffff003 0xfffffe63fffffc00

def z208 : W := mkw 0x10855ffe02609efc 0x442157ff809827bf 0x00001ffe00000ffc 0x400007ff800003ff

def z209 : W := mkw 0x100160b400c1304c 0x0400582d00304c13 0xf44fe1f011e3f01e 0xbd13f87c0478fc07

def z210 : W := mkw 0x000020103fdb66d8 0xc00008040ff6d9b6 0xb00000003ffffffc 0x2c0000000fffffff

def z211 : W := mkw 0x0c28000030120000 0x030a00000c048000 0x08300000201c0001 0x020c000008070000

def z212 : W := mkw 0x8004160b70368da0 0x20010582dc0da368 0x90001e0ff03f8fe0 0x64000783fc0fe3f8

def z213 : W := mkw 0x8eec1f4b7b368fb0 0x63bb07d2decda3ec 0xdfbc1e0ffe3f8fe3 0x77ef0783ff8fe3f8

def z214 : W := mkw 0x4fffdfed82000211 0x13fff7fb60800084 0xefffffffee000f1f 0xfbfffffffb8003c7

def z215 : W := mkw 0x0ec41f5a3b608ef8 0x43b107d68ed823be 0xffcc1ffe3fe38fff 0xfff307ff8ff8e3ff

def z216 : W := mkw 0x008009103b4006d8 0x402002440ed001b6 0xab8019803fc00fff 0xeae006600ff003ff

def z217 : W := mkw 0x4e68a00039932000 0x939a28000e64c800 0xdc7ce00031ff8003 0x371f38000c7fe000

def z218 : W := mkw 0x0000000000000000 0x0000000000000000 0x8800180020000f03 0x62000600080003c0

def z219 : W := mkw 0x000542ad80000001 0x000150ab60000000 0x0000000fc0000000 0x00000003f0000000

def z220 : W := mkw 0x00801d50024006d8 0x40200754009001b6 0xa4401ff011c00ffe 0xe91007fc047003ff

def z221 : W := mkw 0x0c801d0032000690 0x032007400c8001a4 0xaf801f803e000fff 0xebe007e00f8003ff

def z222 : W := mkw 0x4e6dd6ed00000001 0x139b75bb40000000 0x444fe7fe00000002 0xd113f9ff80000000

def z223 : W := mkw 0x4ffffffdbfdb66d9 0xd3ffffff6ff6d9b6 0xffffffffffffffff 0xffffffffffffffff

def z224 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0xf00fe00e11e3f8fc 0x3c03f8038478fe3f

def z225 : W := mkw 0x4f7fe2ac3d9b6000 0x93dff8ab0f66d800 0xffffe7fe3ffff003 0xfffff9ff8ffffc00

def z226 : W := mkw 0x4f7aa00039932000 0x93dea8000e64c800 0x4fffe00011c38003 0x93fff8000470e000

def z227 : W := mkw 0x000100960060184c 0x0000402580180613 0xf44307fe11e078fe 0xfd10c1ff84781e3f

def z228 : W := mkw 0x100562be40e5b96c 0x040158af90396e5b 0xfc7ffffff1ffffff 0xff1ffffffc7fffff

def z229 : W := mkw 0x0000000000000000 0x0000000000000000 0x84000600100008e2 0x6100018004000238

def z230 : W := mkw 0x002c020900000000 0x000b008240000000 0x403c000fc0000000 0x100f0003f0000000

def z231 : W := mkw 0x1001209600e1b86c 0x0400482580386e1b 0xf003018e11e3f8fe 0xfc00c0638478fe3f

def z232 : W := mkw 0x0240000009000000 0x0090000002400000 0x23c000000fc00000 0x88f0000003f00000

def z233 : W := mkw 0x8dbf1f8ff0368da0 0x236fc7e3fc0da368 0xdfbf1f8ff03f8fe3 0xf7efc7e3fc0fe3f8

def z234 : W := mkw 0x6fffdfed86085215 0x1bfff7fb61821485 0x6fffffffce00701f 0xdbfffffff3801c07

def z235 : W := mkw 0x100542be0060986c 0x040150af8018261b 0xd40c07fe102388fe 0x750301ff8408e23f

def z236 : W := mkw 0x8cac1f0b72368fb0 0x232b07c2dc8da3ec 0xffbc1f8ffe3f8fff 0xffef07e3ff8fe3ff

def z237 : W := mkw 0x01974bac80000000 0x0065d2eb20000000 0x4fffffffc0000003 0xd3fffffff0000000

def z238 : W := mkw 0x0004020800008020 0x0001008200002008 0x040c0600100380e0 0x010301800400e038

def z239 : W := mkw 0x80000000301284a0 0x200000000c04a128 0x00000000100380e0 0x000000000400e038

def z240 : W := mkw 0x3fd77ffeffedfffc 0x4ff5dfffbffb7fff 0xffffffffffffffff 0xffffffffffffffff

def z241 : W := mkw 0x4f7ab4003d9b6480 0x93dead000f66d920 0xfffffe003fffffe3 0xffffff800ffffff8

def z242 : W := mkw 0xcffe9f4bf0368da1 0x33ffa7d2fc0da368 0xdfbc1e0ff03f8fe3 0x77ef0783fc0fe3f8

def z243 : W := mkw 0x100562bc00c1a068 0x040158af0030681a 0x444fe7fe11c380e2 0xd113f9ff8470e038

def z244 : W := mkw 0x63d3a986cfad7b14 0x98f4ea61b3eb5ec5 0xfbf3f98feffc7f1f 0xfefcfe63fbff1fc7

def z245 : W := mkw 0x4fffdfedbd1a4001 0x93fff7fb6f469000 0x4fffffffee1c0003 0xd3fffffffb870000

def z246 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x4bbff80fc0000001 0x12effe03f0000000

def z247 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x543c060fd03f80e0 0x150f0183f40fe038

def z248 : W := mkw 0x2fd30986ff2c5b14 0x0bf4c261bfcb16c5 0xfff3198ffffc7f1f 0xfffcc663ffff1fc7

def z249 : W := mkw 0x000542ae00208820 0x000150ab80082208 0xd44fe7fe102388e2 0xf513f9ff8408e238

def z250 : W := mkw 0x1e4576fe39e1bcec 0x47915dbf8e786f3b 0xf44fe7fe11e3f8fe 0xfd13f9ff8478fe3f

def z251 : W := mkw 0x100562ae00a1b824 0x040158ab80286e09 0x544fe7fe0023f002 0xd513f9ff8008fc00

def z252 : W := mkw 0x8c2c160b30328ca0 0x230b0582cc0ca328 0xd40c060e102388e2 0x750301838408e238

def z253 : W := mkw 0x02c009500b400258 0x40b0025402d00096 0x23c001f00fc0001c 0x88f0007c03f00007

def z254 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0x2bc019f02fc0071d 0x8af0067c0bf001c7

def z255 : W := mkw 0x000562ac00812000 0x000158ab00204800 0xf44fe7fe11e3f002 0xfd13f9ff8478fc00

def z256 : W := mkw 0x513fe2bf80e1b86d 0x144ff8afe0386e1b 0xf47fe7ffd1e3f8fe 0xfd1ff9fff478fe3f

def z257 : W := mkw 0x4fd3dde480000001 0x13f4f77920000000 0x0fc3fff000000003 0xc3f0fffc00000000

def z258 : W := mkw 0x1ec03d523be1befc 0x47b00f548ef86fbf 0xbfc01ff03fe3ffff 0xeff007fc0ff8ffff

def z259 : W := mkw 0xad3f168ff43edda4 0x2b4fc5a3fd0fb769 0xdc3f1e0ff03fffe3 0x770fc783fc0ffff8

def z260 : W := mkw 0x802c160b40368da0 0x200b0582d00da368 0x503c1e0fc03f8fe0 0x540f0783f00fe3f8

def z261 : W := mkw 0x000020003d9b6000 0x800008000f66d800 0xf44fe0003ffff002 0xbd13f8000ffffc00

def z262 : W := mkw 0x8eec1f4b70368da0 0x23bb07d2dc0da368 0xdffc1ffff03f8fe3 0xf7ff07fffc0fe3f8

def z263 : W := mkw 0x0001008400001004 0x0000402100000401 0x200301800000701c 0x8800c06000001c07

def z264 : W := mkw 0x0000000040040100 0x0000000010010040 0x08301801e01c0701 0x020c0600780701c0

def z265 : W := mkw 0x0ec01d403b000690 0x43b007500ec001a4 0x8f801e003e000fe3 0x63e007800f8003f8

def z266 : W := mkw 0x5e6cf67900c1a069 0x179b3d9e4030681a 0x044ce67011c380e0 0x0113399c0470e038

def z267 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0x27c007f01fc000fc 0x89f001fc07f0003f

def z268 : W := mkw 0x8c2d56af70368da0 0x230b55abdc0da368 0xdc7ffffff03f8fe3 0xf71ffffffc0fe3f8

def z269 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0xb38301802e3c7f1c 0xace0c0600b8f1fc7

def z270 : W := mkw 0x435280000d084000 0x90d4a00003421000 0x038000000e000000 0x00e0000003800000

def z271 : W := mkw 0x31976bbe86e9fa7c 0x0c65daefa1ba7e9f 0xf7cfe7fe1fe3f8fe 0xfdf3f9ff87f8fe3f

def z272 : W := mkw 0x0000000002000210 0x0000000000800084 0xa00000002e000f1c 0x280000000b8003c7

def z273 : W := mkw 0x0e68000039120000 0x039a00000e448000 0xfffc00003fff8003 0xbfff00000fffe000

def z274 : W := mkw 0x0000000000000000 0x0000000000000000 0xd8300000203c0003 0x360c0000080f0000

def z275 : W := mkw 0x6ffa9d41c60c4311 0x1bfea750718310c4 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z276 : W := mkw 0x1004623a00e1a868 0x0401188e80386a1a 0xd44ce67e11e388e2 0x7513399f8478e238

def z277 : W := mkw 0x2dbb0986f63e5b14 0x0b6ec261bd8f96c5 0xffbf198ffe3fff1f 0xffefc663ff8fffc7

def z278 : W := mkw 0x0ec009503b400258 0x43b002540ed00096 0xafc001f03fc0001f 0xabf0007c0ff00007

def z279 : W := mkw 0x802c020b40368920 0x200b0082d00da248 0xd83c180fe03f8f03 0x760f0603f80fe3c0

def z280 : W := mkw 0x4ffb9dc580000001 0x13fee77160000000 0x4bb3198fc0000003 0xd2ecc663f0000000

def z281 : W := mkw 0x000020003d9b6000 0x800008000f66d800 0xb00000003ffff000 0x2c0000000ffffc00

def z282 : W := mkw 0x0000000000000000 0x0000000000000000 0xab8000002e000003 0xaae000000b800000

def z283 : W := mkw 0x20800902462c5b14 0x08200240918b16c5 0xbb8019802e3c7f1f 0xeee006600b8f1fc7

def z284 : W := mkw 0x513fe2af80a1b825 0x144ff8abe0286e09 0x503fe00fc023f000 0x140ff803f008fc00

def z285 : W := mkw 0x43d7dfed80000001 0x10f5f7fb60000000 0x03c3ffffc0000000 0xc0f0fffff0000000

def z286 : W := mkw 0x0c00140030000480 0x030005000c000120 0x0800180020000701 0x02000600080001c0

def z287 : W := mkw 0x4ffa9d503f5a46d8 0xd3fea7540fd691b6 0xaff01ff03fdc0fff 0xebfc07fc0ff703ff

def z288 : W := mkw 0xcfffdfedf0160581 0x33fff7fb7c058160 0x4fffffffe01c0703 0xd3fffffff80701c0

def z289 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x040c1e0fd0038fe0 0x41030783f400e3f8

def z290 : W := mkw 0x0000001000400048 0x0000000400100012 0xa000000011c008fc 0x280000000470023f

def z291 : W := mkw 0x6fffdfefc42c5905 0x1bfff7fbf10b1641 0x5fffffffc03c7003 0xd7fffffff00f1c00

def z292 : W := mkw 0x3000201246edfb7c 0x0c00080491bb7edf 0xb00000003ffffffc 0x2c0000000fffffff

def z293 : W := mkw 0x00801d4180000001 0x0020075060000000 0x00001801c0000000 0x0000060070000000

def z294 : W := mkw 0xa0000002763edfb4 0x280000009d8fb7ed 0xb00000003e3ffffc 0x2c0000000f8fffff

def z295 : W := mkw 0x4e68b45039d324c8 0xd39a2d140e74c932 0x044ce67011c380e0 0x0113399c0470e038

def z296 : W := mkw 0x0e40000000000000 0x0390000000000000 0x0fc0000000000003 0x83f0000000000000

def z297 : W := mkw 0x8c28140370368da0 0x230a0500dc0da368 0x98301801f03f8fe1 0x260c06007c0fe3f8

def z298 : W := mkw 0x613ba086c4bf7904 0x984ee821b12fde41 0x503fe00fc03ff000 0x140ff803f00ffc00

def z299 : W := mkw 0x0c00140030000480 0x030005000c000120 0x04000600100000e0 0x0100018004000038

def z300 : W := mkw 0x02c0094000000000 0x00b0025000000000 0x03c001f000000000 0x80f0007c00000000

def z301 : W := mkw 0x1004221a00e1b86c 0x0401088680386e1b 0xf40c060e11e3f8fe 0x7d0301838478fe3f

def z302 : W := mkw 0x2fd31dc6c62c5b14 0x0bf4c771b18b16c5 0xfff31fffee3c7f1f 0xfffcc7fffb8f1fc7

def z303 : W := mkw 0x0080091002400258 0x0020024400900096 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z304 : W := mkw 0x5e6ce23839d3a068 0x979b388e0e74e81a 0x044ce67011c380e0 0x0113399c0470e038

def z305 : W := mkw 0x4ffa9d51bb4006d9 0x53fea7546ed001b6 0xaff01ff1ffc00fff 0xebfc07fc7ff003ff

def z306 : W := mkw 0x4fffdfedb9000001 0x13fff7fb6e400000 0xefffffffffc00003 0xfbfffffffff00000

def z307 : W := mkw 0x8c00140270368da0 0x230005009c0da368 0x9c001e00303f8fe3 0x670007800c0fe3f8

def z308 : W := mkw 0x80841f5b42648ff8 0x602107d6d09923fe 0x00001fffc0000ffc 0x400007fff00003ff

def z309 : W := mkw 0x0112000004084000 0x0044800001021000 0x0bb000002e1c0001 0x02ec00000b870000

def z310 : W := mkw 0x5f7fe2ae3dbbf824 0x97dff8ab8f6efe09 0xffffe00e3ffff003 0xbffff8038ffffc00

def z311 : W := mkw 0x8c28140170160580 0x230a05005c058160 0xdc3c1801f03f8703 0x370f06007c0fe1c0

def z312 : W := mkw 0x0fd21d503f4846d8 0x43f487540fd211b6 0xfff31ff03ffc7fff 0xfffcc7fc0fff1fff

def z313 : W := mkw 0xa0851f8fc2249fb4 0x282147e3f08927ed 0x00001f8fc0000ffc 0x400007e3f00003ff

def z314 : W := mkw 0x4f7a80003d1a4000 0x93dea0000f469000 0xaff000003fdc0003 0xabfc00000ff70000

def z315 : W := mkw 0x00801d4002000690 0x40200750008001a4 0x0000180000000700 0x00000600000001c0

def z316 : W := mkw 0xcfffdfefc0368921 0x33fff7fbf00da248 0x5fffffffc03f8003 0xd7fffffff00fe000

def z317 : W := mkw 0x4f7ba0863dbb7804 0x93dee8218f6ede01 0xffffe18e3ffff81f 0xfffff8638ffffe07

def z318 : W := mkw 0x1ec47f783bc1a6f8 0x47b11fde0ef069be 0xafccfff03fc38fff 0xebf33ffc0ff0e3ff

def z319 : W := mkw 0x8000140140040580 0x2000050050010160 0x00001801c0000700 0x00000600700001c0

def z320 : W := mkw 0x8c28140370360d80 0x230a0500dc0d8360 0xd830180fe03c0f03 0x760c0603f80f03c0

def z321 : W := mkw 0x4ffa9d4180000001 0x13fea75060000000 0x4ffff801c0000003 0x93fffe0070000000

def z322 : W := mkw 0x8d3e160b743ecda0 0x234f8582dd0fb368 0xffbf1e0ffe3fffe3 0xffefc783ff8ffff8

def z323 : W := mkw 0x4e6cd679394004c9 0x539b359e4e500132 0x044ce67011c000e0 0x0113399c04700038

def z324 : W := mkw 0x0c2c160900000000 0x030b058240000000 0x040c060000000000 0x0103018000000000

def z325 : W := mkw 0x0001008600201804 0x0000402180080601 0x5003000e00207000 0x1400c00380081c00

def z326 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0x0ffce0003fdf8001 0x03ff38000ff7e000

def z327 : W := mkw 0x4e68944100000001 0x139a251040000000 0x0000000000000000 0x0000000000000000

def z328 : W := mkw 0x2fd21d50ff4c47d8 0x4bf487543fd311f6 0xaff01ff1ffdc0fff 0xebfc07fc7ff703ff

def z329 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0xab8018003fc00ffd 0x2ae006000ff003ff

def z330 : W := mkw 0x100160b400c1304c 0x0400582d00304c13 0x2043e1f001c0701c 0x8810f87c00701c07

def z331 : W := mkw 0x613fc2afc42c5905 0x184ff0abf10b1641 0x503fe00fc03c7000 0x140ff803f00f1c00

def z332 : W := mkw 0x4ffa9d4180000001 0x13fea75060000000 0x0ff01ff1c0000003 0xc3fc07fc70000000

def z333 : W := mkw 0x20855fefc2241b15 0x082157fbf08906c5 0x00001fffc0000f1c 0x400007fff00003c7

def z334 : W := mkw 0x0c28140100000000 0x030a050040000000 0x08301801c0000001 0x020c060070000000

def z335 : W := mkw 0x6fffffefffbf7b15 0x9bfffffbffefdec5 0xffffffffffffff1f 0xffffffffffffffc7

def z336 : W := mkw 0x4f7ed66900000001 0x13dfb59a40000000 0x4fffe67000000003 0x93fff99c00000000

def z337 : W := mkw 0x802c020b70368da0 0x200b0082dc0da368 0xd03c000ff03f8fe0 0x340f0003fc0fe3f8

def z338 : W := mkw 0x5353e0b40dc9704c 0x94d4f82d03725c13 0x23c3e1f00fc0701c 0x88f0f87c03f01c07

def z339 : W := mkw 0x2fd31dc6ff2c5f94 0x4bf4c771bfcb17e5 0xfbb3198fee3c7f1f 0xfeecc663fb8f1fc7

def z340 : W := mkw 0x0000000200200800 0x0000000080080200 0xd000000e00200802 0x7400000380080200

def z341 : W := mkw 0x0000000000000000 0x0000000000000000 0x044007f000000002 0xc11001fc00000000

def z342 : W := mkw 0x8004020a70368da0 0x200100829c0da368 0xd40c060e303f8fe2 0x750301838c0fe3f8

def z343 : W := mkw 0x0004020a00208820 0x0001008280082208 0x0000060e000008e0 0x4000018380000238

def z344 : W := mkw 0x0193098680201804 0x0064c261a0080601 0xfbb3198fc020781f 0xfeecc663f0081e07

def z345 : W := mkw 0xcfffdfedb01284a1 0x33fff7fb6c04a128 0x4fffffffd00380e3 0xd3fffffff400e038

def z346 : W := mkw 0x8c2c1609301284a0 0x230b05824c04a128 0xdc3c0600303f80e3 0x370f01800c0fe038

def z347 : W := mkw 0x1004623800c1a068 0x0401188e0030681a 0xa44ce7f011c388fe 0xe91339fc0470e23f

def z348 : W := mkw 0x4352a0003d9b6000 0x90d4a8000f66d800 0xb3c3e0003ffff000 0xacf0f8000ffffc00

def z349 : W := mkw 0x80041609000084a0 0x2001058240002128 0x00000600000000e0 0x0000018000000038

def z350 : W := mkw 0x4f7e960900000000 0x13dfa58240000000 0x4ffffe0fc0000003 0xd3ffff83f0000000

def z351 : W := mkw 0x4fffdffd8b400259 0x53fff7ff62d00096 0x6fffffffcfc0001f 0xdbfffffff3f00007

def z352 : W := mkw 0x311762aec4adf924 0x0c45d8abb12b7e49 0x503fe00fc03ff000 0x140ff803f00ffc00

def z353 : W := mkw 0xacad1f8ff2369fb4 0x2b2b47e3fc8da7ed 0xdc3c1f8ff03f8fff 0x770f07e3fc0fe3ff

def z354 : W := mkw 0x2000000006085214 0x0800000001821485 0x200000000e00701c 0x0800000003801c07

def z355 : W := mkw 0x2193098486085214 0x0864c26121821485 0x6bb3198fce00701f 0xdaecc663f3801c07

def z356 : W := mkw 0xbdbf7fbff6fffffc 0x2f6fdfeffdbfffff 0xffffffffffffffff 0xffffffffffffffff

def z357 : W := mkw 0x8000000270368da0 0x200000009c0da368 0xd830180ff03f8fe3 0x760c0603fc0fe3f8

def z358 : W := mkw 0x61bfcbafc62c5b15 0x186ff2ebf18b16c5 0xfbbff98fee3c7f1f 0xfeeffe63fb8f1fc7

def z359 : W := mkw 0x02c009500b400258 0x40b0025402d00096 0xabc019f02fc00f1f 0xeaf0067c0bf003c7

def z360 : W := mkw 0x4fd2bd503fc966d8 0xd3f4af540ff259b6 0xafc3fff03fc07fff 0xebf0fffc0ff01fff

def z361 : W := mkw 0x4ffabd403f9b6690 0xd3feaf500fe6d9a4 0xfffff8003ffff703 0xbffffe000ffffdc0

def z362 : W := mkw 0x0c28000270360900 0x030a00009c0d8240 0xdc3c180ff03f8f03 0x770f0603fc0fe3c0

def z363 : W := mkw 0x0ec01d4002000210 0x03b0075000800084 0xafc01ff02e000f1f 0xebf007fc0b8003c7

def z364 : W := mkw 0x00801d503b4006d8 0x402007540ed001b6 0xa0001ff03fc00ffc 0x680007fc0ff003ff

def z365 : W := mkw 0x008149e480000001 0x0020527920000000 0x000001f000000000 0x0000007c00000000

def z366 : W := mkw 0x2113008484085004 0x0844c02121021401 0x0003000000007000 0x0000c00000001c00

def z367 : W := mkw 0x8c2c160b40368920 0x230b0582d00da248 0x5c3c1e0fc03f8003 0x570f0783f00fe000

def z368 : W := mkw 0x100462280081a020 0x0401188a00206808 0x000ce00000038000 0x000338000000e000

def z369 : W := mkw 0x31974bbec66cdb7c 0x0c65d2efb19b36df 0xfbb31fffee3c7fff 0xfeecc7fffb8f1fff

def z370 : W := mkw 0x02c009500b400258 0x40b0025402d00096 0xa7c007f01fc008fe 0xe9f001fc07f0023f

def z371 : W := mkw 0x5e6de2be39f3b86c 0x979b78af8e7cee1b 0xf44fe7fe11e3f8fe 0xfd13f9ff8478fe3f

def z372 : W := mkw 0x000542ae00201804 0x000150ab80080601 0xf44fe7fe0020781e 0xfd13f9ff80081e07

def z373 : W := mkw 0x0c28000000000000 0x030a000000000000 0x4c3c000000000003 0x130f000000000000

def z374 : W := mkw 0x0004160900000000 0x0001058240000000 0x00001e0fc0000000 0x40000783f0000000

def z375 : W := mkw 0x1c0576be30e1bcec 0x07015daf8c386f3b 0xfc4ffffe31e3ffff 0xff13ffff8c78ffff

def z376 : W := mkw 0x8c2c360b7dbfeda0 0xa30b0d82df6ffb68 0xfc3c1e0fffffffe3 0x7f0f0783fffffff8

def z377 : W := mkw 0x8c2c161b7b768ff8 0x630b0586dedda3fe 0xfc3c1e0fffff8fff 0x7f0f0783ffffe3ff

def z378 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0x04401ff011c00ffc 0x411007fc047003ff

def z379 : W := mkw 0x4e68800000000000 0x139a200000000000 0x044ce00000000000 0x0113380000000000

def z380 : W := mkw 0x63d3c9e486085215 0x18f4f27921821485 0x23c3e1f00e00701c 0x88f0f87c03801c07

def z381 : W := mkw 0x4fffdfedbb000691 0x53fff7fb6ec001a4 0x4fffffffee000703 0xd3fffffffb8001c0

def z382 : W := mkw 0x0000140000000480 0x0000050000000120 0x00001e0000000fe0 0x40000780000003f8

def z383 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0x044ce7fe11c388fc 0x411339ff8470e23f

def z384 : W := mkw 0x4fffdfedb0120001 0x13fff7fb6c048000 0xdffffffff03f8003 0xf7fffffffc0fe000

def z385 : W := mkw 0x8c2c1609701685a0 0x230b05825c05a168 0x0c3c1e01f01f87e1 0x030f07807c07e1f8

def z386 : W := mkw 0x6ffb8986ff3e5b14 0x9bfee261bfcf96c5 0xfbb3198fee3c7f1f 0xfeecc663fb8f1fc7

def z387 : W := mkw 0x21130086c42c5904 0x0844c021b10b1641 0xd833180fe03c7f03 0x760cc603f80f1fc0

def z388 : W := mkw 0x0ec01d50394004c8 0x43b007540e500132 0x0fc01ff011c000e3 0xc3f007fc04700038

def z389 : W := mkw 0x0cad5fed80000001 0x032b57fb60000000 0x4c3c1fffc0000003 0x530f07fff0000000

def z390 : W := mkw 0x8c2c1609301284a0 0x230b05824c04a128 0x8c0c1e0030038fe3 0x630307800c00e3f8

def z391 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x08301e0fe01c0fe1 0x420c0783f80703f8

def z392 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0x500fe7fe0023f8fc 0x5403f9ff8008fe3f

def z393 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0x704fe1fe01e3f01c 0x9c13f87f8078fc07

def z394 : W := mkw 0x4ffa9d503b4006d8 0x53fea7540ed001b6 0xeffffff03fc00fff 0xfbfffffc0ff003ff

def z395 : W := mkw 0x0000001000400048 0x0000000400100012 0x204001f001c0001c 0x8810007c00700007

def z396 : W := mkw 0x0000000000000000 0x0000000000000000 0xf003000000207002 0xbc00c00000081c00

def z397 : W := mkw 0x00801d50024006d8 0x40200754009001b6 0xab801ff02e000fff 0xeae007fc0b8003ff

def z398 : W := mkw 0xa1930986f63edfb4 0x2864c261bd8fb7ed 0xfbb3198ffe3fffff 0xfeecc663ff8fffff

def z399 : W := mkw 0x8e6c165b79768de8 0x639b0596de5da37a 0xdc7c1e7ff1ff8fe3 0x771f079ffc7fe3f8

def z400 : W := mkw 0x8c2c160970160580 0x230b05825c058160 0x4c3c1e0fe01c0703 0x530f0783f80701c0

def z401 : W := mkw 0x23d309d48f48525c 0x48f4c27523d21497 0x23c301f00fc0701c 0x88f0c07c03f01c07

def z402 : W := mkw 0x4fffffed8d896001 0x93fffffb63625800 0x6fffffffcfc07003 0xdbfffffff3f01c00

def z403 : W := mkw 0x01930986c0240900 0x0064c261b0090240 0xdbb3198fe03c0f03 0xf6ecc663f80f03c0

def z404 : W := mkw 0x4ffaa9003f9b6210 0x93feaa400fe6d884 0xfffff9803fffff1f 0xfffffe600fffffc7

def z405 : W := mkw 0x21130086c42c5904 0x0844c021b10b1641 0xf033018fc03c781e 0xfc0cc063f00f1e07

def z406 : W := mkw 0x0ec01d527b640fd8 0x43b007549ed903f6 0xfff01ffffffc0fff 0xfffc07ffffff03ff

def z407 : W := mkw 0x4f52a0003d896000 0x93d4a8000f625800 0xafc3e0003fc07003 0xabf0f8000ff01c00

def z408 : W := mkw 0x8ee81d517b5607d8 0x63ba07545ed581f6 0xaff01ff1ffdc0fff 0xebfc07fc7ff703ff

def z409 : W := mkw 0x100562bc00c1304c 0x040158af00304c13 0x644fe7fe01c0701e 0xd913f9ff80701c07

def z410 : W := mkw 0x0081098602201a14 0x0020426180880685 0xfb83198e2e207f1f 0xfee0c6638b881fc7

def z411 : W := mkw 0x5fffffffbbe1befd 0x57ffffffeef86fbf 0xffffffffffe3ffff 0xfffffffffff8ffff

def z412 : W := mkw 0x4ffa9d4000000000 0x13fea75000000000 0x4ffffff000000003 0xd3fffffc00000000

def z413 : W := mkw 0x319369b6c6ed7b5c 0x0c64da6db1bb5ed7 0xfbf3f9ffeffc7f1f 0xfefcfe7ffbff1fc7

def z414 : W := mkw 0x8c2c161b70768de8 0x230b0586dc1da37a 0xfc7c1ffff1ff8fff 0xff1f07fffc7fe3ff

def z415 : W := mkw 0x0080090002000210 0x0020024000800084 0x238001800e00001c 0x88e0006003800007

def z416 : W := mkw 0xcd3fd6aff0368da1 0x334ff5abfc0da368 0xdc3ffe0ff03f8fe3 0x770fff83fc0fe3f8

def z417 : W := mkw 0x8c28000270368da0 0x230a00009c0da368 0xdc3c0000303f8fe3 0x370f00000c0fe3f8

def z418 : W := mkw 0x1c2d76bf00e1b86c 0x070b5dafc0386e1b 0xfc7fffffd1e3f8ff 0xff1ffffff478fe3f

def z419 : W := mkw 0x0c28140030120480 0x030a05000c048120 0xdc3c1e00303f8fe3 0x770f07800c0fe3f8

def z420 : W := mkw 0x0ec11dd63b601edc 0x43b047758ed807b7 0xffc31ffe3fe07fff 0xfff0c7ff8ff81fff

def z421 : W := mkw 0x10857fff80e1b86d 0x04215fffe0386e1b 0xf44fffffd1e3f8fe 0xfd13fffff478fe3f

def z422 : W := mkw 0x4e68a00039932000 0x939a28000e64c800 0xf44fe00011e3f002 0xbd13f8000478fc00

def z423 : W := mkw 0x0112000004084000 0x0044800001021000 0x238300000e007000 0x88e0c00003801c00

def z424 : W := mkw 0x0000000000000000 0x0000000000000000 0x4830180fc0000003 0x520c0603f0000000

def z425 : W := mkw 0x8000000240248da0 0x2000000090092368 0x0000000000000fe0 0x00000000000003f8

def z426 : W := mkw 0x0c801d50324006d8 0x432007540c9001b6 0x8c001ff030000fff 0x630007fc0c0003ff

def z427 : W := mkw 0x5fffffef80a1b825 0x17fffffbe0286e09 0x5fffffffc023f003 0xd7fffffff008fc00

def z428 : W := mkw 0x6ffbbdd6ffff7fdc 0xdbfeef75bfffdff7 0xffffffffffffffff 0xffffffffffffffff

def z429 : W := mkw 0x2dbf1f8fc62c5b14 0x0b6fc7e3f18b16c5 0xffbf1f8fee3c7f1f 0xffefc7e3fb8f1fc7

def z430 : W := mkw 0x100562be3be1befc 0x440158af8ef86fbf 0xf44fe7fe3fe3fffe 0xfd13f9ff8ff8ffff

def z431 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x0bb01fffc0000001 0x42ec07fff0000000

def z432 : W := mkw 0x4f7aa0000d896000 0x93dea80003625800 0x6fffe0000fc07003 0x9bfff80003f01c00

def z433 : W := mkw 0x4fffdfef80208821 0x13fff7fbe0082208 0xdfffffffd02388e3 0xf7fffffff408e238

def z434 : W := mkw 0x011220003d9b6000 0x804488000f66d800 0xfbb300003ffff003 0xbeecc0000ffffc00

def z435 : W := mkw 0x4112a00004896000 0x9044a80001225800 0x0003e00000007000 0x0000f80000001c00

def z436 : W := mkw 0x20800900c2040310 0x08200240308100c4 0x00001801c0000700 0x00000600700001c0

def z437 : W := mkw 0x4ffabd41bd9b6001 0x93feaf506f66d800 0xfffff801fffff003 0xbffffe007ffffc00

def z438 : W := mkw 0xac2c160b763edfb4 0x2b0b0582dd8fb7ed 0xfc3c1e0ffe3fffff 0x7f0f0783ff8fffff

def z439 : W := mkw 0x0e40000039000000 0x039000000e400000 0x0b8000002e000001 0x02e000000b800000

def z440 : W := mkw 0x0240005009400048 0x4090001402500012 0x0040007001c00000 0x0010001c00700000

def z441 : W := mkw 0x1e4562be39e1b86c 0x079158af8e786e1b 0xffcfe7fe3fe3f8ff 0xfff3f9ff8ff8fe3f

def z442 : W := mkw 0x5ffffffd80c1304d 0x17ffffff60304c13 0x6fffffffc1c0701f 0xdbfffffff0701c07

def z443 : W := mkw 0x4ffa9d41bd1a4001 0x93fea7506f469000 0x0bb01801ee1c0001 0x02ec06007b870000

def z444 : W := mkw 0x0e40144000000000 0x0390051000000000 0x0440067000000000 0x0110019c00000000

def z445 : W := mkw 0x20010086c0241904 0x08004021b0090641 0x0000000fc0000000 0x00000003f0000000

def z446 : W := mkw 0x513fe2be04fbf86c 0x944ff8af813efe1b 0xf47fe7fe11fff8fe 0xfd1ff9ff847ffe3f

def z447 : W := mkw 0x21974baec62c5b14 0x0865d2ebb18b16c5 0xffffffffee3c7f1f 0xfffffffffb8f1fc7

def z448 : W := mkw 0x4fffdffd80400049 0x13fff7ff60100012 0xefffffffd1c008ff 0xfbfffffff470023f

def z449 : W := mkw 0x21920900c60c4310 0x08648240318310c4 0xfbb31801ee3c7703 0xbeecc6007b8f1dc0

def z450 : W := mkw 0x000542ac00000000 0x000150ab00000000 0x000007fe00000000 0x400001ff80000000

def z451 : W := mkw 0x4fffdffd824006d9 0x53fff7ff609001b6 0x4fffffffc0000fff 0xd3fffffff00003ff

def z452 : W := mkw 0x41bfcbad80000001 0x106ff2eb60000000 0x4bbff98fc0000003 0xd2effe63f0000000

def z453 : W := mkw 0x21130086c42c5904 0x0844c021b10b1641 0xfbb3000fee3c7003 0xbeecc003fb8f1c00

def z454 : W := mkw 0xce6cd66b70368da1 0x339b359adc0da368 0xdc7cfe7ff03f8fe3 0x771f3f9ffc0fe3f8

def z455 : W := mkw 0x0000200039932000 0x800008000e64c800 0x0000000011c38000 0x000000000470e000

def z456 : W := mkw 0x4f7ef6693d9b6001 0x93dfbd9a4f66d800 0xffffe6703ffff003 0xbffff99c0ffffc00

def z457 : W := mkw 0x6fffdfffff6c5fdd 0x5bfff7ffffdb17f7 0xfffffffffffc7fff 0xffffffffffff1fff

def z458 : W := mkw 0x02c009400b000210 0x40b0025002c00084 0x038000000e000000 0x00e0000003800000

def z459 : W := mkw 0x4ffedf6980000001 0x13ffb7da60000000 0x0ffcfe71c0000001 0x03ff3f9c70000000

def z460 : W := mkw 0x6ffaa900ff9f6310 0x9bfeaa403fe7d8c4 0xfffff801fffff703 0xbffffe007ffffdc0

def z461 : W := mkw 0x21920900c60c4310 0x08648240318310c4 0xabb01981ee1c0f1f 0xeaec06607b8703c7

def z462 : W := mkw 0x513fe2ae04bbf824 0x944ff8ab812efe09 0x503fe00e003ff000 0x140ff803800ffc00

def z463 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0x2383198fce007f1c 0xc8e0c663f3801fc7

def z464 : W := mkw 0x100562ae00a1b824 0x040158ab80286e09 0xf00fe18e0023f81e 0xfc03f8638008fe07

def z465 : W := mkw 0x8ec01d527b768ff8 0x63b007549edda3fe 0xbfc01ff03fff8fff 0xeff007fc0fffe3ff

def z466 : W := mkw 0x00001450004004c8 0x4000051400100132 0x00000670000000e0 0x0000019c00000038

def z467 : W := mkw 0x0000200000812000 0x0000080000204800 0x2043e00001c07000 0x8810f80000701c00

def z468 : W := mkw 0x9c2c361b70f7bdec 0x270b0d86dc3def7b 0xfc3c1e0ff1ffffff 0x7f0f0783fc7fffff

def z469 : W := mkw 0x4f7eb6093d9b6000 0x93dfad824f66d800 0xfffffe0ffffff003 0xffffff83fffffc00

def z470 : W := mkw 0x21932986ffbf7b14 0x8864ca61bfefdec5 0xfbb3198fffffff1f 0xfeecc663ffffffc7

def z471 : W := mkw 0x8000000240368920 0x20000000900da248 0x10000000003f8000 0x04000000000fe000

def z472 : W := mkw 0xadba1d01f61e4790 0x2b6e87407d8791e4 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z473 : W := mkw 0x902d62bf40f7b96c 0x240b58afd03dee5b 0xf47fe7ffd1fff8fe 0xfd1ff9fff47ffe3f

def z474 : W := mkw 0x9c2c763930d3a4e8 0x270b1d8e4c34e93a 0x044ce67011c380e0 0x0113399c0470e038

def z475 : W := mkw 0x0001008400000000 0x0000402100000000 0x4003018e00000002 0xd000c06380000000

def z476 : W := mkw 0x1004423800408068 0x0401108e0010201a 0x00000670000000e0 0x0000019c00000038

def z477 : W := mkw 0xcffebf5b7fffeff8 0xf3ffafd6dffffbfe 0xffffffffffffffff 0xffffffffffffffff

def z478 : W := mkw 0x0c00140270240d80 0x030005009c090360 0xdc301e0ff03c0fe3 0x770c0783fc0f03f8

def z479 : W := mkw 0x00000010024006d8 0x40000004009001b6 0x0000000000000ffc 0x00000000000003ff

def z480 : W := mkw 0x8c04160b70248da0 0x23010582dc092368 0x8c001e0ff0000fe3 0x63000783fc0003f8

def z481 : W := mkw 0x2d931d86f62c5f94 0x0b64c761bd8b17e5 0xffb31f8ffe3c7fff 0xffecc7e3ff8f1fff

def z482 : W := mkw 0x4ee8bd503bd326d8 0xd3ba2f540ef4c9b6 0xafccfff03fc38fff 0xebf33ffc0ff0e3ff

def z483 : W := mkw 0x11976bbe80e1b86c 0x0465daefa0386e1b 0xffffffffd1e3f8ff 0xfffffffff478fe3f

def z484 : W := mkw 0xcf7eb6093d9be4a0 0xb3dfad824f66f928 0xffffe6003ffff0e3 0xbffff9800ffffc38

def z485 : W := mkw 0x43d3e9e48d896001 0x90f4fa7923625800 0x23c3e1f00fc07000 0x88f0f87c03f01c00

def z486 : W := mkw 0x9c2d76af70b7bda4 0x270b5dabdc2def69 0xdc3ffe0ff03fffe3 0x770fff83fc0ffff8

def z487 : W := mkw 0x5fffffffbdfbf86d 0x97ffffffef7efe1b 0xfffffffffffff8ff 0xfffffffffffffe3f

def z488 : W := mkw 0x0eec1f593b4006d8 0x43bb07d64ed001b6 0xeffc1fffffc00fff 0xfbff07fffff003ff

def z489 : W := mkw 0x23d309d6cf6c5b5c 0x48f4c275b3db16d7 0xfbf319ffeffc7f1f 0xfefcc67ffbff1fc7

def z490 : W := mkw 0x0c2c160b00208820 0x030b0582c0082208 0xdc3c1e0fd02388e3 0x770f0783f408e238

def z491 : W := mkw 0x5f7be0b43ddb704c 0x97def82d0f76dc13 0xffffe1f03ffff01f 0xbffff87c0ffffc07

def z492 : W := mkw 0x0001208600a13804 0x0000482180284e01 0xf44fe18e11e3f81e 0xfd13f8638478fe07

def z493 : W := mkw 0x8e6c1659395284e8 0x639b05964e54a13a 0x044c067011c380e0 0x0113019c0470e038

def z494 : W := mkw 0x20000000460c4310 0x08000000118310c4 0x000000002e1c0700 0x000000000b8701c0

def z495 : W := mkw 0x0fd31dd4bb4006d8 0x43f4c7752ed001b6 0xeff31fffffc00fff 0xfbfcc7fffff003ff

def z496 : W := mkw 0x100000120060986c 0x040000048018261b 0x00000000000008fc 0x000000000000023f

def z497 : W := mkw 0x6f7aa0027fbf7b14 0x9bdea8009fefdec5 0xffffe0003fffff1f 0xbffff8000fffffc7

def z498 : W := mkw 0x4240c06000000001 0x1090301800000000 0x0040e07000000000 0x0010381c00000000

def z499 : W := mkw 0x8c28140170160580 0x230a05005c058160 0x8c301e01f01c0fe3 0x630c07807c0703f8

def z500 : W := mkw 0x61bba986c6bf7b14 0x986eea61b1afdec5 0xfbbff98fee3fff1f 0xfeeffe63fb8fffc7

def z501 : W := mkw 0x00855ffd824006d9 0x402157ff609001b6 0x00001fffc0000ffc 0x400007fff00003ff

def z502 : W := mkw 0x5e6df6ff00e1b86d 0x179b7dbfc0386e1b 0xf44fe7fe11e3f8fe 0xfd13f9ff8478fe3f

def z503 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x07cfe7f000000000 0x81f3f9fc00000000

def z504 : W := mkw 0x21120002462c5b14 0x08448000918b16c5 0xfbb300002e3c7f1f 0xbeecc0000b8f1fc7

def z505 : W := mkw 0x802c020b40368920 0x200b0082d00da248 0xd43c060fd03f88e2 0x750f0183f40fe238

def z506 : W := mkw 0x0c00140000000000 0x0300050000000000 0x0c001e0000000003 0x4300078000000000

def z507 : W := mkw 0x4f7a800030120000 0x13dea0000c048000 0xdfffe000303f8003 0xb7fff8000c0fe000

def z508 : W := mkw 0x0192090006084210 0x0064824001821084 0xfbb319802e3c7f1f 0xfeecc6600b8f1fc7

def z509 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x940c0600303f8fe0 0x250301800c0fe3f8

def z510 : W := mkw 0x8000000070160580 0x200000001c058160 0x00000000201c0700 0x00000000080701c0

def z511 : W := mkw 0x21930984c60c5314 0x0864c261318314c5 0x2bb31981ee1c771d 0x8aecc6607b871dc7

def z512 : W := mkw 0x0c28200030932000 0x030a08000c24c800 0xfc7fe00031fff003 0xbf1ff8000c7ffc00

def z513 : W := mkw 0x4eecdf793b4006d9 0x53bb37de4ed001b6 0xafccfff03fc00fff 0xebf33ffc0ff003ff

def z514 : W := mkw 0x4e68a0003d9b6000 0x939a28000f66d800 0xb44ce0003ffff000 0x2d1338000ffffc00

def z515 : W := mkw 0x0c2c160930000480 0x030b05824c000120 0xcc3c1e0ff0000fe3 0x730f0783fc0003f8

def z516 : W := mkw 0x6ffb9dc7c62c5b15 0x1bfee771f18b16c5 0xfbb3198fee3c7f1f 0xfeecc663fb8f1fc7

def z517 : W := mkw 0x900562be70f7bdec 0x240158af9c3def7b 0xf44fe7fe31fffffe 0xfd13f9ff8c7fffff

def z518 : W := mkw 0x0000001000400048 0x0000000400100012 0x0440067011c000e0 0x0110019c04700038

def z519 : W := mkw 0x6ffba984bf9b7214 0x9bfeea612fe6dc85 0xffffe1803ffff01f 0xbffff8600ffffc07

def z520 : W := mkw 0x0e40140039000480 0x039005000e400120 0xafc01e003fc00fe3 0xebf007800ff003f8

def z521 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0x27cfe0001fc3f000 0x89f3f80007f0fc00

def z522 : W := mkw 0x4113c0a480000001 0x1044f02920000000 0x0003e00000000000 0x0000f80000000000

def z523 : W := mkw 0x63d3a9848f897214 0x98f4ea6123e25c85 0x23c3e1800fc0701c 0x88f0f86003f01c07

def z524 : W := mkw 0x0080090002000210 0x0020024000800084 0x0000198000000f1c 0x40000660000003c7

def z525 : W := mkw 0xcf7ab4017d9f6580 0xb3dead005f67d960 0xfffff801fffff703 0xbffffe007ffffdc0

def z526 : W := mkw 0xce6cb60b79b7ada0 0xb39b2d82de6deb68 0xdc7cfe0ff1ff8fe3 0x771f3f83fc7fe3f8

def z527 : W := mkw 0x413fe2ad849b6001 0x904ff8ab6126d800 0x503fe00fc03ff000 0x140ff803f00ffc00

def z528 : W := mkw 0xcfffffeffdbfeda1 0xb3fffffbff6ffb68 0xffffffffffffffe3 0xfffffffffffffff8

def z529 : W := mkw 0x0000000000000000 0x0000000000000000 0x444fe00000000002 0x9113f80000000000

def z530 : W := mkw 0x0112000000000000 0x0044800000000000 0x4bb3000000000003 0x92ecc00000000000

def z531 : W := mkw 0x100160b600e1b86c 0x0400582d80386e1b 0xb043e1f011e3f8fc 0xac10f87c0478fe3f

def z532 : W := mkw 0x00002000049b6000 0x800008000126d800 0x10000000003ff000 0x04000000000ffc00

def z533 : W := mkw 0x4ffabd403d9b6000 0x93feaf500f66d800 0xfffffff03ffff003 0xfffffffc0ffffc00

def z534 : W := mkw 0x0eec1f4900000000 0x03bb07d240000000 0x4ffc1fffc0000003 0xd3ff07fff0000000

def z535 : W := mkw 0x0080090000000000 0x0020024000000000 0x0b80198000000003 0xc2e0066000000000

def z536 : W := mkw 0xdf7ff6bf7dfffdec 0xb7dffdafdf7fff7b 0xffffffffffffffff 0xffffffffffffffff

def z537 : W := mkw 0x4f7a800004084000 0x13dea00001021000 0xffffe0002e3c7003 0xbffff8000b8f1c00

def z538 : W := mkw 0x413fc2ad80000001 0x104ff0ab60000000 0x447fe7ffc0000002 0xd11ff9fff0000000

def z539 : W := mkw 0x43d7cbec80000001 0x10f5f2fb20000000 0x47cfe7fe00000002 0xd1f3f9ff80000000

def z540 : W := mkw 0x0fd31dc480000000 0x03f4c77120000000 0x4ff31fffc0000003 0xd3fcc7fff0000000

def z541 : W := mkw 0x20010086462c5b14 0x08004021918b16c5 0xf003018e2e3c7f1e 0xfc00c0638b8f1fc7

def z542 : W := mkw 0xafff1fdfff7edffc 0x6bffc7f7ffdfb7ff 0xffff1fffffffffff 0xffffc7ffffffffff

def z543 : W := mkw 0x6fffdfefc2241b15 0x1bfff7fbf08906c5 0x4fffffffc0000f1f 0xd3fffffff00003c7

def z544 : W := mkw 0xce6cd669301284a1 0x339b359a4c04a128 0x044ce670100380e0 0x0113399c0400e038

def z545 : W := mkw 0x000542bc00400048 0x000150af00100012 0xe44fe7fe11c008fe 0xf913f9ff8470023f

def z546 : W := mkw 0x53d3e9f480c1304d 0x14f4fa7d20304c13 0x23c3e1f001c0701c 0x88f0f87c00701c07

def z547 : W := mkw 0x01975fed80000001 0x0065d7fb60000000 0x4bb31fffc0000003 0xd2ecc7fff0000000

def z548 : W := mkw 0x31976baec6adfb34 0x0c65daebb1ab7ecd 0xfbbff98fee3fff1f 0xfeeffe63fb8fffc7

def z549 : W := mkw 0x100160b400c1304c 0x0400582d00304c13 0xa443e7f011c078fe 0xe910f9fc04701e3f

def z550 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0x0fc01e703fc007e1 0x03f0079c0ff001f8

def z551 : W := mkw 0x0ec01d5000400048 0x03b0075400100012 0xafc01ff011c008ff 0xebf007fc0470023f

def z552 : W := mkw 0x2ec11dd6fb641fdc 0x4bb04775bed907f7 0xafc01fffffc00fff 0xebf007fffff003ff

def z553 : W := mkw 0x4f7aa0103fdb66d8 0xd3dea8040ff6d9b6 0xffffe0003fffffff 0xbffff8000fffffff

def z554 : W := mkw 0x0c2c020a30328820 0x030b00828c0ca208 0xdc3c060e303f88e3 0x770f01838c0fe238

def z555 : W := mkw 0x21975fefc62c5b15 0x0865d7fbf18b16c5 0xfbb31fffee3c7f1f 0xfeecc7fffb8f1fc7

def z556 : W := mkw 0x000000100b400258 0x4000000402d00096 0x200000000fc0001c 0x0800000003f00007

def z557 : W := mkw 0x4ffaa9503fdb6258 0xd3feaa540ff6d896 0xffffe1f03ffff01f 0xbffff87c0ffffc07

def z558 : W := mkw 0x111762be04e9f86c 0x0445d8af813a7e1b 0xffffe7fe3ffff8ff 0xfffff9ff8ffffe3f

def z559 : W := mkw 0x0000000030120000 0x000000000c048000 0x90000000303f8000 0x240000000c0fe000

def z560 : W := mkw 0xcfffdfefc0248da1 0x33fff7fbf0092368 0x4fffffffc0000fe3 0xd3fffffff00003f8

def z561 : W := mkw 0x4d3aa000349b6000 0x934ea8000d26d800 0xdc3fe000303ff003 0x370ff8000c0ffc00

def z562 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0xbbb000003ffff001 0x2eec00000ffffc00

def z563 : W := mkw 0x413aa000049b6000 0x904ea8000126d800 0xf47fe00011fff002 0xbd1ff800047ffc00

def z564 : W := mkw 0x20811dd6c2641fdc 0x48204775b09907f7 0x00001fffc0000ffc 0x400007fff00003ff

def z565 : W := mkw 0x802c020900128020 0x200b00824004a008 0x000c000000038000 0x000300000000e000

def z566 : W := mkw 0x000140a400000000 0x0000502900000000 0x0043e1f000000000 0x8010f87c00000000

def z567 : W := mkw 0x21931dd6c66c5fdc 0x4864c775b19b17f7 0xfbb31fffee3c7fff 0xfeecc7fffb8f1fff

def z568 : W := mkw 0x0193098484084000 0x0064c26121021000 0xfbb3198fee3c7003 0xfeecc663fb8f1c00

def z569 : W := mkw 0x4f7a80003d1a4000 0x93dea0000f469000 0xdfbc00003e3f8003 0x37ef00000f8fe000

def z570 : W := mkw 0x100160a400813004 0x0400582900204c01 0x0003e00000007000 0x0000f80000001c00

def z571 : W := mkw 0x100542be0060986c 0x040150af8018261b 0xa44007fe11c008fe 0xe91001ff8470023f

def z572 : W := mkw 0x4240a00009812000 0x9090280002604800 0x0040e00001c00000 0x0010380000700000

def z573 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0x5033198fc03c7f1c 0x540cc663f00f1fc7

def z574 : W := mkw 0x2fd21d40ff0c4790 0x4bf487503fc311e4 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z575 : W := mkw 0x0ec01d50024006d8 0x43b00754009001b6 0x0fc01ff000000fff 0xc3f007fc000003ff

def z576 : W := mkw 0x100020123be1befc 0x440008048ef86fbf 0xb00000003fe3fffc 0x2c0000000ff8ffff

def z577 : W := mkw 0x21920902c62c5b14 0x08648240b18b16c5 0xbbb01801ee3c7f1d 0x2eec06007b8f1fc7

def z578 : W := mkw 0x0004020800000000 0x0001008200000000 0x440c060e00000002 0x5103018380000000

def z579 : W := mkw 0x0c2c160930120000 0x030b05824c048000 0xdc3c1e0ff03f8003 0x770f0783fc0fe000

def z580 : W := mkw 0xadbb1d87f63e5f94 0x2b6ec761fd8f97e5 0xfbb3198fee3c7f1f 0xfeecc663fb8f1fc7

def z581 : W := mkw 0x0081098480000000 0x0020426120000000 0x0000198fc0000000 0x40000663f0000000

def z582 : W := mkw 0x100542be0060986c 0x040150af8018261b 0xf00307fe002078fe 0xfc00c1ff80081e3f

def z583 : W := mkw 0x0112000004084000 0x0044800001021000 0x50330000003c7000 0x140cc000000f1c00

def z584 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0x2bf3e0002fdc7001 0x8afcf8000bf71c00

def z585 : W := mkw 0x9c2d76bf30f3bcec 0x270b5dafcc3cef3b 0xf44fe7fe11e3f8fe 0xfd13f9ff8478fe3f

def z586 : W := mkw 0x0000000000000000 0x0000000000000000 0xa440000011c00002 0xa910000004700000

def z587 : W := mkw 0x12c169f40bc1325c 0x44b05a7d02f04c97 0x23c3e1f00fc0701c 0x88f0f87c03f01c07

def z588 : W := mkw 0x0000200000812000 0x0000080000204800 0x500fe0000023f000 0x1403f8000008fc00

def z589 : W := mkw 0x100542ae00209824 0x040150ab80082609 0x0000000e00000000 0x0000000380000000

def z590 : W := mkw 0x4f7a800000000000 0x13dea00000000000 0x0bb0000000000001 0x02ec000000000000

def z591 : W := mkw 0x31932996c6edfb7c 0x0c64ca65b1bb7edf 0xfbb3198fffffffff 0xfeecc663ffffffff

def z592 : W := mkw 0xefffdfeff63edfb5 0x3bfff7fbfd8fb7ed 0xfffffffffe3fffff 0xffffffffff8fffff

def z593 : W := mkw 0x4f7a80003d1a4000 0x93dea0000f469000 0x4fffe0002e1c0003 0x93fff8000b870000

def z594 : W := mkw 0x5ffffffe3ffbfefc 0xd7ffffff8ffeffbf 0xfffffffe3fffffff 0xffffffff8fffffff

def z595 : W := mkw 0x8c28140130120480 0x230a05004c048120 0x0000000000000000 0x0000000000000000

def z596 : W := mkw 0x1004623a00e1b86c 0x0401188e80386e1b 0xb44ce67011e3f8fc 0x2d13399c0478fe3f

def z597 : W := mkw 0x0005028e00209824 0x000140a380082609 0xf40f078e1023f8fe 0xfd03c1e38408fe3f

def z598 : W := mkw 0x4028a00000932000 0x900a28000024c800 0x000ce00000038000 0x000338000000e000

def z599 : W := mkw 0x1000201200e1b86c 0x0400080480386e1b 0xb44007f011e3f8fe 0xed1001fc0478fe3f

def z600 : W := mkw 0x200020027fbf7b14 0x880008009fefdec5 0xb00000003fffff1c 0x2c0000000fffffc7

def z601 : W := mkw 0x413aa0003d9b6000 0x904ea8000f66d800 0xf03fe0003ffff000 0x3c0ff8000ffffc00

def z602 : W := mkw 0x0e401450394004c8 0x439005140e500132 0xa44007f011c008fe 0xe91001fc0470023f

def z603 : W := mkw 0x30856bbec2e5bb7c 0x0c215aefb0b96edf 0xf44fffffd1e3fffe 0xfd13fffff478ffff

def z604 : W := mkw 0x10857ffe02e1befc 0x44215fff80b86fbf 0xf44ffffe11e3fffe 0xfd13ffff8478ffff

def z605 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0x5bb3180fee3c7701 0x16ecc603fb8f1dc0

def z606 : W := mkw 0x4f7a800039000000 0x13dea0000e400000 0xefffe0003fc00003 0xbbfff8000ff00000

def z607 : W := mkw 0x21970b8ec62cdb34 0x0865c2e3b18b36cd 0xffbf1f8ffe3fffff 0xffefc7e3ff8fffff

def z608 : W := mkw 0x000000003d1a4000 0x800000000f469000 0x000000002e1c0000 0x000000000b870000

def z609 : W := mkw 0x1ec57ffe00e1b86c 0x07b15fff80386e1b 0xffcffffe11e3f8ff 0xfff3ffff8478fe3f

def z610 : W := mkw 0x0ec01d403b000690 0x43b007500ec001a4 0xab8019802e000f1f 0xeae006600b8003c7

def z611 : W := mkw 0x8004160b40248da0 0x20010582d0092368 0xd40c1e0fd0238fe2 0x75030783f408e3f8

def z612 : W := mkw 0x20810986c62c5b14 0x08204261b18b16c5 0xb000198fee3c7f1c 0x6c000663fb8f1fc7

def z613 : W := mkw 0xadbe1f0bf63ecfb0 0x2b6f87c2fd8fb3ec 0xdfbc1e0ffe3f8fe3 0x77ef0783ff8fe3f8

def z614 : W := mkw 0x0ec01d403b000690 0x43b007500ec001a4 0xafc018003fc00703 0xabf006000ff001c0

def z615 : W := mkw 0x0c04160a30208ca0 0x030105828c082328 0xdc0c1e0e30238fe3 0x770307838c08e3f8

def z616 : W := mkw 0x1000200200a1b824 0x0400080080286e09 0x100000000023f000 0x040000000008fc00

def z617 : W := mkw 0x0001008640241904 0x0000402190090641 0xf833198fe03c7f1f 0xfe0cc663f80f1fc7

def z618 : W := mkw 0x402cc22900000001 0x100b308a40000000 0x000ce00000000000 0x0003380000000000

def z619 : W := mkw 0xcf7aa0027dbfeda0 0xb3dea8009f6ffb68 0xffffe0003fffffe3 0xbffff8000ffffff8

def z620 : W := mkw 0x0f5200003d084000 0x03d480000f421000 0xfff300003ffc7003 0xbffcc0000fff1c00

def z621 : W := mkw 0x0e4000103b4006d8 0x439000040ed001b6 0xafc000003fc00fff 0xabf000000ff003ff

def z622 : W := mkw 0xcf7e960b7d3ecda0 0xb3dfa582df4fb368 0xdfbc1e0ffe3f8fe3 0x77ef0783ff8fe3f8

def z623 : W := mkw 0x1004623800c1a068 0x0401188e0030681a 0xf44fe67011e3f0e2 0xbd13f99c0478fc38

def z624 : W := mkw 0x02c009503b4006d8 0x40b002540ed001b6 0xa3c001f03fc00ffc 0xa8f0007c0ff003ff

def z625 : W := mkw 0x0d3a0000341a4000 0x034e80000d069000 0xffbf00003e3ff003 0xbfefc0000f8ffc00

def z626 : W := mkw 0x413a800000000000 0x104ea00000000000 0x403fe00000000000 0x100ff80000000000

def z627 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0x73b3018fce3c701c 0x9cecc063f38f1c07

def z628 : W := mkw 0x2193098486085214 0x0864c26121821485 0xab8319802e007f1f 0xeae0c6600b801fc7

def z629 : W := mkw 0x0ec01d4000000000 0x03b0075000000000 0x0b80180000000001 0x02e0060000000000

def z630 : W := mkw 0x800000127b768ff8 0x600000049edda3fe 0xb00000003fff8ffc 0x2c0000000fffe3ff

def z631 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0x0bb0198fee1c0f1d 0x42ec0663fb8703c7

def z632 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0x547fe00011fff000 0x151ff800047ffc00

def z633 : W := mkw 0x0000000200208820 0x0000000080082208 0x90000000102388e0 0x240000000408e238

def z634 : W := mkw 0xcf7e960b70368da0 0x33dfa582dc0da368 0xdffffe0ff03f8fe3 0xf7ffff83fc0fe3f8

def z635 : W := mkw 0x0ec01d500b400258 0x43b0075402d00096 0x2fc01ff00fc0001f 0xcbf007fc03f00007

def z636 : W := mkw 0x8cac1f5b72768ff8 0x632b07d6dc9da3fe 0xdc3c1ffff03f8fff 0x770f07fffc0fe3ff

def z637 : W := mkw 0x20810986c2241b14 0x08204261b08906c5 0xf003198fc0207f1e 0xfc00c663f0081fc7

def z638 : W := mkw 0xa1971f8fc62cdfb4 0x2865c7e3f18b37ed 0xfbb31f8fee3c7fff 0xfeecc7e3fb8f1fff

def z639 : W := mkw 0x21930996c66c5b5c 0x0864c265b19b16d7 0xfff31ffffffc7fff 0xfffcc7ffffff1fff

def z640 : W := mkw 0x5f7ee2383ddbe068 0x97dfb88e0f76f81a 0xffffe6703ffff0e3 0xbffff99c0ffffc38

def z641 : W := mkw 0x0000200000812000 0x0000080000204800 0xb000000011e3f000 0x2c0000000478fc00

def z642 : W := mkw 0x900556bf40649dec 0x240155afd019277b 0x00001fffc0000ffc 0x400007fff00003ff

def z643 : W := mkw 0x1000201200e1b86c 0x0400080480386e1b 0xf44fe00011e3f8fe 0xbd13f8000478fe3f

def z644 : W := mkw 0x0c28000030120000 0x030a00000c048000 0x040c000010038000 0x010300000400e000

def z645 : W := mkw 0x0000000240240900 0x0000000090090240 0x90000000203c0f00 0x24000000080f03c0

def z646 : W := mkw 0x4f7fc2ad80000001 0x13dff0ab60000000 0x4fffe00fc0000003 0x93fff803f0000000

def z647 : W := mkw 0x8c2c020b70368920 0x230b0082dc0da248 0xdc3c000ff03f8003 0x370f0003fc0fe000

def z648 : W := mkw 0x0004422800000000 0x0001108a00000000 0x044ce67000000000 0x0113399c00000000

def z649 : W := mkw 0xcf7a94017d1e4580 0xb3dea5005f479160 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z650 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0x544fe67e11e3f0e0 0x1513f99f8478fc38

def z651 : W := mkw 0x20000002442c5904 0x08000000910b1641 0x10000000003c7000 0x04000000000f1c00

def z652 : W := mkw 0x8004020b40248920 0x20010082d0092248 0x0000000fc0000000 0x00000003f0000000

def z653 : W := mkw 0x0000000030000480 0x000000000c000120 0x8000000030000fe0 0x200000000c0003f8

def z654 : W := mkw 0x0113008604285804 0x0044c021810a1601 0xfbb3018e2e3c781f 0xfeecc0638b8f1e07

def z655 : W := mkw 0x5f7aa0123dfbf86c 0x97dea8048f7efe1b 0xffffe0003ffff8ff 0xbffff8000ffffe3f

def z656 : W := mkw 0x0ec009003b000210 0x03b002400ec00084 0xafc019803fc00f1f 0xebf006600ff003c7

def z657 : W := mkw 0x2000000242241b14 0x08000000908906c5 0x0000000000000f1c 0x00000000000003c7

def z658 : W := mkw 0x21930986c2241b14 0x0864c261b08906c5 0x4bb3198fc0000f1f 0xd2ecc663f00003c7

def z659 : W := mkw 0x21930984c60c4310 0x0864c261318310c4 0x4bb3198fee1c0703 0xd2ecc663fb8701c0

def z660 : W := mkw 0x000000103b4006d8 0x400000040ed001b6 0xa44007f03fc00ffe 0xe91001fc0ff003ff

def z661 : W := mkw 0x4fffffedb9932001 0x93fffffb6e64c800 0x4fffffffd1c38003 0xd3fffffff470e000

def z662 : W := mkw 0x0193098482000210 0x0064c26120800084 0xebb3198fee000f1f 0xfaecc663fb8003c7

def z663 : W := mkw 0x4e68800039120000 0x939a20000e448000 0x0000000000000000 0x0000000000000000

def z664 : W := mkw 0x4ffbdde580000001 0x13fef77960000000 0x0bf3f9f1c0000001 0x82fcfe7c70000000

def z665 : W := mkw 0x4352a0000d896000 0x90d4a80003625800 0xf7cfe0001fe3f002 0xbdf3f80007f8fc00

def z666 : W := mkw 0x12c56bfe0be1ba7c 0x44b15aff82f86e9f 0xf7cfe7fe1fe3f8fe 0xfdf3f9ff87f8fe3f

def z667 : W := mkw 0x10855fff8060986d 0x042157ffe018261b 0x00001fffc00008fc 0x400007fff000023f

def z668 : W := mkw 0x0c2c160b40240900 0x030b0582d0090240 0xdc3c1e0fe03c0f03 0x770f0783f80f03c0

def z669 : W := mkw 0x300562be46edfb7c 0x0c0158af91bb7edf 0xf44fe7fe3ffffffe 0xfd13f9ff8fffffff

def z670 : W := mkw 0x2fd31dd4bf4856dc 0x4bf4c7752fd215b7 0xafc31ff03fc07fff 0xebf0c7fc0ff01fff

def z671 : W := mkw 0x8028000140160100 0x200a000050058040 0x00300001c01c0000 0x000c000070070000

def z672 : W := mkw 0x00801d4000000000 0x0020075000000000 0x00001ff000000000 0x400007fc00000000

def z673 : W := mkw 0xc13ea20b44bfe920 0xb04fa882d12ffa48 0x503fe00fc03ff000 0x140ff803f00ffc00

def z674 : W := mkw 0x4f7ab4503ddb64c8 0xd3dead140f76d932 0xffffe6703ffff0e3 0xbffff99c0ffffc38

def z675 : W := mkw 0x21930996ff6c5fdc 0x4864c265bfdb17f7 0xfbb3198ffffc7fff 0xfeecc663ffff1fff

def z676 : W := mkw 0x0000001000400048 0x0000000400100012 0x000007f0000008fc 0x400001fc0000023f

def z677 : W := mkw 0x1e44767839c1a4e8 0x47911d9e0e70693a 0x044ce67011c380e0 0x0113399c0470e038

def z678 : W := mkw 0x0ec55fec00000000 0x03b157fb00000000 0x4fcffffe00000003 0xd3f3ffff80000000

def z679 : W := mkw 0x8cad5feff0368da1 0x232b57fbfc0da368 0xdc3c1ffff03f8fe3 0x770f07fffc0fe3f8

def z680 : W := mkw 0x900576bf40e5bdec 0x24015dafd0396f7b 0xf44fffffd1e3fffe 0xfd13fffff478ffff

def z681 : W := mkw 0x5ffffffd80c1a069 0x17ffffff6030681a 0x4fffffffd1c380e3 0xd3fffffff470e038

def z682 : W := mkw 0x0193098480000000 0x0064c26120000000 0x0383018000000000 0x80e0c06000000000

def z683 : W := mkw 0x0e40144039000480 0x439005100e400120 0x0000000000000000 0x0000000000000000

def z684 : W := mkw 0x43d2a9500fc96258 0xd0f4aa5403f25896 0x23c3e1f00fc0701c 0x88f0f87c03f01c07

def z685 : W := mkw 0x8c2d168f70369da4 0x230b45a3dc0da769 0xfc3f1f8ff03fffff 0xff0fc7e3fc0fffff

def z686 : W := mkw 0x7fffebbefffffb7c 0x9ffffaefbffffedf 0xffffffffffffffff 0xffffffffffffffff

def z687 : W := mkw 0x9c2d56bf70769dec 0x270b55afdc1da77b 0xdc3c1ffff03f8fff 0x770f07fffc0fe3ff

def z688 : W := mkw 0x0080090002000210 0x0020024000800084 0x0b8018002e000701 0x02e006000b8001c0

def z689 : W := mkw 0xcfffdffffb768ff9 0x73fff7fffedda3fe 0xffffffffffff8fff 0xffffffffffffe3ff

def z690 : W := mkw 0x4fffdfefc0240901 0x13fff7fbf0090240 0xdfffffffe03c0f03 0xf7fffffff80f03c0

def z691 : W := mkw 0x5fffdfff8060986d 0x17fff7ffe018261b 0x4fffffffc00008ff 0xd3fffffff000023f

def z692 : W := mkw 0x000020000d896000 0x8000080003625800 0x200000000fc07000 0x0800000003f01c00

def z693 : W := mkw 0x0ec55ffdbb4006d9 0x43b157ff6ed001b6 0xafc01fffffc00fff 0xebf007fffff003ff

def z694 : W := mkw 0x20810986c2241b14 0x08204261b08906c5 0xab80198fee000f1f 0xeae00663fb8003c7

def z695 : W := mkw 0x0000000000000000 0x0000000000000000 0xd40c000010238002 0x350300000408e000

def z696 : W := mkw 0x0dbf1f8d80000000 0x036fc7e360000000 0x4fbf1f8fc0000003 0xd3efc7e3f0000000

def z697 : W := mkw 0x4fd3ddf4bb4006d9 0x53f4f77d2ed001b6 0xafc3fff03fc00fff 0xebf0fffc0ff003ff

def z698 : W := mkw 0x4fffffed849b6001 0x93fffffb6126d800 0x5fffffffc03ff003 0xd7fffffff00ffc00

def z699 : W := mkw 0x2192090086084210 0x0864824021821084 0x038000000e000000 0x00e0000003800000

def z700 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0x0b801ff02e000ffd 0x42e007fc0b8003ff

def z701 : W := mkw 0x100140b40040104c 0x0400502d00100413 0x000001f00000001c 0x0000007c00000007

def z702 : W := mkw 0x1ec17df43bc136dc 0x47b05f7d0ef04db7 0xafc3fff03fc07fff 0xebf0fffc0ff01fff

def z703 : W := mkw 0x4ffe9f4980000001 0x13ffa7d260000000 0x4fbc1e0fc0000003 0x53ef0783f0000000

def z704 : W := mkw 0x8004160b40248da0 0x20010582d0092368 0xd8301e0fe03c0fe3 0x760c0783f80f03f8

def z705 : W := mkw 0x0e401450394004c8 0x439005140e500132 0x8c401e7031c00fe3 0x6310079c0c7003f8

def z706 : W := mkw 0x4ffbc9e480000001 0x13fef27920000000 0x4fffe1f000000003 0x93fff87c00000000

def z707 : W := mkw 0x2f5314d6fd6c5dcc 0x4bd4c535bf5b1773 0x5473067fd1fc70e0 0x151cc19ff47f1c38

def z708 : W := mkw 0x100562bf80e1b86d 0x040158afe0386e1b 0xf44fe7ffd1e3f8fe 0xfd13f9fff478fe3f

def z709 : W := mkw 0x0004221a00e1a868 0x0001088680386a1a 0xf44fe7fe11e3f8fe 0xfd13f9ff8478fe3f

def z710 : W := mkw 0x4ffbdde580000001 0x13fef77960000000 0x4bf3f9ffc0000003 0xd2fcfe7ff0000000

def z711 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0xfffff98fee3c7f1f 0xfffffe63fb8f1fc7

def z712 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x0bf3ffffc0000001 0xc2fcfffff0000000

def z713 : W := mkw 0x9c2974b570d735cc 0x270a5d2d5c35cd73 0x2873f9f1e1dc771d 0x8a1cfe7c78771dc7

def z714 : W := mkw 0x41bfdfed80000001 0x106ff7fb60000000 0x4bbfffffc0000003 0xd2effffff0000000

def z715 : W := mkw 0x8e6c160b79368da0 0x239b0582de4da368 0xdc7c1e0ff1ff8fe3 0x771f0783fc7fe3f8

def z716 : W := mkw 0x4fffdfed89000001 0x13fff7fb62400000 0x6fffffffcfc00003 0xdbfffffff3f00000

def z717 : W := mkw 0x63d3a9d48fc9725c 0xd8f4ea7523f25c97 0x23c3e1f00fc0701c 0x88f0f87c03f01c07

def z718 : W := mkw 0x8c2c1609701685a0 0x230b05825c05a168 0x4c3c1e0ff01f87e3 0x530f0783fc07e1f8

def z719 : W := mkw 0x0ec55fed80000001 0x03b157fb60000000 0x4fcfffffc0000003 0xd3f3fffff0000000

def z720 : W := mkw 0x6193c9a6c62c5b15 0x1864f269b18b16c5 0xfbb3f98fee3c7f1f 0xfeecfe63fb8f1fc7

def z721 : W := mkw 0x82ec0b5b4b768b78 0x60bb02d6d2dda2de 0x73fc01ffcfff801c 0x9cff007ff3ffe007

def z722 : W := mkw 0x100562be40e5b96c 0x040158af90396e5b 0xf44fe7fe31fffffe 0xfd13f9ff8c7fffff

def z723 : W := mkw 0x41bfcbed80000001 0x106ff2fb60000000 0x403fe1ffc0000000 0x100ff87ff0000000

def z724 : W := mkw 0x0fd75fec80000000 0x03f5d7fb20000000 0x4fffffffc0000003 0xd3fffffff0000000

def z725 : W := mkw 0x41bfcbad80000001 0x106ff2eb60000000 0x4fffffffc0000003 0xd3fffffff0000000

def z726 : W := mkw 0x73d3e9b48fc9725c 0x9cf4fa6d23f25c97 0x23c3e1f00fc0701c 0x88f0f87c03f01c07

def z727 : W := mkw 0x8004020a70368da0 0x200100829c0da368 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z728 : W := mkw 0x8ee81d513b5206d8 0x63ba07544ed481b6 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z729 : W := mkw 0x000542ac00000000 0x000150ab00000000 0x4c7fffffc0000003 0xd31ffffff0000000

def z730 : W := mkw 0x4ffb9dc480000000 0x13fee77120000000 0x4fffffffc0000003 0xd3fffffff0000000

def z731 : W := mkw 0x413fc2bdbb4006d9 0x504ff0af6ed001b6 0xe03fe00fffc00ffc 0x380ff803fff003ff

def z732 : W := mkw 0x300020127fedfffc 0x4c0008049ffb7fff 0xb00000003ffffffc 0x2c0000000fffffff

def z733 : W := mkw 0x4fffdfed841a4001 0x93fff7fb61069000 0x4fffffffc01c0003 0xd3fffffff0070000

def z734 : W := mkw 0x6fffdfed84085005 0x1bfff7fb61021401 0x4fffffffc0007003 0xd3fffffff0001c00

def z735 : W := mkw 0x43d7cbed80000001 0x10f5f2fb60000000 0x03c3e1ffc0000000 0x80f0f87ff0000000

def z736 : W := mkw 0x4fffdfedb0120001 0x13fff7fb6c048000 0x4fffffffe01c0003 0xd3fffffff8070000

def z737 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0xfff01ff03ffc0fff 0xfffc07fc0fff03ff

def z738 : W := mkw 0x00857fedbd9b6001 0x80215ffb6f66d800 0xb0001ffffffff000 0x6c0007fffffffc00

def z739 : W := mkw 0x6ffa9d40ff1e4790 0xdbfea7503fc791e4 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z740 : W := mkw 0x4f7ab4003d9b6000 0x93dead000f66d800 0xfffffe003ffff003 0xffffff800ffffc00

def z741 : W := mkw 0x002d42ad00000000 0x000b50ab40000000 0x447fe7ffc0000002 0xd11ff9fff0000000

def z742 : W := mkw 0x4fffdfed80008021 0x13fff7fb60002008 0x4fffffffd00380e3 0xd3fffffff400e038

def z743 : W := mkw 0x5ffabd5380e1b86d 0x17feaf54e0386e1b 0xbbb01801d1e3f8fd 0x2eec06007478fe3f

def z744 : W := mkw 0x0e68200039932000 0x039a08000e64c800 0xffffe0003ffff003 0xbffff8000ffffc00

def z745 : W := mkw 0x20800902462c5b14 0x08200240918b16c5 0xfbb0198fee3c7f1f 0xfeec0663fb8f1fc7

def z746 : W := mkw 0xc3d3c9e6f0368da1 0x30f4f279bc0da368 0x93c3e1f0303f8fe0 0xa4f0f87c0c0fe3f8

def z747 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0x7bb3198fee3c771d 0x9eecc663fb8f1dc7

def z748 : W := mkw 0xb000201276fffffc 0x2c0008049dbfffff 0xb00000003ffffffc 0x2c0000000fffffff

def z749 : W := mkw 0x00801d503b4006d8 0x402007540ed001b6 0xab801ff03fc00fff 0xeae007fc0ff003ff

def z750 : W := mkw 0x8c2c160b40368da0 0x230b0582d00da368 0x5c3c1e0fc03f8fe3 0x570f0783f00fe3f8

def z751 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0xffcfe7fe3fe3f8ff 0xfff3f9ff8ff8fe3f

def z752 : W := mkw 0x4fffdfed8d084001 0x93fff7fb63421000 0x4fffffffce000003 0xd3fffffff3800000

def z753 : W := mkw 0x0eed5fed00000000 0x03bb57fb40000000 0x4fffffffc0000003 0xd3fffffff0000000

def z754 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x543c1e0fd03f8fe0 0x550f0783f40fe3f8

def z755 : W := mkw 0x1ec57fee3ba1beb4 0x47b15ffb8ee86fad 0x5b8ff80e2e23f701 0x16e3fe038b88fdc0

def z756 : W := mkw 0x802c020b40368920 0x200b0082d00da248 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z757 : W := mkw 0x4eecdf6900000001 0x13bb37da40000000 0x4ffcffffc0000003 0xd3ff3ffff0000000

def z758 : W := mkw 0x6ee9a986fbb73b14 0x9bba6a61beedcec5 0x044cf98fd1c38f1c 0x41133e63f470e3c7

def z759 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0xfffff80ffffff003 0xfffffe03fffffc00

def z760 : W := mkw 0x6fffdfed86085215 0x1bfff7fb61821485 0xffffffffee3c701f 0xfffffffffb8f1c07

def z761 : W := mkw 0x4fffdfedb9120001 0x13fff7fb6e448000 0xffffffffffff8003 0xffffffffffffe000

def z762 : W := mkw 0xcfffdfedb0120481 0x33fff7fb6c048120 0x4fffffffc0000003 0xd3fffffff0000000

def z763 : W := mkw 0x6e6cd66b462c5b15 0x1b9b359ad18b16c5 0xb44ce6702e3c7f1c 0x2d13399c0b8f1fc7

def z764 : W := mkw 0x0ec01d503b5206d8 0x43b007540ed481b6 0xbfc01ff03fff8fff 0xeff007fc0fffe3ff

def z765 : W := mkw 0x4f7aa001bd9b6001 0x93dea8006f66d800 0xffffe001fffff003 0xbffff8007ffffc00

def z766 : W := mkw 0x43d7cbec80000001 0x10f5f2fb20000000 0x4fffffffc0000003 0xd3fffffff0000000

def z767 : W := mkw 0x100562bc00c1b06c 0x040158af00306c1b 0x644fe7fe11c3f0fe 0xd913f9ff8470fc3f

def z768 : W := mkw 0x4ee89d513b4006d9 0x53ba27544ed001b6 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z769 : W := mkw 0x43d3c9e480000001 0x10f4f27920000000 0x03c3f9ffc0000000 0xc0f0fe7ff0000000

def z770 : W := mkw 0x02c01d500b4006d8 0x40b0075402d001b6 0xabc01ff02fc00fff 0xeaf007fc0bf003ff

def z771 : W := mkw 0x100562bc00c1b06c 0x040158af00306c1b 0xa44fe7f011c3f8fe 0xe913f9fc0470fe3f

def z772 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0x2bb3198fee1c7f1d 0xcaecc663fb871fc7

def z773 : W := mkw 0x4ee89d503b4006d8 0x53ba27540ed001b6 0xafccfff03fc00fff 0xebf33ffc0ff003ff

def z774 : W := mkw 0x9000201240e5bdec 0x2400080490396f7b 0xb000000011e3fffc 0x2c0000000478ffff

def z775 : W := mkw 0x3000201244edf96c 0x0c000804913b7e5b 0xb000000011fff8fc 0x2c000000047ffe3f

def z776 : W := mkw 0x01975fed80000001 0x0065d7fb60000000 0x4fffffffc0000003 0xd3fffffff0000000

def z777 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0xffb31f8ffe3c7fff 0xffecc7e3ff8f1fff

def z778 : W := mkw 0x5f7fc2be3d7ad86c 0x97dff0af8f5eb61b 0x0bb007fe2e1c08fd 0x42ec01ff8b87023f

def z779 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0xffbc1e0ffe3f8fe3 0xffef0783ff8fe3f8

def z780 : W := mkw 0x100562be40e5b96c 0x040158af90396e5b 0xf47fe7ffd1fff8fe 0xfd1ff9fff47ffe3f

def z781 : W := mkw 0xcfffdfedb01284a1 0x33fff7fb6c04a128 0xdffffffff03f80e3 0xf7fffffffc0fe038

def z782 : W := mkw 0x9e6c767939d3a4e8 0x679b1d9e4e74e93a 0x044ce67011c380e0 0x0113399c0470e038

def z783 : W := mkw 0x413aa000049b6000 0x904ea8000126d800 0xffffe0003ffff003 0xbffff8000ffffc00

def z784 : W := mkw 0x4fffdfed8b000211 0x53fff7fb62c00084 0x4fffffffce000003 0xd3fffffff3800000

def z785 : W := mkw 0x4fffdfedbd1a4001 0x93fff7fb6f469000 0xefffffffffdc0003 0xfbfffffffff70000

def z786 : W := mkw 0x802c160b40368da0 0x200b0582d00da368 0xd83c1e0fe03f8fe3 0x760f0783f80fe3f8

def z787 : W := mkw 0x000542ad80000001 0x000150ab60000000 0x444fe7ffc0000002 0xd113f9fff0000000

def z788 : W := mkw 0x31966b38c6cde378 0x0c659ace31b378de 0x0ffcfe71ffdf87e1 0x03ff3f9c7ff7e1f8

def z789 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0xffcc1ff03fe38fff 0xfff307fc0ff8e3ff

def z790 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0x744fe7fe11e3f0fc 0x9d13f9ff8478fc3f

def z791 : W := mkw 0x0c28140270360d80 0x030a05009c0d8360 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z792 : W := mkw 0x4fffdfedbf1a4691 0xd3fff7fb6fc691a4 0x4fffffffee1c0703 0xd3fffffffb8701c0

def z793 : W := mkw 0x0ec01d5002400258 0x03b0075400900096 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z794 : W := mkw 0x4fffdfedbd1a4001 0x93fff7fb6f469000 0xdffffffffe3f8003 0xf7ffffffff8fe000

def z795 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0xeff01fffffc00fff 0xfbfc07fffff003ff

def z796 : W := mkw 0x8e6c160b70368da0 0x239b0582dc0da368 0xdffc1e0ff03f8fe3 0xf7ff0783fc0fe3f8

def z797 : W := mkw 0x0193098486084210 0x0064c26121821084 0xfbb3198fee3c7f1f 0xfeecc663fb8f1fc7

def z798 : W := mkw 0x4f7aa0003d9b6480 0x93dea8000f66d920 0xffffe0003fffffe3 0xbffff8000ffffff8

def z799 : W := mkw 0x0ec01d51bb4006d9 0x43b007546ed001b6 0xafc01ff1ffc00fff 0xebf007fc7ff003ff

def z800 : W := mkw 0x01130086442c5904 0x0044c021910b1641 0xfbb3198fee3c7f1f 0xfeecc663fb8f1fc7

def z801 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x5c3c1e0ff03f87e1 0x170f0783fc0fe1f8

def z802 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0xb44fe7f011e3f8fc 0xad13f9fc0478fe3f

def z803 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0xfc4ffffe31e3ffff 0xff13ffff8c78ffff

def z804 : W := mkw 0x900020127dfffdec 0xa40008049f7fff7b 0xb00000003ffffffc 0x2c0000000fffffff

def z805 : W := mkw 0x4fffdfedb9120001 0x93fff7fb6e448000 0x4fffffffc0000003 0xd3fffffff0000000

def z806 : W := mkw 0x4fffdfedb0000481 0x13fff7fb6c000120 0x4fffffffe0000703 0xd3fffffff80001c0

def z807 : W := mkw 0x43ffcbed80000001 0x10fff2fb60000000 0x47ffe7ffc0000002 0xd1fff9fff0000000

def z808 : W := mkw 0x413fc2ad80000001 0x104ff0ab60000000 0x403fe7ffc0000000 0x500ff9fff0000000

def z809 : W := mkw 0x011220003d9b6000 0x804488000f66d800 0xffffe0003ffff003 0xbffff8000ffffc00

def z810 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x583c1e0fe03f8fe1 0x560f0783f80fe3f8

def z811 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0xefffffffee000003 0xfbfffffffb800000

def z812 : W := mkw 0x413aa0003d9b6000 0x904ea8000f66d800 0xfbbfe0003ffff003 0xbeeff8000ffffc00

def z813 : W := mkw 0x4eeddfed80000001 0x13bb77fb60000000 0x4c7cffffc0000003 0x531f3ffff0000000

def z814 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0xfff3198ffffc7f1f 0xfffcc663ffff1fc7

def z815 : W := mkw 0x0e4020003d9b6000 0x839008000f66d800 0xffcfe0003ffff003 0xbff3f8000ffffc00

def z816 : W := mkw 0x437aa0000d9b6000 0x90dea8000366d800 0xf7ffe0001ffff002 0xbdfff80007fffc00

def z817 : W := mkw 0xb0855fbfc2649ffc 0x2c2157eff09927ff 0x00001fffc0000ffc 0x400007fff00003ff

def z818 : W := mkw 0x02c01d500b4006d8 0x40b0075402d001b6 0xa7c01ff01fc00ffe 0xe9f007fc07f003ff

def z819 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x447fffffc0000000 0x511ffffff0000000

def z820 : W := mkw 0x0ec009103b400258 0x03b002440ed00096 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z821 : W := mkw 0x4fffdfed80000481 0x13fff7fb60000120 0x4fffffffc0000fe3 0xd3fffffff00003f8

def z822 : W := mkw 0x4f7aa0000d9b6000 0x93dea8000366d800 0x7fffe0000ffff003 0x9ffff80003fffc00

def z823 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0xfc7c1e0ff1ff8fe3 0xff1f0783fc7fe3f8

def z824 : W := mkw 0x6fffdfed86084211 0x1bfff7fb61821084 0x4fffffffce000003 0xd3fffffff3800000

def z825 : W := mkw 0xce6c960b70368da0 0x339b2582dc0da368 0xdc7cfe0ff03f8fe3 0x771f3f83fc0fe3f8

def z826 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0xffffe6003ffff8e3 0xfffff9800ffffe38

def z827 : W := mkw 0x43ffdfed80000001 0x10fff7fb60000000 0x43ffffffc0000000 0xd0fffffff0000000

def z828 : W := mkw 0x1000201200e1b86c 0x0400080480386e1b 0xf44fe7f011e3f8fe 0xfd13f9fc0478fe3f

def z829 : W := mkw 0x8c2c566b70368da1 0x230b159adc0da368 0xdc3c1e7ff03f8fe3 0x770f079ffc0fe3f8

def z830 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0xfbb3180fee3c7f1d 0x3eecc603fb8f1fc7

def z831 : W := mkw 0x019349a480000000 0x0064d26920000000 0x4bf3f9ffc0000003 0xd2fcfe7ff0000000

def z832 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0xa7c007f03fc00ffc 0xa9f001fc0ff003ff

def z833 : W := mkw 0xcffa9d417f1e4790 0xf3fea7505fc791e4 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z834 : W := mkw 0x4352a0000d896000 0x90d4a80003625800 0xffffe0003ffff003 0xbffff8000ffffc00

def z835 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0xdfffffffe03c0003 0xf7fffffff80f0000

def z836 : W := mkw 0x1000201240e5b96c 0x0400080490396e5b 0xb000000031fffffc 0x2c0000000c7fffff

def z837 : W := mkw 0x4d3fd6ad80000001 0x134ff5ab60000000 0x4c7fffffc0000003 0xd31ffffff0000000

def z838 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0xcfffffffe0000f03 0xf3fffffff80003c0

def z839 : W := mkw 0x43d3e9f48fc96259 0xd0f4fa7d23f25896 0x23c3e1f00fc0701c 0x88f0f87c03f01c07

def z840 : W := mkw 0x00854bac80000000 0x002152eb20000000 0x444fffffc0000002 0xd113fffff0000000

def z841 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0xefffffffd1c00003 0xfbfffffff4700000

def z842 : W := mkw 0x41babd5006db66d8 0xd06eaf5401b6d9b6 0x503ffff0003ffffc 0x540ffffc000fffff

def z843 : W := mkw 0x4fffdfed82000691 0x53fff7fb608001a4 0x4fffffffc0000703 0xd3fffffff00001c0

def z844 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0xdfffffffd0238003 0xf7fffffff408e000

def z845 : W := mkw 0x0ee81d513b4006d8 0x43ba07544ed001b6 0xaff01ff1ffc00fff 0xebfc07fc7ff003ff

def z846 : W := mkw 0xcfffdfed800084a1 0x33fff7fb60002128 0x4fffffffc00000e3 0xd3fffffff0000038

def z847 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0xefffffffc000081f 0xfbfffffff0000207

def z848 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x4ffffe7fc0000001 0x13ffff9ff0000000

def z849 : W := mkw 0x0081098642241b14 0x00204261908906c5 0xfbb3198fee3c7f1f 0xfeecc663fb8f1fc7

def z850 : W := mkw 0x41bfdfed80000001 0x106ff7fb60000000 0x447fffffc0000002 0xd11ffffff0000000

def z851 : W := mkw 0x0001209600e1384c 0x0000482580384e13 0xf44fe7fe11e3f8fe 0xfd13f9ff8478fe3f

def z852 : W := mkw 0x219349e6c62c5b15 0x0864d279b18b16c5 0xfbb319ffee3c7f1f 0xfeecc67ffb8f1fc7

def z853 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0x5fffe0003ffff001 0x17fff8000ffffc00

def z854 : W := mkw 0x4fffdfedb0000481 0x13fff7fb6c000120 0x4fffffffd00000e3 0xd3fffffff4000038

def z855 : W := mkw 0x0d3a2000349b6000 0x034e88000d26d800 0xffffe0003ffff003 0xbffff8000ffffc00

def z856 : W := mkw 0x0e4000103b4006d8 0x439000040ed001b6 0xafc007f03fc00fff 0xebf001fc0ff003ff

def z857 : W := mkw 0x4ffbc9e480000001 0x13fef27920000000 0x4ffff9ffc0000003 0xd3fffe7ff0000000

def z858 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0xfc7fffffd1e3f8ff 0xff1ffffff478fe3f

def z859 : W := mkw 0x4fffdfedb0120481 0x13fff7fb6c048120 0xdffffffff03f8fe3 0xf7fffffffc0fe3f8

def z860 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0xab801ff03fc00ffd 0x6ae007fc0ff003ff

def z861 : W := mkw 0x0e401410394004c8 0x039005040e500132 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z862 : W := mkw 0x21930984c60c5314 0x0864c261318314c5 0x6bb3198fee1c771f 0xdaecc663fb871dc7

def z863 : W := mkw 0x40addfed80000001 0x102b77fb60000000 0x000cffffc0000000 0x40033ffff0000000

def z864 : W := mkw 0xcfffdfed80128021 0x33fff7fb6004a008 0x4fffffffc0038003 0xd3fffffff000e000

def z865 : W := mkw 0x713fe2aec4bff924 0x9c4ff8abb12ffe49 0x503fe00fc03ff000 0x140ff803f00ffc00

def z866 : W := mkw 0x8004160b70368da0 0x20010582dc0da368 0xd8301e0ff03f8fe3 0x760c0783fc0fe3f8

def z867 : W := mkw 0xc356b60b4dadeda0 0xb0d5ad82d36b7b68 0x23c3fe0fcfc07fe0 0xc8f0ff83f3f01ff8

def z868 : W := mkw 0x30855ffec2649ffc 0x4c2157ffb09927ff 0x00001fffc0000ffc 0x400007fff00003ff

def z869 : W := mkw 0x200020127fff7fdc 0xc80008049fffdff7 0xb00000003ffffffc 0x2c0000000fffffff

def z870 : W := mkw 0x4fffdfedb0000001 0x13fff7fb6c000000 0xcffffffff0000003 0xf3fffffffc000000

def z871 : W := mkw 0x900562bf40e5b96c 0x240158afd0396e5b 0xf44fe7ffd1e3f8fe 0xfd13f9fff478fe3f

def z872 : W := mkw 0x4fd7dfed80000001 0x13f5f7fb60000000 0x0fc3ffffc0000003 0xc3f0fffff0000000

def z873 : W := mkw 0x43d7dfed80000001 0x10f5f7fb60000000 0x47cfffffc0000002 0xd1f3fffff0000000

def z874 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0xfc7fe7fe31fff8ff 0xff1ff9ff8c7ffe3f

def z875 : W := mkw 0xadbf1f8db61ad6b4 0x2b6fc7e36d86b5ad 0x278f07801e03f0fc 0x89e3c1e00780fc3f

def z876 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0x0fc01ff03fc00ffd 0x43f007fc0ff003ff

def z877 : W := mkw 0x4fffdfedb9000481 0x13fff7fb6e400120 0xefffffffffc00fe3 0xfbfffffffff003f8

def z878 : W := mkw 0xce6cb65939d3a4e8 0xf39b2d964e74e93a 0x044ce67011c380e0 0x0113399c0470e038

def z879 : W := mkw 0x02c01d503b4006d8 0x40b007540ed001b6 0xa3c01ff03fc00ffc 0xe8f007fc0ff003ff

def z880 : W := mkw 0x4f7fd6ed80000001 0x13dff5bb60000000 0x4fffe67fc0000003 0x93fff99ff0000000

def z881 : W := mkw 0xde6cf63939d3a4e8 0xb79b3d8e4e74e93a 0x044ce67011c380e0 0x0113399c0470e038

def z882 : W := mkw 0x219349a6c62c5b14 0x0864d269b18b16c5 0xfbf3f9ffee3c7f1f 0xfefcfe7ffb8f1fc7

def z883 : W := mkw 0x4f7ab4013d9b6000 0x93dead004f66d800 0xfffff801fffff003 0xbffffe007ffffc00

def z884 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0xcfffffffd00008e3 0xf3fffffff4000238

def z885 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0xfc3f1e0ff03fffe3 0xff0fc783fc0ffff8

def z886 : W := mkw 0x713fe2afc4adf925 0x1c4ff8abf12b7e49 0x503fe00fc03ff000 0x140ff803f00ffc00

def z887 : W := mkw 0x4f7ab4003d9b6480 0x93dead000f66d920 0xffffe6003ffff0e3 0xbffff9800ffffc38

def z888 : W := mkw 0x100562be40e5b96c 0x040158af90396e5b 0xf44fffffd1e3fffe 0xfd13fffff478ffff

def z889 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0xdc7c1ffff03f8fe3 0xf71f07fffc0fe3f8

def z890 : W := mkw 0x4fffdfed82000211 0x13fff7fb60800084 0x4fffffffee000703 0xd3fffffffb8001c0

def z891 : W := mkw 0x802c020b70368da0 0x200b0082dc0da368 0xd83c180ff03f8fe3 0x760f0603fc0fe3f8

def z892 : W := mkw 0xcfffdfedb01284a1 0x33fff7fb6c04a128 0xcffffffff0038fe3 0xf3fffffffc00e3f8

def z893 : W := mkw 0x000562bc00c12048 0x000158af00304812 0xf44fe7fe11e3f8fe 0xfd13f9ff8478fe3f

def z894 : W := mkw 0x8c2c160b70369da4 0x230b0582dc0da769 0xfc3c1e0ff03fffff 0x7f0f0783fc0fffff

def z895 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0xffbf198ffe3fff1f 0xffefc663ff8fffc7

def z896 : W := mkw 0x4fffdfedbb000691 0x53fff7fb6ec001a4 0xefffffffffc00703 0xfbfffffffff001c0

def z897 : W := mkw 0x437aa0000d9b6000 0x90dea8000366d800 0xfbffe0002ffff003 0xbefff8000bfffc00

def z898 : W := mkw 0x0c2c160b40248920 0x030b0582d0092248 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z899 : W := mkw 0x0ee81d503b5206d8 0x43ba07540ed481b6 0xaff01ff03fdc0fff 0xebfc07fc0ff703ff

def z900 : W := mkw 0x100562bc00c1b06c 0x040158af00306c1b 0xf44fe7f011e3f0fe 0xbd13f9fc0478fc3f

def z901 : W := mkw 0x4e6dd6ed80000001 0x139b75bb60000000 0x044ce67fc0000000 0x0113399ff0000000

def z902 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x4bfff9ffc0000001 0x92fffe7ff0000000

def z903 : W := mkw 0x4fffdfedbb000691 0x53fff7fb6ec001a4 0xefffffffee000f1f 0xfbfffffffb8003c7

def z904 : W := mkw 0x802c160b40368da0 0x200b0582d00da368 0xd43c1e0fd03f8fe2 0x750f0783f40fe3f8

def z905 : W := mkw 0x4fffdfed82000211 0x13fff7fb60800084 0x6fffffffce00001f 0xdbfffffff3800007

def z906 : W := mkw 0x73d3e9f486c9725d 0x1cf4fa7d21b25c97 0x23c3e1f00fc0701c 0x88f0f87c03f01c07

def z907 : W := mkw 0x21920902c62c5b14 0x08648240b18b16c5 0xfbb0180fee3c7f1f 0x7eec0603fb8f1fc7

def z908 : W := mkw 0x8c00140270368da0 0x230005009c0da368 0xdc301e0ff03f8fe3 0x770c0783fc0fe3f8

def z909 : W := mkw 0x4fffdfedbd1a4001 0x93fff7fb6f469000 0xffffffffee3c7003 0xfffffffffb8f1c00

def z910 : W := mkw 0x4f7fd6ad00000000 0x13dff5ab40000000 0x4fffffffc0000003 0xd3fffffff0000000

def z911 : W := mkw 0x4dbfdfed80000001 0x136ff7fb60000000 0x4c3fffffc0000003 0x530ffffff0000000

def z912 : W := mkw 0x4eeddfed80000001 0x13bb77fb60000000 0x444fffffc0000002 0xd113fffff0000000

def z913 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x47ffe7ffc0000000 0x91fff9fff0000000

def z914 : W := mkw 0x011742ac80000000 0x0045d0ab20000000 0x447fe7ffc0000002 0xd11ff9fff0000000

def z915 : W := mkw 0x4ffa9d41bf1a4691 0xd3fea7506fc691a4 0x0bb01801ee1c0701 0x02ec06007b8701c0

def z916 : W := mkw 0x00801d50024006d8 0x40200754009001b6 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z917 : W := mkw 0x437aa0003d9b6000 0x90dea8000f66d800 0xf3ffe0003ffff000 0xbcfff8000ffffc00

def z918 : W := mkw 0x4ee89d503b5206d8 0xd3ba27540ed481b6 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z919 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0xefcffff03fc00fff 0xfbf3fffc0ff003ff

def z920 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0xd83c180ff03f8fe1 0x360f0603fc0fe3f8

def z921 : W := mkw 0x4fffdfedb0120001 0x13fff7fb6c048000 0x4fffffffd0038003 0xd3fffffff400e000

def z922 : W := mkw 0x0ee81d503b4006d8 0x43ba07540ed001b6 0xeffc1ff03fc00fff 0xfbff07fc0ff003ff

def z923 : W := mkw 0x0ec01d500b4006d8 0x43b0075402d001b6 0x2fc01ff00fc00fff 0xcbf007fc03f003ff

def z924 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0x7bffe0002ffff001 0x9efff8000bfffc00

def z925 : W := mkw 0x02c009503b4006d8 0x40b002540ed001b6 0xa7c007f03fc00ffe 0xe9f001fc0ff003ff

def z926 : W := mkw 0x0f5220003d896000 0x03d488000f625800 0xffffe0003ffff003 0xbffff8000ffffc00

def z927 : W := mkw 0x4fffdfedb9000001 0x13fff7fb6e400000 0x4fffffffee000003 0xd3fffffffb800000

def z928 : W := mkw 0x4fffdfed82000211 0x13fff7fb60800084 0x4fffffffc0000f1f 0xd3fffffff00003c7

def z929 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0xfff31fffee3c7f1f 0xfffcc7fffb8f1fc7

def z930 : W := mkw 0x01920902462c4b10 0x00648240918b12c4 0xfbb3198fee3c7f1f 0xfeecc663fb8f1fc7

def z931 : W := mkw 0xd13fe2af44bff924 0xb44ff8abd12ffe49 0x503fe00fc03ff000 0x140ff803f00ffc00

def z932 : W := mkw 0x0000000240248920 0x0000000090092248 0xd830180ff03f8fe3 0x760c0603fc0fe3f8

def z933 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x0ffcffffc0000001 0x43ff3ffff0000000

def z934 : W := mkw 0x8c28000270368da0 0x230a00009c0da368 0xdc3c180ff03f8fe3 0x770f0603fc0fe3f8

def z935 : W := mkw 0x6fffdfed86085215 0x1bfff7fb61821485 0xefffffffee007f1f 0xfbfffffffb801fc7

def z936 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0xbbb0198fee3c7f1d 0x6eec0663fb8f1fc7

def z937 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x4bbfffffc0000001 0x52effffff0000000

def z938 : W := mkw 0x4197dfed80000001 0x1065f7fb60000000 0x0003ffffc0000000 0x4000fffff0000000

def z939 : W := mkw 0x3193299486c9725c 0x0c64ca6521b25c97 0x238301800fc0701c 0x88e0c06003f01c07

def z940 : W := mkw 0x4fffdfedbb000691 0x53fff7fb6ec001a4 0xcffffffffe000fe3 0xf3ffffffff8003f8

def z941 : W := mkw 0x21120002462c5b14 0x08448000918b16c5 0xfbb3180fee3c7f1f 0xfeecc603fb8f1fc7

def z942 : W := mkw 0x4f7ab4403d9b6480 0xd3dead100f66d920 0xffffe0003ffff003 0xbffff8000ffffc00

def z943 : W := mkw 0x4ffe9f4900000000 0x13ffa7d240000000 0x4fffffffc0000003 0xd3fffffff0000000

def z944 : W := mkw 0x008009103b4006d8 0x402002440ed001b6 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z945 : W := mkw 0x0cad5fed80000001 0x032b57fb60000000 0x4c7fffffc0000003 0xd31ffffff0000000

def z946 : W := mkw 0x4f7ed66900000001 0x13dfb59a40000000 0x4ffffe7fc0000003 0xd3ffff9ff0000000

def z947 : W := mkw 0x0ee81d503b5206d8 0x43ba07540ed481b6 0xafcc1ff03fc38fff 0xebf307fc0ff0e3ff

def z948 : W := mkw 0x4f7fc2ad80000001 0x13dff0ab60000000 0x4fffe7ffc0000003 0xd3fff9fff0000000

def z949 : W := mkw 0x4fffcbac80000000 0x13fff2eb20000000 0x4fffffffc0000003 0xd3fffffff0000000

def z950 : W := mkw 0x4fffdfedb9000001 0x13fff7fb6e400000 0x4fffffffd1c00003 0xd3fffffff4700000

def z951 : W := mkw 0x43d3c9e480000001 0x10f4f27920000000 0x43f3e1ffc0000000 0x90fcf87ff0000000

def z952 : W := mkw 0x4f7fd6ed80000001 0x13dff5bb60000000 0x4c7ffe7fc0000003 0x531fff9ff0000000

def z953 : W := mkw 0x300562bec0e5b96c 0x0c0158afb0396e5b 0xf44fe7ffd1e3f8fe 0xfd13f9fff478fe3f

def z954 : W := mkw 0x4f7ab4413d9b6001 0x93dead104f66d800 0xffffe0003ffff003 0xbffff8000ffffc00

def z955 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0xb7cfe0003ffff000 0xadf3f8000ffffc00

def z956 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0x07cfffffc0000000 0xc1f3fffff0000000

def z957 : W := mkw 0x000556ad00000000 0x000155ab40000000 0x444fffffc0000002 0xd113fffff0000000

def z958 : W := mkw 0x100160b400c1304c 0x0400582d00304c13 0xf44fe7f011e3f8fe 0xfd13f9fc0478fe3f

def z959 : W := mkw 0x4fffdfed80000001 0x13fff7fb60000000 0xffffffffc0207003 0xfffffffff0081c00

def z960 : W := mkw 0x4f7aa00004896000 0x13dea80001225800 0xffffe0003ffff003 0xbffff8000ffffc00

def z961 : W := mkw 0x4352a0003d9b6000 0x90d4a8000f66d800 0xf7cfe0003ffff002 0xbdf3f8000ffffc00

def z962 : W := mkw 0x413fd6ed80000001 0x104ff5bb60000000 0x403fe67fc0000000 0x100ff99ff0000000

def z963 : W := mkw 0x3000201246ed7b5c 0x0c00080491bb5ed7 0xb00000002ffc7f1c 0x2c0000000bff1fc7

def z964 : W := mkw 0x8c2c562b70368da0 0x230b158adc0da368 0xdc7cfe7ff03f8fe3 0x771f3f9ffc0fe3f8

def z965 : W := mkw 0x802c160b70368da0 0x200b0582dc0da368 0xd03c1e0ff03f8fe0 0x740f0783fc0fe3f8

def z966 : W := mkw 0x413fc2ad80000001 0x104ff0ab60000000 0x447fe67fc0000000 0x111ff99ff0000000

def z967 : W := mkw 0x33d369f48fc9725c 0x4cf4da7d23f25c97 0x23c3e1f00fc0701c 0x88f0f87c03f01c07

def z968 : W := mkw 0x8e6c164b79368da0 0x639b0592de4da368 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z969 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0xfbbfe0003ffff001 0x3eeff8000ffffc00

def z970 : W := mkw 0x4fffdfedbb000211 0x13fff7fb6ec00084 0xefffffffffc00f1f 0xfbfffffffff003c7

def z971 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0x2bc01ff02fc00ffd 0xcaf007fc0bf003ff

def z972 : W := mkw 0x0c04160a70248da0 0x030105829c092368 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z973 : W := mkw 0xb13f62afc4bff924 0x2c4fd8abf12ffe49 0x503fe00fc03ff000 0x140ff803f00ffc00

def z974 : W := mkw 0x21930986c62c5b14 0x0864c261b18b16c5 0x5bb3198fee3c7f1d 0x56ecc663fb8f1fc7

def z975 : W := mkw 0x0dbf5fad80000000 0x036fd7eb60000000 0x4fffffffc0000003 0xd3fffffff0000000

def z976 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0xdc7ffe0ff03f8fe3 0xf71fff83fc0fe3f8

def z977 : W := mkw 0x4fffdfed84084001 0x13fff7fb61021000 0x6fffffffce007003 0xdbfffffff3801c00

def z978 : W := mkw 0x4e6cd66900000001 0x139b359a40000000 0x044cfe7fc0000000 0x41133f9ff0000000

def z979 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0xffffe1803ffff81f 0xfffff8600ffffe07

def z980 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0xfc3c1f8ff03f8fff 0xff0f07e3fc0fe3ff

def z981 : W := mkw 0x8e6c164b70368da0 0x239b0592dc0da368 0xdc7c1e7ff03f8fe3 0x771f079ffc0fe3f8

def z982 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x0c3c1e0ff01f8fe1 0x430f0783fc07e3f8

def z983 : W := mkw 0x4fffcbed80000001 0x13fff2fb60000000 0x4fffe1ffc0000003 0x93fff87ff0000000

def z984 : W := mkw 0x9000201240f7b96c 0x24000804903dee5b 0xb000000011fff8fc 0x2c000000047ffe3f

def z985 : W := mkw 0x4e6cd66900000001 0x139b359a40000000 0x447ce67fc0000000 0x111f399ff0000000

def z986 : W := mkw 0x8004160b40248da0 0x20010582d0092368 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z987 : W := mkw 0x4fffdfed84084001 0x13fff7fb61021000 0x5fffffffc03c7003 0xd7fffffff00f1c00

def z988 : W := mkw 0x4fffdfed80001005 0x13fff7fb60000401 0x6fffffffc000701f 0xdbfffffff0001c07

def z989 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0xfffff8003fffff03 0xfffffe000fffffc0

def z990 : W := mkw 0x9000201270f7ade8 0x240008049c3deb7a 0x9000000031ff8fe0 0x240000000c7fe3f8

def z991 : W := mkw 0x42c5dfed80000001 0x10b177fb60000000 0x0040ffffc0000000 0x40103ffff0000000

def z992 : W := mkw 0x413fc2ad80000001 0x104ff0ab60000000 0x407fe1ffc0000000 0x901ff87ff0000000

def z993 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0x77ffe0001ffff000 0x9dfff80007fffc00

def z994 : W := mkw 0x6fffdfed82001215 0x1bfff7fb60800485 0x4fffffffc000001f 0xd3fffffff0000007

def z995 : W := mkw 0x4f7fd6ed80000001 0x13dff5bb60000000 0x447fe7ffc0000002 0xd11ff9fff0000000

def z996 : W := mkw 0xcc2cd62b70368da1 0x330b358adc0da368 0xdc3cfe0ff03f8fe3 0x770f3f83fc0fe3f8

def z997 : W := mkw 0x0c2c562900000000 0x030b158a40000000 0x4c7cfe7fc0000003 0x531f3f9ff0000000

def z998 : W := mkw 0xce6cd66b70368da1 0x339b359adc0da368 0x944ce670303f8fe0 0x2513399c0c0fe3f8

def z999 : W := mkw 0x4eeddfed80000001 0x13bb77fb60000000 0x0fccffffc0000003 0xc3f33ffff0000000

def z1000 : W := mkw 0x43ffcbed80000001 0x10fff2fb60000000 0x4bfff9ffc0000003 0xd2fffe7ff0000000

def z1001 : W := mkw 0x4fffdfedb41a4001 0x13fff7fb6d069000 0xfffffffffe3ff003 0xffffffffff8ffc00

def z1002 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0x27c01ff01fc00ffc 0xc9f007fc07f003ff

def z1003 : W := mkw 0x90855fff42649ffc 0x642157ffd09927ff 0x00001fffc0000ffc 0x400007fff00003ff

def z1004 : W := mkw 0x4f7ab4403d9b6000 0x93dead100f66d800 0xffffe6703ffff003 0xbffff99c0ffffc00

def z1005 : W := mkw 0x4fffdfed86084211 0x13fff7fb61821084 0xffffffffee3c7f1f 0xfffffffffb8f1fc7

def z1006 : W := mkw 0x0c2c020a70368920 0x030b00829c0da248 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z1007 : W := mkw 0x0c801d10324006d8 0x032007440c9001b6 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z1008 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0x244fe7fe11c3f8fc 0xc913f9ff8470fe3f

def z1009 : W := mkw 0x900020127bf7bffc 0x640008049efdefff 0xb00000003ffffffc 0x2c0000000fffffff

def z1010 : W := mkw 0x1004623800c1a068 0x0401188e0030681a 0xf44fe7f011e3f8fe 0xfd13f9fc0478fe3f

def z1011 : W := mkw 0x100562be00e1b86c 0x040158af80386e1b 0x544fe7fe11e3f8fc 0x5513f9ff8478fe3f

def z1012 : W := mkw 0x3000201242e5bb7c 0x0c00080490b96edf 0xb000000011e3fffc 0x2c0000000478ffff

def z1013 : W := mkw 0x8e6c160b79368da0 0x239b0582de4da368 0xdfbc1e0ffe3f8fe3 0x77ef0783ff8fe3f8

def z1014 : W := mkw 0x4e6dd6ed00000001 0x139b75bb40000000 0x4c7fffffc0000003 0xd31ffffff0000000

def z1015 : W := mkw 0x4fd3dde480000001 0x13f4f77920000000 0x4ff3ffffc0000003 0xd3fcfffff0000000

def z1016 : W := mkw 0xce6c964b70368da1 0x339b2592dc0da368 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z1017 : W := mkw 0x4fffdfed84084001 0x13fff7fb61021000 0x4fffffffee1c0003 0xd3fffffffb870000

def z1018 : W := mkw 0x63d3c9e6c62c5b15 0x18f4f279b18b16c5 0xb3c3e1f02e3c7f1c 0xacf0f87c0b8f1fc7

def z1019 : W := mkw 0x00855fed80000001 0x002157fb60000000 0x044cffffc0000000 0x41133ffff0000000

def z1020 : W := mkw 0x4fffdfedb2000691 0x13fff7fb6c8001a4 0xeffffffffe000fff 0xfbffffffff8003ff

def z1021 : W := mkw 0x4fffdfedbd084001 0x13fff7fb6f421000 0xfffffffffffc7003 0xffffffffffff1c00

def z1022 : W := mkw 0x800020127fffeff8 0xe00008049ffffbfe 0xb00000003ffffffc 0x2c0000000fffffff

def z1023 : W := mkw 0x43d7dfed80000001 0x10f5f7fb60000000 0x4bf3ffffc0000003 0xd2fcfffff0000000

def z1024 : W := mkw 0x00855fed80000001 0x002157fb60000000 0x400fffffc0000000 0x5003fffff0000000

def z1025 : W := mkw 0x0c2c160930120480 0x030b05824c048120 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z1026 : W := mkw 0x4ffedf6980000001 0x13ffb7da60000000 0x4ffcfe7fc0000003 0x53ff3f9ff0000000

def z1027 : W := mkw 0x4fffdfedb9000481 0x53fff7fb6e400120 0x4fffffffc0000003 0xd3fffffff0000000

def z1028 : W := mkw 0x300020127ffffb7c 0x8c0008049ffffedf 0xb00000003ffffffc 0x2c0000000fffffff

def z1029 : W := mkw 0xce6c960b79368da0 0xb39b2582de4da368 0xdc3c1e0ff03f8fe3 0x770f0783fc0fe3f8

def z1030 : W := mkw 0x02c009500b400258 0x40b0025402d00096 0xafc01ff03fc00fff 0xebf007fc0ff003ff

def z1031 : W := mkw 0xcf7ab4013d9b6480 0xb3dead004f66d920 0xffffe0003ffff003 0xbffff8000ffffc00

def z1032 : W := mkw 0x4f7aa0003d9b6000 0x93dea8000f66d800 0xffffe7f03ffff003 0xfffff9fc0ffffc00

def z1033 : W := mkw 0x4e6cf67939d324c9 0xd39b3d9e4e74c932 0x044ce67011c380e0 0x0113399c0470e038

def z1034 : W := mkw 0x0ec01d503b4006d8 0x43b007540ed001b6 0xffc31ff03fe07fff 0xfff0c7fc0ff81fff

def z1035 : W := mkw 0x8c28140370368da0 0x230a0500dc0da368 0xd830180ff03f8fe3 0x760c0603fc0fe3f8

def z1036 : W := mkw 0x4f7ab4003d9b6480 0x93dead000f66d920 0xfffff8003ffff703 0xbffffe000ffffdc0

def z1037 : W := mkw 0x30855fffc2649b7d 0x0c2157fff09926df 0x00001fffc0000ffc 0x400007fff00003ff

def z1038 : W := mkw 0x8c2c160b70368da0 0x230b0582dc0da368 0x98301e0ff03f8fe1 0x660c0783fc0fe3f8

def z1039 : W := mkw 0x00855fed80000001 0x002157fb60000000 0x0043ffffc0000000 0xc010fffff0000000

def z1040 : W := mkw 0x8c2c160b79368da0 0x230b0582de4da368 0xfc3c1e0fffff8fe3 0x7f0f0783ffffe3f8

def z1041 : W := mkw 0x4fffdfed80120001 0x13fff7fb60048000 0x5fffffffc03f8003 0xd7fffffff00fe000

def z1042 : W := mkw 0x437fc2ed80000001 0x10dff0bb60000000 0x407fe07fc0000000 0x101ff81ff0000000

def z1043 : W := mkw 0x21930986c62cdb34 0x0864c261b18b36cd 0xfbb3198ffe3fffff 0xfeecc663ff8fffff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z2,z9,z4,z5,z6]),(0,[z8,z2,z3,z10,z4,z5,z6])],[(0,[z8,z2,z3,z4,z11,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z12])],[(0,[z8,z2,z13,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z14]),(0,[z8,z2,z3,z15,z4,z5,z6]),(0,[z8,z16,z2,z3,z4,z5,z6]),(1,[z17,z8,z2,z3,z5,z18])],[(0,[z19,z8,z2,z3,z4,z5,z6]),(0,[z20,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z21,z5,z6,z18]),(0,[z22,z8,z2,z3,z4,z5,z6]),(0,[z23,z8,z24,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z25,z6])],[(0,[z8,z26,z2,z3,z4,z5,z6]),(0,[z8,z26,z2,z3,z5,z27,z6]),(0,[z8,z28,z2,z3,z4,z5,z6])],[(0,[z8,z26,z2,z3,z29,z5,z6]),(0,[z8,z2,z3,z30,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z31])],[(0,[z8,z32,z2,z3,z4,z5,z6]),(0,[z8,z33,z2,z3,z4,z5,z6]),(0,[z8,z2,z34,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z36,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z37]),(0,[z8,z2,z3,z4,z5,z38,z6])],[(0,[z39,z8,z3,z29,z4,z5,z6]),(0,[z8,z2,z3,z4,z40,z41,z6]),(0,[z8,z42,z2,z3,z4,z5,z6])]],
   [[(0,[z43,z2,z44,z3,z4,z5,z6]),(0,[z45,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z46,z5,z6]),(0,[z8,z2,z3,z4,z47,z5,z6]),(0,[z8,z2,z3,z4,z5,z48,z6])],[(0,[z8,z2,z3,z49,z4,z5,z6])],[(0,[z50,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z51,z21,z5,z6]),(1,[z8,z2,z3,z52,z4,z6]),(0,[z8,z2,z3,z4,z6,z53,z54]),(0,[z55,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z56,z4,z5,z6]),(0,[z8,z57,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z58])],[(0,[z59,z8,z2,z3,z4,z5,z6])],[],[(0,[z60,z8,z2,z3,z4,z5,z6]),(0,[z61,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z9,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z62,z5,z6]),(0,[z8,z2,z63,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z41,z64,z6])],[(0,[z8,z24,z2,z3,z4,z40,z6]),(0,[z8,z65,z2,z3,z4,z5,z6]),(0,[z8,z2,z66,z3,z4,z5,z6]),(0,[z8,z2,z3,z67,z4,z5,z6]),(0,[z17,z8,z2,z3,z4,z5,z68])]],
   [[(0,[z1,z2,z3,z4,z21,z5,z6]),(0,[z69,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z70,z6]),(0,[z8,z2,z3,z4,z5,z41,z6])],[(0,[z8,z2,z3,z71,z4,z5,z6]),(0,[z8,z2,z3,z72,z4,z40,z6]),(0,[z8,z2,z73,z3,z4,z5,z6])],[(0,[z74,z8,z2,z3,z4,z5,z6]),(0,[z75,z8,z2,z3,z4,z5,z6])],[(1,[z76,z2,z77,z4,z5,z6]),(0,[z8,z2,z3,z78,z4,z5,z6]),(0,[z8,z24,z2,z3,z4,z5,z6]),(0,[z79,z8,z2,z3,z4,z5,z6])],[(0,[z80,z8,z2,z3,z4,z40,z6]),(1,[z8,z2,z3,z81,z5,z6]),(0,[z8,z2,z3,z81,z82,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z83]),(0,[z84,z8,z2,z3,z4,z5,z6]),(0,[z85,z2,z86,z3,z4,z5,z6]),(0,[z8,z3,z4,z87,z21,z5,z6]),(0,[z8,z2,z3,z4,z88,z5,z6]),(0,[z8,z2,z89,z3,z5,z90,z6]),(0,[z8,z2,z3,z4,z5,z91,z6]),(0,[z8,z2,z3,z4,z5,z6,z92]),(0,[z8,z2,z3,z93,z4,z94,z6])],[(0,[z2,z3,z4,z5,z95,z6,z96]),(0,[z97,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z41,z6,z98])],[(0,[z8,z2,z3,z99,z4,z6,z98]),(0,[z8,z100,z2,z3,z4,z5,z6]),(0,[z8,z101,z2,z3,z4,z5,z6]),(0,[z102,z8,z2,z3,z4,z5,z6]),(0,[z8,z103,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z104,z2,z3,z4,z5,z6]),(0,[z8,z24,z3,z4,z105,z5,z6]),(0,[z8,z2,z3,z4,z5,z94,z6]),(0,[z80,z8,z2,z3,z4,z5,z6]),(0,[z106,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z107,z4,z5,z6])],[(0,[z39,z2,z44,z3,z4,z5,z6]),(0,[z85,z8,z2,z77,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z108,z6]),(0,[z109,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z110,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z96]),(0,[z111,z8,z2,z3,z82,z4,z5]),(0,[z112,z8,z2,z3,z4,z5,z6])],[(0,[z113,z8,z2,z3,z4,z5,z6]),(0,[z8,z100,z3,z4,z5,z6,z54])],[(0,[z8,z2,z3,z4,z5,z114,z6]),(0,[z115,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z68,z96]),(0,[z8,z2,z3,z4,z5,z116,z6])],[(0,[z8,z2,z117,z3,z4,z5,z6]),(0,[z118,z8,z2,z3,z99,z4,z6]),(0,[z8,z2,z3,z4,z5,z119,z6]),(0,[z8,z2,z3,z4,z5,z120,z6]),(0,[z8,z2,z3,z121,z4,z5,z6]),(0,[z8,z2,z3,z10,z5,z41,z6])],[],[(0,[z8,z2,z3,z4,z5,z6,z122]),(0,[z8,z2,z3,z4,z5,z6,z123]),(0,[z124,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z125,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z126])],[(0,[z8,z2,z3,z127,z4,z5,z6]),(0,[z128,z8,z2,z3,z4,z5,z6]),(0,[z129,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z130,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z131,z4,z5,z6]),(1,[z132,z8,z3,z4,z5,z6]),(1,[z8,z3,z4,z87,z5,z6]),(1,[z8,z2,z3,z4,z133,z6]),(0,[z8,z2,z3,z134,z4,z5,z6]),(0,[z135,z8,z2,z4,z5,z6,z136])],[(0,[z137,z8,z2,z3,z4,z5,z6]),(0,[z1,z8,z2,z3,z138,z5,z6]),(0,[z118,z2,z3,z4,z5,z40,z6]),(0,[z23,z8,z2,z130,z3,z4,z6]),(0,[z139,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z140,z3,z4,z5,z6])],[(1,[z8,z2,z3,z4,z141,z6]),(1,[z8,z2,z3,z4,z5,z142]),(1,[z143,z2,z3,z4,z5,z96]),(0,[z8,z3,z82,z4,z5,z6,z54]),(0,[z8,z2,z3,z4,z5,z144,z6]),(0,[z23,z8,z2,z3,z4,z41,z6]),(0,[z8,z24,z2,z3,z4,z145,z6]),(0,[z8,z2,z130,z3,z107,z4,z6]),(0,[z8,z2,z146,z3,z4,z5,z147]),(0,[z17,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z148,z6])],[(0,[z8,z2,z3,z149,z4,z5,z6]),(1,[z75,z8,z2,z3,z5,z6]),(0,[z8,z2,z150,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z68,z95]),(0,[z8,z2,z3,z4,z5,z151,z6])],[(0,[z8,z2,z44,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z96,z18]),(0,[z8,z2,z3,z152,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z153]),(0,[z8,z154,z2,z3,z4,z5,z6]),(0,[z155,z8,z2,z3,z4,z5,z6]),(0,[z135,z8,z2,z3,z4,z5,z147])],[(0,[z156,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z157,z4,z5,z6]),(0,[z158,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z159,z3,z4,z5,z6])],[(0,[z8,z2,z3,z160,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z161,z6]),(0,[z8,z2,z3,z4,z162,z5,z6]),(0,[z8,z2,z3,z4,z64,z147,z6]),(0,[z163,z8,z2,z3,z72,z4,z6])],[(0,[z164,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z165,z4,z5,z6]),(0,[z35,z8,z26,z2,z3,z5,z6]),(1,[z166,z8,z2,z3,z4,z6])],[(0,[z76,z8,z2,z3,z4,z141,z6]),(0,[z8,z2,z3,z4,z5,z167,z6]),(1,[z23,z8,z3,z4,z145,z6]),(0,[z8,z168,z2,z3,z4,z5,z6])],[(0,[z8,z2,z169,z3,z4,z5,z6]),(0,[z8,z2,z3,z170,z4,z5,z6])],[(0,[z8,z2,z171,z3,z4,z5,z6]),(0,[z172,z8,z26,z3,z4,z5,z6]),(0,[z8,z173,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z174,z4,z5,z6]),(0,[z8,z175,z2,z3,z4,z5,z6])],[(0,[z2,z86,z3,z77,z4,z5,z6]),(0,[z176,z8,z2,z3,z4,z5,z54]),(0,[z177,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z178,z5,z6])],[(0,[z8,z2,z3,z4,z5,z179,z6]),(0,[z180,z2,z3,z99,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z181,z4,z5,z6]),(0,[z8,z2,z182,z3,z4,z5,z6]),(0,[z183,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z184]),(0,[z8,z2,z3,z4,z5,z185,z6]),(0,[z8,z2,z3,z4,z5,z6,z186])],[(0,[z8,z2,z3,z187,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z95,z6]),(1,[z188,z8,z2,z3,z4,z6]),(0,[z189,z8,z2,z3,z4,z5,z6]),(0,[z190,z8,z2,z3,z4,z6,z98])],[(0,[z8,z191,z2,z3,z4,z5,z6]),(0,[z192,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z193]),(0,[z194,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z195,z82,z4,z5])],[(0,[z196,z8,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z138,z5,z6]),(0,[z75,z8,z2,z3,z82,z5,z6]),(0,[z197,z17,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z198,z6]),(0,[z8,z2,z199,z3,z4,z5,z6])],[(0,[z118,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z200,z5,z6]),(0,[z8,z2,z3,z81,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z201,z6])],[(0,[z202,z8,z3,z29,z4,z5,z6]),(1,[z8,z2,z3,z195,z4,z5]),(1,[z8,z28,z3,z4,z5,z6]),(0,[z8,z203,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z204,z4,z5,z6]),(0,[z8,z2,z3,z51,z5,z68,z6])],[(0,[z8,z2,z3,z4,z5,z6,z205]),(0,[z8,z2,z3,z4,z5,z6,z206]),(0,[z8,z2,z3,z4,z207,z5,z6])]],
   [[(0,[z8,z2,z208,z3,z4,z5,z6]),(0,[z8,z26,z2,z89,z3,z5,z6]),(0,[z8,z209,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z141,z5,z6]),(0,[z210,z8,z2,z3,z4,z5,z6]),(0,[z211,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z212,z6])],[(0,[z8,z2,z3,z4,z5,z6,z213]),(0,[z76,z8,z2,z3,z4,z214,z6]),(1,[z8,z100,z9,z4,z5,z6]),(0,[z8,z215,z2,z3,z4,z5,z6]),(0,[z216,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z217,z4,z5,z6])],[(0,[z218,z8,z2,z3,z4,z5,z6]),(0,[z219,z8,z2,z3,z4,z5,z6]),(1,[z118,z2,z3,z4,z40,z6]),(0,[z220,z8,z2,z3,z4,z5,z6]),(0,[z221,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z222,z4,z5,z6]),(0,[z172,z8,z3,z4,z5,z27,z6])],[(0,[z8,z2,z3,z4,z5,z223,z6]),(0,[z8,z224,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z82,z4,z5,z6]),(0,[z8,z2,z3,z4,z225,z5,z6]),(0,[z8,z2,z3,z226,z4,z5,z6])],[(0,[z8,z2,z2,z3,z4,z5,z6]),(0,[z227,z8,z2,z3,z4,z5,z6]),(0,[z143,z8,z2,z3,z4,z5,z95]),(1,[z8,z228,z3,z4,z5,z6])],[(0,[z229,z8,z2,z3,z4,z5,z6]),(0,[z230,z8,z2,z3,z4,z5,z6]),(0,[z8,z231,z2,z3,z4,z5,z6])]],
   [[(0,[z232,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z233]),(0,[z8,z2,z146,z3,z4,z234,z6]),(0,[z8,z235,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z236]),(0,[z237,z8,z2,z3,z4,z5,z6]),(0,[z238,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z239,z6])],[(0,[z8,z2,z3,z240,z4,z5,z6]),(0,[z8,z2,z3,z72,z4,z147,z6])],[(0,[z143,z8,z2,z3,z241,z5,z6]),(0,[z8,z2,z3,z4,z105,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z242]),(0,[z8,z243,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z244,z6])],[(0,[z8,z2,z3,z29,z4,z245,z6])],[(0,[z8,z2,z3,z4,z246,z5,z6]),(0,[z8,z2,z3,z4,z5,z247,z6]),(0,[z8,z2,z3,z248,z4,z5,z6]),(0,[z249,z8,z2,z3,z4,z5,z6])],[(0,[z8,z43,z2,z3,z4,z5,z6])],[(0,[z8,z2,z250,z3,z4,z5,z6]),(0,[z8,z251,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z252,z6])]],
   [[(0,[z253,z8,z2,z3,z4,z5,z6]),(0,[z143,z8,z2,z3,z187,z5,z6]),(0,[z8,z24,z2,z3,z4,z105,z6]),(0,[z254,z8,z2,z3,z4,z5,z6]),(0,[z255,z8,z2,z3,z4,z5,z6])],[(0,[z1,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z256,z6]),(0,[z8,z2,z3,z4,z257,z5,z6]),(0,[z172,z35,z8,z2,z3,z5,z6]),(0,[z8,z2,z258,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z259]),(0,[z1,z8,z2,z3,z4,z5,z260]),(0,[z261,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z262]),(0,[z263,z8,z2,z3,z4,z5,z6]),(0,[z264,z8,z2,z3,z4,z5,z6]),(0,[z23,z190,z8,z2,z3,z4,z6]),(0,[z265,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z234,z6])],[(0,[z7,z8,z100,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z266,z6]),(0,[z267,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z268]),(0,[z8,z2,z269,z3,z4,z5,z6])],[(0,[z8,z2,z3,z270,z4,z5,z6]),(0,[z80,z8,z24,z2,z3,z4,z6]),(0,[z8,z2,z228,z3,z4,z5,z6]),(0,[z8,z2,z3,z271,z4,z5,z6])],[(0,[z272,z8,z2,z3,z4,z5,z6]),(0,[z80,z8,z2,z3,z4,z64,z6])]],
   [[(0,[z273,z8,z2,z3,z4,z5,z6]),(0,[z274,z8,z2,z3,z4,z5,z6])],[(0,[z163,z8,z24,z2,z3,z4,z6]),(0,[z176,z8,z2,z146,z3,z4,z5]),(0,[z8,z2,z3,z4,z5,z275,z6]),(0,[z8,z276,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z277,z4,z5,z6]),(0,[z278,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z279,z6]),(0,[z8,z2,z3,z99,z4,z5,z6]),(0,[z8,z2,z3,z4,z280,z5,z6]),(0,[z163,z8,z2,z3,z4,z64,z6]),(0,[z281,z8,z2,z3,z4,z41,z6])],[(0,[z282,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z245,z6]),(0,[z35,z8,z2,z4,z5,z90,z6]),(0,[z8,z2,z146,z4,z5,z94,z6])],[(0,[z8,z2,z283,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z284,z6]),(1,[z8,z2,z3,z285,z4,z6])],[(0,[z286,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z99,z107,z4,z6]),(0,[z8,z2,z3,z4,z287,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z288]),(0,[z8,z2,z3,z4,z5,z289,z6])],[(0,[z290,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z291,z6]),(0,[z8,z2,z3,z292,z4,z5,z6]),(0,[z293,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z294]),(0,[z8,z2,z3,z107,z4,z5,z98])],[(0,[z8,z2,z3,z295,z4,z5,z6]),(0,[z8,z2,z3,z107,z4,z40,z6])]],
   [[(0,[z296,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z297,z6]),(0,[z8,z2,z3,z4,z5,z298,z6])],[(0,[z299,z8,z2,z3,z4,z5,z6]),(0,[z0,z8,z2,z3,z138,z5,z6]),(0,[z300,z8,z2,z3,z4,z5,z6]),(0,[z163,z8,z2,z3,z4,z5,z98]),(0,[z8,z301,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z302,z4,z5,z6]),(0,[z303,z2,z3,z82,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z304,z6]),(0,[z8,z2,z3,z4,z305,z5,z6]),(0,[z8,z2,z89,z3,z36,z5,z6]),(0,[z8,z2,z146,z3,z4,z5,z6])],[(0,[z1,z8,z2,z3,z4,z306,z6]),(0,[z8,z2,z3,z4,z5,z307,z6]),(0,[z8,z2,z3,z4,z5,z308,z6]),(0,[z309,z8,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z15,z4,z6])],[(0,[z8,z2,z3,z4,z5,z310,z6]),(0,[z8,z2,z3,z4,z5,z311,z6]),(0,[z8,z312,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z313])],[(0,[z8,z2,z3,z314,z4,z5,z6])],[(0,[z315,z8,z2,z3,z4,z5,z6]),(0,[z23,z8,z2,z3,z99,z4,z6]),(0,[z8,z2,z3,z4,z5,z6,z316]),(0,[z8,z2,z3,z4,z317,z5,z6]),(0,[z8,z2,z318,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z319,z6]),(0,[z176,z8,z2,z3,z4,z5,z185])],[(0,[z8,z2,z3,z4,z5,z320,z6]),(0,[z8,z2,z3,z4,z321,z5,z6]),(0,[z8,z26,z3,z29,z4,z5,z6]),(0,[z8,z2,z89,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z322])]],
   [[(0,[z8,z2,z3,z323,z4,z5,z6]),(0,[z324,z8,z2,z3,z4,z5,z6]),(1,[z175,z2,z3,z4,z5,z6])],[(0,[z325,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z326,z4,z5,z6]),(0,[z8,z2,z3,z327,z4,z5,z6]),(1,[z111,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z328,z4,z5,z6])],[(0,[z8,z2,z3,z3,z4,z5,z6]),(0,[z329,z8,z2,z3,z4,z5,z6]),(0,[z135,z8,z330,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z5,z331,z6]),(0,[z8,z2,z3,z93,z4,z5,z6])],[(0,[z8,z2,z3,z4,z332,z5,z6]),(0,[z180,z118,z2,z3,z4,z5,z6])],[(0,[z8,z2,z333,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z5,z6]),(0,[z334,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z53]),(0,[z8,z2,z3,z4,z5,z335,z6]),(0,[z8,z2,z3,z4,z336,z5,z6]),(0,[z8,z2,z146,z3,z121,z4,z6])],[(0,[z8,z2,z3,z4,z5,z337,z6]),(0,[z8,z2,z3,z4,z5,z338,z6])],[(0,[z8,z2,z3,z339,z4,z5,z6]),(0,[z0,z253,z2,z3,z4,z5,z6]),(0,[z340,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z292,z82,z4,z6]),(1,[z8,z2,z3,z10,z41,z6])]],
   [[(0,[z341,z8,z2,z3,z4,z5,z6]),(0,[z80,z8,z2,z3,z72,z4,z6])],[(0,[z202,z43,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z342,z6])],[(0,[z343,z8,z2,z3,z4,z5,z6]),(0,[z344,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z6,z345]),(0,[z8,z2,z3,z4,z5,z6,z18])],[],[(0,[z8,z2,z3,z4,z5,z346,z6])],[(0,[z8,z347,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z348,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z349,z6]),(0,[z8,z2,z3,z4,z350,z5,z6])],[(0,[z8,z2,z3,z4,z5,z351,z6]),(0,[z8,z2,z3,z352,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z353]),(0,[z190,z8,z2,z3,z107,z4,z6]),(0,[z8,z2,z354,z3,z4,z5,z6]),(0,[z8,z2,z130,z3,z72,z4,z6]),(0,[z8,z2,z355,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z6,z356]),(0,[z8,z2,z3,z72,z4,z5,z357])],[(0,[z8,z2,z3,z4,z5,z358,z6]),(0,[z359,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z360,z5,z6])],[(0,[z8,z2,z3,z4,z361,z5,z6]),(1,[z303,z2,z3,z4,z5,z6]),(0,[z362,z8,z2,z3,z4,z5,z6]),(0,[z363,z8,z2,z3,z4,z5,z6]),(0,[z364,z8,z2,z3,z4,z5,z6]),(0,[z365,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z366,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z87,z5,z6]),(0,[z8,z2,z3,z138,z5,z6,z18]),(0,[z23,z8,z2,z3,z4,z40,z6])],[(1,[z8,z2,z3,z4,z214,z6]),(0,[z118,z8,z2,z3,z4,z40,z6]),(0,[z8,z2,z3,z4,z5,z367,z6]),(1,[z8,z2,z146,z4,z5,z94])],[(0,[z8,z368,z2,z3,z4,z5,z6]),(0,[z253,z8,z2,z3,z4,z5,z96]),(0,[z8,z2,z3,z369,z4,z5,z6]),(0,[z176,z8,z330,z3,z4,z5,z6]),(0,[z370,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z371,z6]),(0,[z372,z8,z2,z3,z4,z5,z6]),(0,[z373,z8,z2,z3,z4,z5,z6]),(0,[z374,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z375,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z376])],[(0,[z8,z2,z3,z4,z5,z306,z6]),(0,[z8,z2,z3,z4,z5,z6,z377]),(0,[z8,z100,z2,z9,z4,z5,z6]),(0,[z23,z8,z2,z3,z4,z5,z6]),(0,[z378,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z379,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z380,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z381,z6]),(0,[z281,z8,z2,z3,z10,z5,z6])],[(0,[z382,z8,z2,z3,z4,z5,z6]),(0,[z8,z383,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z384,z6])],[(0,[z76,z8,z2,z77,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z385,z6]),(0,[z8,z2,z3,z4,z5,z386,z6])],[(0,[z8,z2,z387,z3,z4,z5,z6]),(0,[z7,z8,z2,z82,z4,z5,z6]),(0,[z8,z24,z2,z3,z4,z41,z6]),(0,[z388,z8,z2,z3,z4,z5,z6]),(0,[z389,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z390,z6]),(0,[z180,z8,z2,z3,z99,z4,z6]),(0,[z135,z8,z2,z146,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z391,z6]),(0,[z8,z2,z3,z72,z4,z41,z6])],[(0,[z8,z392,z2,z3,z4,z5,z6]),(0,[z8,z393,z2,z3,z4,z5,z6]),(0,[z253,z2,z3,z4,z5,z95,z6]),(1,[z8,z2,z3,z15,z4,z6]),(0,[z35,z8,z2,z3,z5,z90,z6]),(0,[z8,z2,z3,z4,z394,z5,z6])],[(0,[z395,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z21,z5,z6]),(0,[z396,z8,z2,z3,z4,z5,z6]),(0,[z397,z8,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z2,z3,z4,z5,z142]),(0,[z8,z2,z3,z4,z5,z6,z398])],[(0,[z8,z2,z3,z4,z5,z6,z399]),(0,[z0,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z400,z6])],[(0,[z76,z43,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z401,z4,z5,z6]),(0,[z143,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z402,z6]),(0,[z403,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z404,z5,z6]),(0,[z8,z24,z2,z3,z4,z147,z6]),(0,[z8,z2,z3,z51,z4,z5,z18]),(1,[z163,z8,z2,z3,z4,z98])],[(0,[z8,z2,z405,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z54]),(0,[z8,z406,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z407,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z408]),(0,[z8,z2,z3,z4,z94,z6,z345]),(0,[z8,z409,z2,z3,z4,z5,z6])],[(0,[z410,z8,z2,z3,z4,z5,z6]),(0,[z172,z8,z2,z3,z4,z5,z6]),(0,[z172,z8,z2,z3,z5,z27,z6]),(0,[z23,z8,z2,z3,z4,z145,z6])],[(0,[z8,z2,z3,z4,z5,z411,z6]),(0,[z8,z2,z3,z4,z412,z5,z6]),(0,[z166,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z413,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z6,z414]),(0,[z415,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z416]),(0,[z135,z176,z8,z2,z3,z4,z5]),(0,[z35,z8,z2,z89,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z417,z6]),(1,[z197,z2,z3,z4,z5,z6]),(0,[z8,z2,z418,z3,z4,z5,z6]),(0,[z8,z2,z3,z107,z4,z147,z6])],[(0,[z85,z8,z2,z86,z4,z5,z6]),(0,[z419,z8,z2,z3,z4,z5,z6]),(0,[z8,z420,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z357]),(0,[z8,z2,z421,z3,z4,z5,z6])],[(0,[z8,z2,z3,z422,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z70,z6]),(0,[z423,z8,z2,z3,z4,z5,z6]),(0,[z424,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z94,z6,z136]),(0,[z8,z2,z3,z4,z5,z425,z6]),(0,[z426,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z427,z6]),(0,[z8,z2,z3,z4,z5,z428,z6]),(0,[z17,z8,z2,z3,z285,z4,z6]),(0,[z8,z2,z3,z429,z4,z5,z6])],[(0,[z39,z8,z43,z3,z4,z5,z6]),(0,[z8,z2,z430,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z431,z5,z6]),(0,[z8,z2,z3,z432,z4,z5,z6])],[(1,[z253,z2,z3,z4,z5,z95]),(0,[z8,z2,z3,z4,z5,z433,z6]),(0,[z434,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z435,z4,z5,z6]),(0,[z8,z2,z436,z3,z4,z5,z6]),(0,[z23,z163,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z437,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z438])],[(0,[z439,z8,z2,z3,z4,z5,z6]),(0,[z440,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z441,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z442,z6]),(0,[z8,z2,z3,z4,z443,z5,z6])]],
   [[(0,[z444,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z445,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z446,z6]),(0,[z8,z2,z3,z447,z4,z5,z6]),(1,[z8,z2,z3,z51,z5,z68])],[(0,[z8,z2,z3,z4,z5,z448,z6]),(0,[z39,z76,z2,z3,z4,z5,z6]),(0,[z1,z8,z2,z3,z21,z5,z6]),(0,[z180,z8,z2,z3,z4,z40,z6]),(0,[z8,z2,z449,z3,z4,z5,z6]),(0,[z450,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z451,z6]),(1,[z8,z330,z3,z4,z5,z185])],[(0,[z39,z8,z44,z3,z4,z5,z6]),(0,[z8,z2,z3,z452,z4,z5,z6]),(0,[z8,z2,z453,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z40,z64,z6]),(1,[z8,z26,z3,z29,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z454])],[(1,[z8,z2,z3,z157,z4,z6]),(0,[z455,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z456,z5,z6])],[(0,[z8,z2,z3,z4,z5,z457,z6]),(0,[z180,z8,z2,z3,z4,z5,z6]),(0,[z237,z8,z2,z3,z82,z4,z6])],[(0,[z176,z8,z2,z3,z4,z5,z6])],[(0,[z17,z175,z2,z3,z4,z5,z6])]],
   [[(0,[z458,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z146,z3,z4,z5,z98]),(0,[z17,z8,z2,z3,z5,z6,z18])],[(0,[z8,z2,z3,z4,z459,z5,z6]),(0,[z8,z2,z3,z4,z5,z460,z6]),(0,[z8,z2,z3,z29,z4,z5,z6]),(0,[z176,z8,z3,z4,z5,z6,z54]),(0,[z8,z2,z130,z3,z4,z64,z6])],[(0,[z8,z2,z3,z4,z5,z133,z6]),(0,[z80,z8,z2,z3,z4,z6,z98])],[(0,[z8,z2,z461,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z462,z6]),(0,[z8,z2,z463,z3,z4,z5,z6])],[(0,[z8,z464,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z465])],[(0,[z466,z8,z2,z3,z4,z5,z6]),(0,[z2,z3,z352,z82,z4,z5,z6]),(0,[z467,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z468]),(0,[z8,z2,z36,z4,z5,z90,z6]),(0,[z8,z2,z3,z4,z469,z5,z6]),(0,[z163,z8,z2,z3,z4,z6,z98])],[],[(0,[z7,z8,z3,z82,z4,z5,z6]),(0,[z8,z2,z72,z4,z5,z64,z6]),(0,[z8,z2,z3,z470,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z471,z6]),(0,[z7,z8,z2,z3,z4,z5,z6]),(0,[z135,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z472]),(0,[z163,z8,z2,z3,z4,z5,z147])],[(0,[z143,z8,z2,z3,z52,z4,z6]),(0,[z8,z2,z3,z4,z5,z6,z473]),(0,[z8,z2,z3,z4,z5,z6,z474]),(0,[z8,z2,z130,z3,z4,z6,z98])],[(0,[z8,z2,z3,z99,z72,z4,z6]),(0,[z475,z8,z2,z3,z4,z5,z6]),(1,[z2,z3,z352,z4,z5,z6]),(0,[z8,z476,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z477])],[(0,[z172,z202,z8,z3,z4,z5,z6]),(0,[z478,z8,z2,z3,z4,z5,z6]),(0,[z479,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z480,z6]),(0,[z8,z2,z3,z4,z5,z40,z6]),(0,[z8,z2,z3,z481,z4,z5,z6]),(0,[z8,z2,z3,z482,z4,z5,z6]),(0,[z8,z2,z483,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z484]),(0,[z8,z2,z3,z485,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z486]),(0,[z8,z2,z3,z77,z4,z5,z6]),(1,[z172,z8,z3,z5,z27,z6]),(0,[z8,z2,z3,z4,z5,z487,z6]),(0,[z8,z488,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z489,z4,z5,z6]),(0,[z8,z2,z3,z195,z4,z5,z6]),(0,[z490,z8,z2,z3,z4,z5,z6]),(0,[z166,z8,z2,z3,z4,z6,z54])],[(0,[z76,z8,z2,z86,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z491,z6]),(0,[z492,z8,z2,z3,z4,z5,z6]),(0,[z281,z8,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z6,z493]),(0,[z8,z2,z494,z3,z4,z5,z6]),(0,[z8,z495,z2,z3,z4,z5,z6]),(0,[z135,z8,z28,z3,z4,z5,z6])],[(0,[z39,z172,z8,z3,z4,z5,z6]),(1,[z85,z2,z86,z4,z5,z6]),(0,[z132,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z6]),(0,[z8,z496,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z497,z6]),(0,[z8,z2,z3,z498,z4,z5,z6]),(1,[z8,z2,z3,z93,z4,z6])],[(0,[z8,z2,z3,z4,z5,z499,z6]),(0,[z8,z2,z3,z4,z5,z500,z6]),(0,[z501,z8,z2,z3,z4,z5,z6]),(0,[z23,z80,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z90,z6]),(0,[z8,z2,z3,z4,z5,z502,z6]),(0,[z8,z2,z3,z4,z503,z5,z6]),(0,[z8,z2,z504,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z505,z6]),(0,[z506,z8,z2,z3,z4,z5,z6]),(0,[z188,z8,z2,z3,z29,z4,z6]),(0,[z8,z2,z3,z10,z4,z41,z6]),(0,[z8,z2,z3,z4,z5,z68,z6]),(0,[z8,z2,z3,z507,z4,z5,z6])],[(0,[z508,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z241,z5,z6]),(0,[z23,z8,z2,z3,z4,z105,z6]),(0,[z8,z2,z3,z4,z5,z509,z6])],[(0,[z23,z8,z3,z4,z5,z145,z6]),(0,[z8,z2,z3,z4,z5,z510,z6]),(0,[z8,z2,z511,z3,z4,z5,z6]),(0,[z512,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z513,z4,z5,z6])],[(0,[z8,z2,z3,z514,z4,z5,z6])],[(0,[z1,z8,z2,z3,z157,z4,z6]),(0,[z515,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z516,z6]),(0,[z190,z8,z2,z3,z4,z5,z6]),(0,[z197,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z51,z4,z5,z68]),(0,[z8,z2,z3,z4,z5,z6,z517])]],
   [[(0,[z518,z8,z2,z3,z4,z5,z6]),(0,[z135,z8,z228,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z519,z6]),(0,[z17,z8,z2,z3,z4,z384,z6]),(0,[z520,z8,z2,z3,z4,z5,z6])],[(1,[z180,z2,z3,z99,z4,z6]),(1,[z8,z2,z3,z187,z5,z6]),(0,[z8,z2,z3,z521,z4,z5,z6])],[(0,[z8,z2,z3,z522,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z523,z6])],[(0,[z524,z8,z2,z3,z4,z5,z6])],[(0,[z39,z202,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z525]),(0,[z8,z2,z3,z36,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z526]),(0,[z8,z2,z3,z527,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z528])],[(0,[z8,z2,z3,z138,z51,z5,z6]),(0,[z8,z2,z3,z4,z241,z5,z6]),(0,[z529,z8,z2,z3,z4,z5,z6]),(0,[z530,z8,z2,z3,z4,z5,z6]),(0,[z8,z531,z2,z3,z4,z5,z6])],[(0,[z532,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z533,z5,z6]),(0,[z8,z534,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z107,z4,z147])],[(0,[z535,z8,z2,z3,z4,z5,z6]),(0,[z8,z24,z2,z3,z99,z4,z6]),(0,[z143,z8,z2,z3,z4,z133,z6]),(0,[z8,z2,z3,z4,z5,z6,z536]),(0,[z8,z2,z3,z4,z5,z145,z6]),(0,[z8,z330,z2,z146,z3,z4,z5]),(0,[z8,z2,z3,z537,z4,z5,z6])]],
   [[(0,[z8,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z538,z4,z5,z6]),(0,[z8,z2,z3,z52,z4,z5,z6]),(0,[z8,z2,z3,z539,z4,z5,z6])],[(0,[z8,z540,z2,z3,z4,z5,z6]),(0,[z8,z2,z541,z3,z4,z5,z6])],[(1,[z39,z44,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z542]),(0,[z172,z8,z2,z89,z3,z5,z6]),(0,[z8,z2,z3,z4,z5,z543,z6]),(0,[z8,z2,z3,z4,z5,z6,z544])],[(0,[z202,z8,z43,z3,z4,z5,z6]),(0,[z545,z8,z2,z3,z4,z5,z6]),(0,[z188,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z546,z6]),(0,[z547,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z548,z4,z5,z6]),(0,[z8,z549,z2,z3,z4,z5,z6]),(0,[z550,z8,z2,z3,z4,z5,z6]),(0,[z551,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z552,z4,z5,z6]),(0,[z8,z2,z3,z72,z4,z5,z454])],[(0,[z8,z2,z3,z4,z553,z5,z6]),(0,[z554,z8,z2,z3,z4,z5,z6]),(0,[z8,z24,z2,z130,z3,z4,z6]),(0,[z8,z2,z3,z555,z4,z5,z6])],[(0,[z556,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z557,z5,z6]),(1,[z237,z8,z2,z3,z4,z6]),(0,[z8,z2,z558,z3,z4,z5,z6])],[(0,[z559,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z560])]],
   [[(0,[z8,z2,z3,z561,z4,z5,z6]),(0,[z8,z2,z3,z562,z4,z5,z6])],[(0,[z8,z2,z3,z563,z4,z5,z6]),(0,[z8,z2,z564,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z565,z6]),(0,[z253,z8,z2,z3,z4,z5,z95]),(0,[z566,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z285,z4,z5,z6])],[(0,[z202,z8,z44,z3,z4,z5,z6]),(0,[z8,z2,z3,z567,z4,z5,z6]),(0,[z568,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z51,z4,z5,z6])],[(0,[z8,z2,z3,z569,z4,z5,z6]),(0,[z8,z2,z3,z107,z4,z41,z6])],[(0,[z8,z570,z2,z3,z4,z5,z6]),(0,[z8,z571,z2,z3,z4,z5,z6]),(0,[z8,z330,z2,z3,z4,z5,z185]),(0,[z8,z2,z146,z3,z4,z5,z94])],[(0,[z8,z2,z3,z572,z4,z5,z6]),(1,[z8,z2,z130,z72,z4,z6])],[(0,[z8,z2,z573,z3,z4,z5,z6]),(0,[z0,z2,z3,z138,z4,z5,z6])],[(0,[z8,z2,z3,z574,z4,z5,z6]),(0,[z135,z8,z2,z3,z4,z5,z94]),(0,[z575,z8,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z576,z2,z3,z4,z5,z6]),(0,[z8,z2,z577,z3,z4,z5,z6]),(0,[z578,z8,z2,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z4,z5,z6]),(0,[z579,z8,z2,z3,z4,z5,z6])],[(0,[z0,z8,z2,z3,z21,z5,z6]),(0,[z8,z3,z29,z4,z5,z27,z6]),(0,[z8,z2,z3,z4,z5,z6,z580]),(0,[z581,z8,z2,z3,z4,z5,z6]),(0,[z8,z582,z2,z3,z4,z5,z6])],[(0,[z583,z8,z2,z3,z4,z5,z6]),(0,[z172,z8,z2,z3,z29,z5,z6]),(0,[z8,z2,z3,z584,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z585])],[(1,[z176,z8,z3,z4,z5,z54])],[(0,[z586,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z587,z3,z4,z5,z6]),(0,[z588,z8,z2,z3,z4,z5,z6]),(0,[z8,z589,z2,z3,z4,z5,z6]),(0,[z253,z2,z3,z4,z21,z5,z6]),(0,[z8,z2,z3,z99,z4,z64,z6]),(0,[z253,z143,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z590,z4,z5,z6]),(0,[z8,z2,z3,z591,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z592])],[(0,[z8,z2,z3,z593,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z594,z6]),(0,[z8,z2,z3,z4,z5,z595,z6])],[(0,[z111,z8,z2,z3,z4,z5,z6]),(0,[z8,z596,z2,z3,z4,z5,z6]),(0,[z597,z8,z2,z3,z4,z5,z6])]],
   [[],[(0,[z8,z2,z3,z598,z4,z5,z6]),(0,[z8,z599,z2,z3,z4,z5,z6]),(0,[z8,z2,z600,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z234,z6])],[(0,[z8,z2,z3,z601,z4,z5,z6]),(0,[z602,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z72,z4,z5,z6]),(0,[z8,z2,z130,z72,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z357,z6])],[(1,[z202,z43,z3,z4,z5,z6]),(0,[z8,z2,z3,z603,z4,z5,z6])],[(0,[z8,z2,z604,z3,z4,z5,z6]),(0,[z8,z9,z3,z82,z4,z5,z6])],[(0,[z8,z2,z605,z3,z4,z5,z6]),(0,[z8,z2,z3,z606,z4,z5,z6]),(0,[z303,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z607,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z454]),(0,[z8,z2,z3,z4,z5,z147,z6])],[(0,[z85,z8,z2,z3,z4,z5,z6]),(0,[z608,z8,z2,z3,z4,z5,z6]),(1,[z190,z8,z2,z4,z64,z6]),(0,[z8,z2,z146,z3,z4,z5,z136])],[(0,[z8,z2,z609,z3,z4,z5,z6]),(0,[z610,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z611,z6]),(0,[z8,z330,z2,z3,z4,z5,z54]),(0,[z8,z2,z612,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z6,z613]),(0,[z614,z8,z2,z3,z4,z5,z6]),(0,[z80,z8,z2,z3,z10,z4,z6]),(0,[z80,z8,z2,z3,z107,z4,z6]),(0,[z163,z8,z2,z3,z4,z5,z6])],[(0,[z615,z8,z2,z3,z4,z5,z6]),(0,[z8,z616,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z292,z4,z6]),(1,[z8,z2,z3,z4,z245,z6]),(0,[z617,z8,z2,z3,z4,z5,z6]),(0,[z135,z8,z2,z3,z4,z5,z136])],[(0,[z43,z2,z86,z3,z4,z5,z6]),(0,[z8,z2,z3,z618,z4,z5,z6]),(0,[z2,z3,z138,z4,z21,z5,z6]),(0,[z281,z80,z8,z2,z3,z4,z6]),(0,[z17,z8,z2,z3,z51,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z619])],[(0,[z202,z8,z2,z3,z4,z5,z6]),(0,[z8,z620,z2,z3,z4,z5,z6]),(0,[z621,z8,z2,z3,z4,z5,z6]),(0,[z163,z8,z2,z3,z107,z4,z6])],[(0,[z8,z2,z3,z4,z5,z6,z622]),(0,[z8,z623,z2,z3,z4,z5,z6]),(0,[z624,z8,z2,z3,z4,z5,z6])],[(0,[z625,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z626,z4,z5,z6]),(0,[z8,z2,z3,z4,z40,z6,z98]),(0,[z8,z2,z627,z3,z4,z5,z6]),(0,[z8,z2,z628,z3,z4,z5,z6]),(0,[z135,z8,z2,z3,z4,z5,z98])],[(0,[z629,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z630,z6]),(0,[z8,z2,z631,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z64,z6])]],
   [[(0,[z8,z2,z3,z632,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z142]),(0,[z633,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z634]),(0,[z8,z2,z3,z107,z4,z5,z147])],[(0,[z76,z2,z3,z77,z4,z5,z6]),(0,[z635,z8,z2,z3,z4,z5,z6])],[(0,[z202,z8,z2,z3,z538,z4,z6]),(0,[z8,z2,z3,z4,z5,z6,z636]),(0,[z0,z2,z3,z4,z5,z6,z96]),(0,[z8,z2,z637,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z136]),(0,[z8,z2,z3,z4,z5,z6,z638])],[(0,[z8,z2,z3,z639,z4,z5,z6]),(0,[z2,z3,z4,z21,z5,z6,z96]),(0,[z143,z2,z3,z4,z5,z6,z96]),(0,[z8,z2,z3,z4,z5,z640,z6]),(0,[z641,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z642]),(0,[z8,z643,z2,z3,z4,z5,z6]),(0,[z17,z8,z2,z3,z4,z5,z18])],[(0,[z8,z3,z4,z105,z5,z145,z6]),(0,[z644,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z345])],[(0,[z190,z8,z24,z2,z3,z4,z6]),(0,[z645,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z646,z5,z6]),(0,[z190,z8,z2,z3,z4,z64,z6])],[(0,[z8,z2,z3,z4,z5,z647,z6]),(0,[z648,z8,z2,z3,z4,z5,z6]),(0,[z8,z100,z9,z3,z4,z5,z6]),(0,[z23,z8,z2,z3,z4,z147,z6]),(0,[z8,z2,z3,z4,z5,z6,z649]),(0,[z8,z2,z3,z4,z5,z6,z98])]],
   [[(0,[z8,z650,z2,z3,z4,z5,z6])],[(0,[z8,z2,z651,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z652,z6]),(0,[z653,z8,z2,z3,z4,z5,z6]),(0,[z654,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z655,z6]),(1,[z8,z2,z89,z36,z5,z6]),(0,[z190,z8,z2,z4,z5,z64,z6]),(1,[z281,z80,z8,z2,z3,z6]),(0,[z8,z2,z3,z5,z68,z6,z18])],[(0,[z132,z8,z3,z4,z21,z5,z6]),(0,[z656,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z657,z3,z4,z5,z6]),(0,[z8,z2,z658,z3,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z6]),(0,[z39,z2,z86,z3,z4,z5,z6]),(0,[z8,z330,z100,z3,z4,z5,z6]),(0,[z8,z2,z659,z3,z4,z5,z6]),(0,[z660,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z6,z53]),(0,[z8,z2,z3,z4,z5,z661,z6]),(0,[z281,z80,z8,z2,z3,z5,z6])],[(1,[z8,z2,z3,z4,z5,z260]),(0,[z662,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z663,z4,z5,z6]),(0,[z8,z2,z3,z4,z664,z5,z6]),(0,[z8,z2,z3,z665,z4,z5,z6])],[(0,[z8,z2,z666,z3,z4,z5,z6]),(0,[z8,z2,z667,z3,z4,z5,z6]),(0,[z35,z8,z2,z3,z4,z70,z6])],[(0,[z202,z8,z2,z3,z4,z381,z6]),(0,[z8,z2,z3,z4,z5,z214,z6]),(0,[z8,z330,z3,z4,z5,z185,z6]),(0,[z668,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z669,z4,z5,z6]),(0,[z8,z2,z3,z670,z4,z5,z6])],[(0,[z39,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z671,z6]),(0,[z672,z8,z2,z3,z4,z5,z6]),(1,[z8,z24,z3,z4,z105,z6]),(0,[z8,z2,z3,z4,z5,z6,z673])]],
   [[(0,[z8,z2,z3,z4,z674,z5,z6]),(0,[z8,z2,z3,z675,z4,z5,z6]),(1,[z35,z8,z2,z5,z90,z6])],[(0,[z8,z3,z4,z5,z185,z6,z54]),(0,[z80,z8,z2,z3,z5,z41,z6])],[(0,[z676,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z538,z4,z6]),(0,[z143,z8,z2,z3,z4,z5,z96]),(0,[z8,z2,z3,z4,z5,z95,z18]),(0,[z8,z100,z2,z82,z4,z5,z6])],[(0,[z8,z2,z677,z3,z4,z5,z6]),(0,[z8,z678,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z260,z6]),(1,[z7,z8,z82,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z679]),(0,[z8,z2,z3,z4,z5,z384,z6]),(0,[z8,z2,z3,z4,z5,z6,z680])],[(0,[z76,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z4,z5,z6]),(0,[z2,z3,z99,z4,z5,z40,z6]),(0,[z8,z2,z3,z4,z5,z681,z6]),(0,[z8,z2,z3,z4,z5,z27,z6]),(0,[z8,z2,z89,z36,z4,z5,z6]),(0,[z682,z8,z2,z3,z4,z5,z6])],[(0,[z683,z8,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z21,z5,z6]),(0,[z8,z2,z3,z684,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z685]),(0,[z8,z2,z3,z4,z5,z686,z6]),(0,[z8,z2,z3,z4,z5,z6,z687]),(0,[z190,z8,z2,z130,z4,z5,z6]),(1,[z135,z8,z2,z4,z5,z136]),(1,[z8,z2,z3,z121,z4,z6])],[(0,[z8,z2,z86,z3,z4,z5,z6])]],
   [[(0,[z688,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z689])],[(0,[z8,z2,z3,z4,z5,z690,z6])],[(0,[z8,z2,z3,z4,z5,z691,z6]),(0,[z692,z8,z2,z3,z4,z5,z6]),(0,[z8,z693,z2,z3,z4,z5,z6])],[(0,[z8,z2,z694,z3,z4,z5,z6]),(0,[z8,z330,z3,z82,z4,z5,z6]),(0,[z695,z8,z2,z3,z4,z5,z6])],[(0,[z8,z330,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z138,z4,z5,z6]),(1,[z8,z2,z3,z4,z306,z6]),(0,[z8,z2,z3,z99,z4,z41,z6]),(0,[z696,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z147,z6,z98]),(0,[z8,z2,z3,z4,z697,z5,z6])],[(1,[z8,z2,z3,z4,z381,z6]),(0,[z8,z2,z3,z4,z5,z698,z6]),(0,[z8,z2,z699,z3,z4,z5,z6]),(0,[z700,z8,z2,z3,z4,z5,z6]),(0,[z8,z701,z2,z3,z4,z5,z6])],[(0,[z76,z85,z2,z3,z4,z5,z6]),(0,[z80,z8,z2,z3,z99,z4,z6]),(0,[z8,z2,z702,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z703,z5,z6]),(0,[z8,z2,z3,z4,z5,z704,z6]),(0,[z190,z8,z2,z3,z72,z4,z6]),(0,[z705,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z706,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z76,z2,z77,z4,z214,z6]),(1,[z2,z707,z4,z5,z6]),(0,[z8,z708,z3,z4,z5,z6]),(0,[z709,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z241,z5,z96]),(0,[z8,z2,z3,z4,z710,z6]),(0,[z8,z2,z3,z4,z245,z6]),(0,[z8,z2,z711,z4,z5,z6]),(0,[z8,z2,z3,z4,z712,z6]),(1,[z8,z3,z4,z5,z713]),(0,[z8,z2,z3,z4,z91,z98])],[(0,[z8,z2,z3,z714,z4,z6]),(0,[z8,z2,z3,z4,z5,z715]),(0,[z8,z2,z3,z4,z716,z6]),(0,[z515,z8,z2,z3,z4,z98]),(0,[z7,z8,z292,z82,z4,z6])],[(0,[z8,z2,z3,z4,z5,z717]),(0,[z8,z2,z3,z4,z5,z718]),(0,[z135,z8,z2,z3,z4,z345])],[(0,[z8,z719,z2,z3,z4,z6]),(0,[z109,z8,z2,z3,z5,z18]),(0,[z8,z2,z4,z5,z720,z6]),(0,[z2,z3,z4,z5,z721,z6]),(0,[z8,z2,z3,z537,z41,z6]),(0,[z8,z722,z3,z4,z5,z6]),(0,[z8,z2,z3,z723,z4,z6])]],
   [[(0,[z8,z724,z2,z3,z4,z6]),(0,[z8,z2,z3,z725,z4,z6]),(0,[z8,z2,z3,z4,z5,z726]),(0,[z8,z2,z3,z4,z5,z727]),(0,[z2,z3,z4,z5,z6,z728]),(0,[z8,z24,z3,z4,z443,z6]),(0,[z729,z8,z228,z3,z4,z6])],[(0,[z8,z2,z3,z4,z730,z6]),(0,[z2,z3,z731,z4,z40,z6]),(0,[z80,z8,z2,z3,z562,z6]),(0,[z175,z2,z3,z4,z5,z18])],[(0,[z8,z2,z3,z732,z4,z6]),(0,[z8,z2,z3,z4,z733,z6]),(0,[z8,z2,z3,z4,z734,z6]),(0,[z8,z2,z3,z4,z5,z142]),(0,[z8,z2,z3,z735,z4,z6]),(0,[z143,z2,z3,z4,z5,z96]),(0,[z8,z2,z3,z4,z736,z6]),(0,[z737,z2,z3,z4,z5,z6]),(0,[z738,z8,z2,z3,z4,z6])],[(0,[z8,z3,z4,z5,z739,z6]),(0,[z8,z2,z3,z740,z5,z6]),(0,[z741,z8,z2,z3,z4,z6]),(0,[z75,z8,z2,z3,z5,z6]),(0,[z8,z2,z3,z4,z742,z6]),(0,[z23,z8,z3,z4,z743,z6]),(0,[z35,z8,z2,z15,z90,z6])]],
   [[(0,[z744,z8,z2,z3,z5,z6]),(0,[z8,z2,z707,z4,z5,z6]),(0,[z8,z2,z745,z4,z5,z6]),(0,[z8,z2,z3,z4,z147,z746])],[(0,[z8,z2,z747,z4,z5,z6]),(1,[z2,z3,z21,z5,z142]),(0,[z2,z3,z731,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z748]),(0,[z749,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z750]),(0,[z2,z3,z99,z731,z4,z6])],[]],
   [[(0,[z8,z751,z3,z4,z5,z6]),(0,[z180,z2,z3,z731,z4,z6]),(0,[z8,z2,z3,z4,z752,z6]),(0,[z35,z8,z2,z70,z90,z6])],[(0,[z8,z753,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z754]),(0,[z80,z183,z8,z2,z3,z6]),(0,[z8,z2,z3,z187,z133,z6]),(0,[z8,z2,z3,z93,z4,z6]),(0,[z80,z434,z8,z2,z3,z6]),(1,[z8,z2,z3,z4,z746])],[(1,[z755,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z756]),(0,[z8,z2,z3,z757,z4,z6]),(0,[z166,z8,z2,z3,z4,z6]),(0,[z35,z8,z2,z5,z758,z6]),(0,[z8,z2,z3,z759,z5,z6]),(0,[z8,z2,z3,z10,z41,z6]),(0,[z8,z2,z3,z4,z760,z6])],[(0,[z8,z2,z3,z4,z761,z6]),(0,[z7,z75,z8,z82,z5,z6]),(0,[z7,z111,z8,z82,z4,z5]),(0,[z8,z2,z3,z4,z6,z762]),(0,[z8,z2,z4,z763,z64,z6]),(0,[z764,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z765,z5,z6]),(0,[z1,z2,z3,z21,z5,z142]),(0,[z520,z2,z3,z21,z5,z6]),(0,[z8,z2,z3,z241,z5,z6]),(0,[z111,z237,z8,z2,z3,z4]),(0,[z8,z2,z3,z766,z4,z6]),(0,[z163,z8,z2,z3,z4,z268]),(0,[z8,z767,z3,z4,z5,z6])],[(0,[z8,z2,z3,z21,z5,z142]),(0,[z2,z3,z768,z4,z5,z6]),(0,[z8,z2,z3,z769,z4,z6]),(0,[z770,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z345])],[(0,[z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z53])],[(0,[z85,z2,z707,z4,z5,z6]),(0,[z8,z771,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z260]),(0,[z8,z2,z772,z4,z5,z6]),(0,[z2,z3,z773,z4,z5,z6]),(0,[z8,z2,z130,z72,z4,z454]),(0,[z163,z8,z2,z3,z4,z454]),(0,[z8,z2,z3,z4,z6,z774])]],
   [[(0,[z8,z2,z3,z775,z4,z6]),(0,[z776,z8,z2,z3,z4,z6]),(0,[z8,z2,z4,z5,z758,z6])],[(0,[z8,z2,z777,z4,z5,z6]),(0,[z39,z117,z3,z4,z5,z6]),(0,[z180,z2,z3,z99,z4,z6]),(0,[z177,z2,z3,z99,z4,z6]),(0,[z188,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z5,z778,z6]),(0,[z729,z8,z2,z3,z4,z6])],[(0,[z8,z755,z3,z4,z5,z6]),(0,[z8,z24,z3,z4,z105,z6]),(0,[z8,z2,z146,z93,z4,z94])],[(0,[z8,z2,z3,z4,z5,z779]),(0,[z8,z780,z3,z4,z5,z6]),(0,[z189,z2,z3,z4,z40,z6]),(0,[z278,z2,z3,z4,z5,z95]),(0,[z8,z2,z3,z593,z41,z6]),(0,[z35,z8,z2,z5,z90,z6]),(0,[z8,z2,z3,z4,z6,z781]),(0,[z8,z2,z72,z4,z763,z6]),(0,[z738,z8,z2,z3,z5,z6]),(0,[z8,z2,z3,z4,z746,z98])]],
   [[(0,[z8,z2,z4,z5,z6,z782]),(0,[z8,z2,z3,z783,z5,z6]),(0,[z8,z2,z3,z4,z784,z6]),(0,[z8,z2,z3,z4,z785,z6]),(0,[z8,z2,z3,z4,z5,z786]),(0,[z0,z2,z3,z138,z5,z6]),(0,[z8,z2,z3,z4,z306,z142]),(0,[z2,z3,z21,z5,z96,z18]),(0,[z787,z8,z3,z4,z87,z6]),(0,[z8,z2,z3,z107,z4,z307]),(1,[z8,z788,z4,z5,z6]),(0,[z789,z2,z3,z4,z5,z6]),(0,[z8,z2,z269,z72,z4,z6]),(0,[z8,z2,z3,z4,z5,z746])],[(0,[z8,z2,z3,z538,z4,z6]),(0,[z8,z790,z3,z4,z5,z6]),(0,[z791,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z792,z6]),(0,[z793,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z743,z6])],[(0,[z8,z2,z3,z4,z794,z6]),(0,[z795,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z503,z147]),(0,[z8,z2,z3,z107,z4,z147])],[(0,[z8,z2,z3,z4,z5,z796]),(0,[z797,z8,z2,z4,z5,z6]),(0,[z8,z2,z3,z798,z5,z6]),(0,[z799,z2,z3,z4,z5,z6]),(0,[z800,z8,z2,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z801]),(0,[z172,z8,z3,z11,z5,z6]),(0,[z2,z755,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z6]),(0,[z8,z2,z5,z758,z90,z6]),(0,[z8,z802,z3,z4,z5,z6]),(0,[z8,z2,z3,z507,z41,z6])],[(0,[z8,z803,z3,z4,z5,z6]),(0,[z111,z8,z330,z3,z4,z5]),(0,[z8,z2,z3,z4,z6,z804]),(0,[z135,z8,z2,z4,z5,z136])],[(0,[z39,z44,z3,z4,z5,z6]),(0,[z202,z755,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z805,z6]),(0,[z8,z26,z3,z603,z5,z6]),(0,[z8,z3,z4,z105,z743,z6])],[(0,[z755,z44,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z806,z6]),(0,[z8,z2,z3,z807,z4,z6]),(0,[z118,z2,z3,z4,z40,z6]),(0,[z75,z2,z3,z352,z5,z6]),(0,[z8,z2,z3,z808,z4,z6]),(0,[z8,z2,z146,z4,z94,z345])]],
   [[(0,[z8,z2,z3,z99,z4,z454]),(0,[z111,z2,z3,z352,z4,z5]),(0,[z809,z8,z2,z3,z5,z6]),(0,[z8,z3,z4,z5,z6,z713])],[(0,[z8,z2,z3,z4,z5,z810]),(0,[z8,z2,z3,z4,z811,z6]),(0,[z8,z2,z3,z812,z5,z6]),(0,[z8,z2,z3,z138,z5,z142]),(0,[z303,z2,z3,z195,z4,z5]),(0,[z8,z2,z3,z813,z4,z6])],[(0,[z8,z2,z814,z4,z5,z6]),(0,[z815,z8,z2,z3,z5,z6]),(0,[z8,z2,z3,z816,z5,z6]),(0,[z8,z228,z3,z4,z5,z6]),(0,[z75,z8,z2,z3,z292,z6]),(0,[z8,z2,z3,z5,z6,z817]),(0,[z818,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z121,z4,z147])],[(0,[z8,z2,z3,z4,z819,z6]),(0,[z382,z2,z3,z4,z5,z96]),(0,[z820,z2,z3,z4,z5,z6])]],
   [[(0,[z43,z755,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z306,z6]),(0,[z8,z2,z3,z4,z821,z6]),(0,[z8,z2,z3,z822,z5,z6])],[(0,[z8,z2,z3,z4,z5,z823]),(0,[z8,z2,z3,z4,z306,z260]),(1,[z2,z3,z731,z4,z6]),(0,[z8,z2,z3,z4,z824,z6]),(0,[z8,z24,z3,z4,z743,z6]),(0,[z8,z2,z3,z4,z5,z825])],[(0,[z8,z2,z3,z826,z5,z6]),(0,[z8,z2,z3,z827,z4,z6]),(0,[z8,z828,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z829]),(0,[z190,z8,z2,z4,z48,z6]),(0,[z8,z2,z130,z3,z4,z454])],[(0,[z8,z2,z830,z4,z5,z6]),(0,[z8,z3,z4,z743,z145,z6]),(0,[z831,z8,z2,z3,z4,z6]),(0,[z832,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z3,z29,z361,z5,z6]),(0,[z43,z3,z49,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z833]),(0,[z8,z2,z3,z834,z5,z6]),(0,[z8,z2,z3,z4,z835,z6]),(0,[z8,z836,z228,z3,z4,z6])],[(0,[z8,z2,z3,z837,z4,z6]),(0,[z8,z2,z3,z4,z838,z6]),(0,[z8,z2,z3,z839,z4,z5]),(0,[z840,z8,z2,z3,z4,z6]),(0,[z8,z2,z130,z72,z4,z6]),(0,[z8,z2,z3,z4,z380,z147]),(0,[z8,z2,z3,z4,z147,z454])],[(0,[z8,z2,z3,z4,z841,z6]),(1,[z2,z3,z842,z5,z6])],[(0,[z8,z2,z3,z4,z843,z6]),(0,[z2,z86,z548,z4,z5,z6]),(0,[z8,z2,z130,z4,z763,z6])]],
   [[(0,[z1,z2,z3,z157,z21,z6]),(0,[z8,z2,z3,z4,z844,z6]),(0,[z845,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z846])],[(0,[z8,z2,z3,z4,z847,z6]),(0,[z8,z3,z29,z5,z778,z6]),(0,[z175,z2,z3,z285,z4,z6])],[(0,[z8,z2,z3,z4,z848,z6]),(0,[z849,z8,z2,z4,z5,z6]),(0,[z1,z2,z3,z21,z306,z6]),(0,[z8,z24,z3,z669,z4,z6]),(0,[z8,z2,z130,z4,z6,z544])],[(0,[z8,z2,z3,z850,z4,z6]),(0,[z851,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z157,z4,z142]),(0,[z197,z2,z3,z4,z5,z6]),(0,[z176,z8,z3,z4,z5,z54]),(0,[z579,z8,z2,z3,z4,z98]),(0,[z8,z2,z852,z4,z5,z6]),(0,[z80,z55,z8,z2,z3,z6]),(0,[z163,z8,z2,z3,z4,z746])]],
   [[(0,[z8,z2,z3,z853,z5,z6]),(0,[z2,z707,z77,z4,z5,z6]),(0,[z8,z2,z3,z4,z854,z6]),(0,[z855,z8,z2,z3,z5,z6]),(0,[z856,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z857,z6])],[(0,[z202,z3,z4,z287,z5,z6]),(0,[z8,z2,z3,z52,z4,z6]),(0,[z2,z3,z4,z5,z95,z721]),(0,[z8,z858,z3,z4,z5,z6])],[(0,[z2,z3,z707,z4,z5,z6]),(0,[z8,z2,z3,z842,z5,z6]),(0,[z8,z2,z3,z4,z859,z6]),(0,[z621,z2,z3,z99,z4,z6]),(0,[z8,z2,z355,z4,z64,z6]),(0,[z8,z2,z504,z72,z4,z6])],[(0,[z253,z2,z3,z4,z5,z647]),(0,[z860,z2,z3,z4,z5,z6]),(0,[z861,z2,z3,z4,z5,z6]),(0,[z8,z2,z862,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z863,z4,z6]),(0,[z8,z2,z3,z4,z6,z864]),(0,[z0,z2,z3,z4,z5,z142]),(0,[z253,z2,z3,z4,z5,z95]),(0,[z2,z3,z4,z5,z865,z6]),(0,[z111,z8,z228,z3,z4,z5]),(0,[z172,z8,z558,z3,z5,z6]),(0,[z8,z2,z3,z4,z5,z866]),(0,[z8,z2,z3,z5,z68,z867])],[(0,[z76,z2,z639,z4,z5,z6]),(0,[z8,z2,z3,z868,z5,z6]),(0,[z8,z2,z869,z3,z4,z6]),(0,[z8,z2,z3,z4,z870,z6]),(0,[z8,z3,z4,z5,z6,z871]),(0,[z8,z2,z3,z4,z872,z6]),(0,[z2,z3,z81,z352,z5,z6]),(0,[z8,z2,z3,z873,z4,z6]),(0,[z8,z2,z3,z4,z5,z713]),(0,[z8,z874,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z234,z6]),(0,[z8,z2,z3,z4,z5,z875])],[(0,[z8,z2,z3,z51,z5,z480]),(0,[z876,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z877,z6])],[(0,[z202,z43,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z878]),(0,[z7,z8,z788,z4,z5,z6]),(0,[z8,z2,z3,z4,z70,z6]),(0,[z879,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z51,z5,z68])]],
   [[(0,[z8,z2,z3,z4,z880,z6]),(0,[z662,z8,z2,z4,z64,z6]),(0,[z8,z2,z3,z285,z4,z6])],[(0,[z232,z2,z3,z21,z5,z6]),(0,[z59,z2,z3,z4,z40,z6]),(0,[z253,z2,z3,z241,z5,z6]),(0,[z8,z2,z4,z5,z6,z881]),(0,[z8,z2,z882,z4,z5,z6]),(0,[z8,z2,z3,z883,z5,z6]),(0,[z8,z330,z3,z4,z5,z185]),(0,[z8,z2,z3,z4,z5,z454]),(0,[z8,z836,z2,z3,z4,z6]),(0,[z80,z738,z8,z2,z3,z6])],[(0,[z8,z2,z3,z4,z884,z6]),(0,[z76,z2,z77,z4,z5,z6]),(0,[z1,z3,z87,z21,z5,z6]),(0,[z8,z2,z3,z4,z5,z885]),(0,[z2,z3,z4,z5,z886,z6]),(0,[z8,z2,z3,z292,z195,z4]),(0,[z175,z2,z3,z5,z6,z18])],[(0,[z8,z2,z3,z887,z5,z6])]],
   [[(0,[z8,z2,z3,z606,z41,z6]),(0,[z2,z3,z4,z241,z5,z96]),(0,[z8,z100,z788,z4,z5,z6]),(0,[z8,z888,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z889]),(0,[z8,z2,z3,z4,z890,z6]),(0,[z8,z2,z3,z4,z5,z891]),(0,[z8,z2,z3,z4,z6,z892]),(0,[z893,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z894]),(0,[z8,z2,z3,z292,z4,z6]),(0,[z111,z8,z3,z4,z5,z54]),(0,[z8,z2,z895,z4,z5,z6]),(0,[z8,z2,z3,z4,z896,z6]),(0,[z8,z2,z89,z369,z5,z6]),(0,[z188,z8,z26,z3,z29,z6])],[(0,[z202,z43,z3,z538,z4,z6]),(0,[z8,z2,z3,z897,z5,z6]),(0,[z118,z2,z3,z731,z4,z6]),(0,[z898,z8,z2,z3,z4,z5]),(0,[z899,z2,z3,z4,z5,z6]),(0,[z8,z900,z3,z4,z5,z6]),(0,[z8,z2,z146,z4,z234,z94]),(1,[z738,z8,z2,z3,z6])],[(0,[z8,z2,z3,z901,z4,z6]),(0,[z8,z2,z3,z5,z758,z6]),(0,[z8,z2,z3,z107,z4,z509])]],
   [[(0,[z8,z2,z3,z4,z902,z6]),(0,[z8,z2,z3,z4,z903,z6]),(0,[z8,z3,z4,z5,z743,z6]),(0,[z8,z2,z3,z4,z5,z867])],[(0,[z8,z2,z3,z4,z5,z904]),(0,[z8,z2,z3,z4,z905,z6]),(0,[z8,z2,z3,z4,z5,z906]),(0,[z8,z2,z907,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z908]),(0,[z143,z2,z3,z4,z5,z721]),(0,[z8,z2,z146,z4,z5,z544]),(0,[z738,z8,z2,z3,z41,z6]),(0,[z8,z2,z3,z107,z4,z417])],[(0,[z8,z2,z3,z4,z909,z6]),(0,[z8,z2,z3,z4,z910,z6]),(0,[z8,z330,z228,z3,z4,z5])]],
   [[(0,[z8,z2,z3,z911,z4,z6]),(0,[z175,z2,z3,z4,z5,z6]),(0,[z303,z2,z3,z292,z4,z6]),(0,[z8,z2,z3,z912,z4,z6]),(0,[z8,z330,z3,z271,z4,z5]),(0,[z8,z2,z3,z121,z4,z454]),(0,[z135,z8,z2,z4,z5,z875]),(0,[z17,z175,z2,z3,z5,z18])],[(0,[z8,z2,z3,z4,z913,z6]),(0,[z914,z8,z2,z3,z4,z6]),(0,[z8,z3,z4,z915,z5,z6]),(0,[z8,z2,z3,z241,z133,z6]),(0,[z2,z3,z292,z352,z4,z6]),(0,[z111,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z292,z81,z6]),(0,[z916,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z917,z5,z6]),(0,[z2,z3,z918,z4,z5,z6]),(0,[z919,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z5,z867])],[(0,[z132,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z920]),(0,[z8,z3,z4,z87,z5,z6]),(0,[z2,z86,z707,z4,z5,z6]),(0,[z8,z2,z3,z4,z133,z6]),(0,[z143,z2,z3,z241,z5,z96]),(0,[z7,z352,z82,z4,z5,z6]),(0,[z8,z2,z3,z4,z921,z6]),(0,[z8,z2,z130,z72,z4,z357]),(1,[z8,z2,z4,z5,z875]),(0,[z922,z2,z3,z4,z5,z6]),(0,[z923,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z924,z5,z6]),(0,[z925,z2,z3,z4,z5,z6])],[(0,[z2,z3,z352,z4,z5,z6]),(0,[z8,z926,z2,z3,z5,z6]),(0,[z8,z2,z3,z4,z927,z6]),(0,[z8,z2,z3,z4,z141,z6]),(0,[z8,z2,z3,z4,z928,z6]),(0,[z8,z2,z3,z81,z195,z5]),(0,[z35,z8,z2,z165,z5,z6]),(0,[z176,z8,z3,z4,z53,z54]),(0,[z135,z8,z228,z4,z5,z136])],[(0,[z8,z2,z929,z4,z5,z6]),(0,[z202,z43,z3,z4,z381,z6]),(0,[z930,z8,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z931]),(0,[z932,z8,z2,z3,z4,z5])],[(0,[z8,z2,z3,z4,z933,z6]),(0,[z8,z3,z4,z5,z778,z6]),(0,[z8,z2,z3,z4,z5,z934])]],
   [[(0,[z8,z2,z3,z241,z5,z95]),(0,[z143,z2,z3,z187,z5,z96]),(0,[z8,z2,z3,z4,z935,z6]),(0,[z172,z8,z3,z5,z27,z6]),(0,[z8,z2,z936,z4,z5,z6])],[(0,[z8,z2,z3,z4,z937,z6]),(0,[z2,z3,z4,z21,z5,z142]),(0,[z8,z2,z3,z938,z4,z6]),(0,[z7,z8,z195,z82,z4,z5]),(0,[z8,z2,z788,z4,z5,z6]),(0,[z111,z8,z2,z3,z81,z5]),(0,[z8,z2,z3,z939,z4,z5]),(0,[z8,z2,z3,z4,z940,z6]),(0,[z8,z2,z89,z36,z5,z6]),(0,[z281,z80,z8,z2,z3,z6]),(0,[z8,z2,z941,z4,z5,z6]),(0,[z197,z17,z2,z3,z5,z18])],[(0,[z273,z2,z3,z21,z5,z6]),(0,[z8,z3,z4,z87,z792,z6]),(0,[z7,z303,z82,z4,z5,z6]),(0,[z8,z2,z146,z413,z4,z5])],[(0,[z8,z2,z3,z942,z5,z6]),(0,[z8,z2,z3,z4,z943,z6]),(0,[z216,z2,z3,z99,z4,z6]),(0,[z111,z8,z2,z3,z292,z4]),(0,[z944,z2,z3,z4,z5,z6]),(0,[z172,z8,z3,z5,z778,z6]),(0,[z945,z8,z2,z3,z4,z6]),(0,[z8,z2,z4,z5,z875,z136]),(0,[z8,z2,z146,z3,z4,z345])]],
   [[(0,[z85,z2,z86,z4,z5,z6]),(0,[z8,z3,z5,z778,z27,z6]),(0,[z8,z2,z3,z4,z946,z6]),(0,[z947,z2,z3,z4,z5,z6]),(0,[z190,z8,z2,z3,z4,z454])],[(0,[z8,z2,z3,z4,z948,z6]),(0,[z2,z3,z352,z195,z4,z5]),(0,[z8,z2,z3,z4,z949,z6]),(0,[z23,z8,z421,z3,z4,z6]),(0,[z8,z330,z3,z4,z5,z713]),(1,[z8,z2,z5,z758,z6])],[(0,[z8,z2,z3,z4,z950,z6]),(0,[z8,z2,z3,z951,z4,z6]),(0,[z0,z2,z3,z561,z5,z6]),(0,[z8,z2,z3,z187,z52,z6]),(0,[z23,z8,z3,z4,z145,z6]),(0,[z175,z2,z3,z4,z384,z6])],[(0,[z8,z2,z3,z4,z952,z6]),(0,[z8,z3,z953,z4,z5,z6]),(0,[z2,z3,z21,z5,z6,z142]),(0,[z8,z2,z3,z954,z5,z6]),(0,[z8,z100,z34,z4,z5,z6]),(0,[z8,z2,z3,z955,z5,z6]),(0,[z17,z8,z2,z3,z5,z867])]],
   [[(0,[z158,z2,z3,z4,z40,z6]),(0,[z8,z2,z3,z4,z956,z6]),(0,[z8,z2,z36,z5,z758,z6]),(0,[z8,z2,z146,z4,z5,z875]),(0,[z957,z8,z2,z3,z4,z6])],[(0,[z8,z958,z3,z4,z5,z6]),(0,[z273,z8,z2,z3,z5,z18]),(0,[z8,z2,z3,z4,z959,z6]),(0,[z8,z2,z3,z960,z5,z6]),(0,[z8,z2,z3,z961,z5,z6]),(0,[z8,z2,z3,z962,z4,z6]),(0,[z190,z8,z2,z4,z763,z6]),(0,[z197,z2,z3,z285,z4,z6])],[(0,[z303,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z963,z4,z6])],[(0,[z7,z8,z82,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z964]),(0,[z8,z2,z130,z591,z4,z6])]],
   [[(0,[z8,z2,z3,z4,z214,z6]),(0,[z8,z2,z3,z4,z5,z965]),(0,[z8,z2,z3,z187,z5,z6]),(0,[z75,z8,z2,z3,z195,z5]),(0,[z8,z2,z3,z966,z4,z6]),(0,[z8,z330,z3,z4,z5,z320]),(0,[z8,z2,z146,z4,z5,z94]),(0,[z8,z2,z3,z107,z4,z746])],[(0,[z8,z2,z3,z967,z4,z5]),(0,[z8,z2,z3,z4,z5,z968]),(0,[z2,z3,z241,z5,z6,z96])],[(0,[z1,z2,z3,z21,z5,z260]),(0,[z419,z8,z2,z3,z5,z18]),(0,[z363,z2,z3,z4,z40,z6]),(0,[z8,z2,z3,z121,z4,z6])],[(0,[z8,z2,z3,z969,z5,z6]),(0,[z8,z2,z3,z4,z970,z6]),(0,[z8,z2,z3,z121,z4,z98]),(0,[z738,z8,z2,z3,z10,z6])]],
   [[(0,[z971,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z6,z746])],[(0,[z972,z8,z2,z3,z4,z5]),(0,[z8,z28,z3,z4,z5,z6]),(0,[z8,z2,z3,z195,z4,z5]),(0,[z2,z3,z4,z5,z6,z973]),(0,[z8,z2,z3,z4,z384,z6])],[(0,[z8,z2,z974,z4,z5,z6]),(0,[z132,z1,z3,z21,z5,z6]),(0,[z975,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z976]),(0,[z8,z2,z3,z4,z977,z6]),(0,[z8,z2,z3,z978,z4,z6])],[]],
   [[(0,[z8,z2,z3,z979,z5,z6]),(0,[z8,z2,z3,z4,z5,z980]),(0,[z0,z2,z3,z842,z5,z6]),(0,[z8,z788,z82,z4,z5,z6]),(0,[z8,z9,z788,z4,z5,z6]),(1,[z8,z3,z5,z778,z6])],[(0,[z8,z2,z3,z4,z5,z981]),(0,[z253,z2,z3,z4,z5,z721]),(0,[z8,z100,z9,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z982])],[(0,[z8,z2,z3,z4,z381,z6]),(0,[z8,z2,z3,z4,z983,z6]),(0,[z8,z2,z3,z4,z6,z984]),(0,[z8,z2,z3,z985,z4,z6]),(0,[z237,z8,z2,z3,z195,z4]),(0,[z8,z2,z3,z15,z4,z6])],[(0,[z75,z237,z8,z2,z3,z6]),(0,[z8,z2,z3,z4,z5,z986]),(0,[z8,z2,z146,z121,z4,z94]),(0,[z8,z2,z3,z5,z867,z18])]],
   [[(0,[z39,z191,z3,z4,z5,z6]),(0,[z23,z8,z3,z4,z256,z6]),(1,[z8,z3,z4,z743,z6]),(0,[z8,z3,z4,z5,z185,z713]),(0,[z8,z2,z3,z4,z763,z6]),(0,[z8,z2,z3,z4,z41,z454])],[(0,[z8,z2,z3,z4,z987,z6]),(0,[z8,z2,z3,z4,z988,z6]),(0,[z237,z8,z2,z3,z4,z6]),(0,[z617,z8,z82,z4,z5,z6]),(0,[z8,z26,z3,z29,z245,z6])],[(0,[z8,z24,z3,z4,z200,z6]),(0,[z17,z8,z2,z3,z5,z18])],[(0,[z8,z2,z3,z989,z5,z6]),(0,[z8,z2,z3,z4,z6,z990]),(0,[z8,z2,z4,z5,z763,z6]),(0,[z568,z8,z2,z4,z64,z6]),(0,[z8,z2,z3,z991,z4,z6]),(0,[z163,z8,z2,z3,z4,z98])]],
   [[(0,[z143,z2,z3,z52,z4,z96]),(0,[z8,z24,z3,z4,z6,z517]),(0,[z176,z166,z8,z3,z4,z54]),(0,[z8,z2,z3,z992,z4,z6]),(0,[z135,z8,z28,z4,z5,z136])],[(0,[z8,z2,z3,z993,z5,z6]),(0,[z303,z237,z2,z3,z4,z6]),(0,[z176,z8,z228,z3,z4,z5]),(0,[z8,z2,z3,z4,z994,z6]),(0,[z8,z2,z269,z3,z4,z98])],[(0,[z8,z2,z3,z4,z995,z6]),(0,[z8,z2,z3,z4,z5,z996]),(0,[z8,z2,z283,z72,z4,z6]),(0,[z997,z8,z2,z3,z4,z6]),(0,[z135,z8,z2,z607,z4,z5]),(0,[z8,z2,z3,z4,z6,z998])],[(0,[z8,z2,z3,z999,z4,z6]),(0,[z8,z2,z4,z5,z94,z875])]],
   [[(0,[z8,z2,z3,z1000,z4,z6]),(0,[z80,z8,z2,z3,z4,z454]),(0,[z8,z2,z3,z4,z1001,z6])],[(0,[z76,z2,z707,z4,z5,z6]),(0,[z237,z8,z2,z3,z81,z6]),(0,[z1002,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z357])],[(0,[z8,z2,z3,z5,z6,z1003]),(0,[z8,z2,z3,z1004,z5,z6]),(0,[z8,z2,z3,z4,z1005,z6]),(0,[z1006,z8,z2,z3,z4,z5]),(0,[z1007,z2,z3,z4,z5,z6]),(0,[z8,z1008,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z6,z1009]),(0,[z8,z1010,z3,z4,z5,z6])]],
   [[(0,[z8,z1011,z3,z4,z5,z6]),(0,[z2,z3,z842,z4,z5,z6]),(0,[z8,z2,z3,z731,z4,z6])],[(0,[z76,z2,z77,z4,z141,z6]),(0,[z8,z2,z3,z407,z5,z68]),(0,[z7,z8,z81,z82,z5,z6]),(0,[z8,z3,z788,z4,z5,z6]),(0,[z8,z2,z3,z1012,z4,z6])],[],[(0,[z8,z2,z3,z4,z5,z1013]),(0,[z8,z2,z3,z52,z241,z6]),(1,[z2,z3,z4,z5,z721]),(0,[z2,z3,z4,z5,z721,z96]),(0,[z8,z2,z3,z1014,z4,z6]),(0,[z424,z8,z2,z3,z4,z98])]],
   [[(0,[z8,z2,z3,z4,z1015,z6]),(0,[z1,z2,z3,z842,z5,z6]),(0,[z111,z75,z8,z2,z3,z5]),(0,[z8,z2,z3,z4,z5,z1016]),(0,[z8,z2,z3,z4,z1017,z6]),(1,[z175,z2,z3,z5,z18]),(0,[z175,z2,z3,z4,z5,z68]),(0,[z17,z8,z2,z3,z384,z18])],[(0,[z520,z2,z3,z4,z5,z96]),(0,[z8,z2,z3,z4,z1018,z6]),(0,[z8,z2,z3,z5,z6,z867])],[(0,[z787,z8,z2,z3,z4,z6]),(0,[z1019,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z147,z468]),(1,[z8,z2,z4,z763,z6]),(0,[z8,z2,z3,z4,z1020,z6]),(0,[z17,z8,z2,z3,z285,z18])],[(0,[z8,z2,z3,z4,z1021,z6]),(0,[z8,z2,z3,z4,z1022,z6]),(0,[z2,z3,z138,z842,z5,z6]),(0,[z8,z26,z3,z29,z5,z6]),(0,[z176,z8,z3,z4,z5,z713]),(0,[z8,z2,z3,z1023,z4,z6]),(0,[z281,z738,z8,z2,z3,z6])]],
   [[(0,[z8,z2,z3,z157,z4,z6]),(0,[z8,z2,z3,z4,z40,z454]),(0,[z329,z2,z3,z99,z4,z6]),(1,[z2,z3,z241,z5,z96]),(0,[z8,z2,z3,z81,z5,z6]),(0,[z135,z8,z2,z4,z5,z398]),(0,[z8,z2,z3,z51,z5,z867])],[(0,[z1024,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z157,z4,z260]),(0,[z1025,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z1026,z6]),(0,[z303,z75,z2,z3,z5,z6]),(0,[z8,z26,z3,z5,z778,z6]),(0,[z190,z8,z2,z447,z4,z6]),(0,[z23,z8,z483,z3,z4,z6])],[(0,[z8,z2,z3,z4,z1027,z6]),(0,[z8,z2,z3,z1028,z4,z6]),(0,[z8,z2,z3,z4,z5,z1029]),(0,[z1030,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z5,z6,z1031]),(0,[z197,z2,z3,z4,z384,z6])],[(0,[z8,z2,z3,z1032,z5,z6]),(0,[z2,z3,z842,z21,z5,z6]),(0,[z419,z2,z3,z4,z5,z96]),(0,[z8,z2,z1033,z4,z5,z6]),(0,[z426,z2,z3,z138,z5,z6]),(0,[z8,z2,z3,z4,z5,z721]),(0,[z1034,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1035])]],
   [[(0,[z8,z2,z3,z1036,z5,z6]),(0,[z8,z2,z3,z1037,z5,z6]),(0,[z8,z2,z3,z4,z5,z1038]),(0,[z1039,z8,z2,z3,z4,z6]),(0,[z8,z2,z4,z5,z6,z875]),(0,[z175,z2,z3,z51,z5,z6]),(0,[z8,z175,z2,z3,z5,z18])],[(0,[z8,z2,z3,z4,z5,z1040]),(0,[z8,z2,z3,z4,z1041,z6]),(0,[z237,z2,z3,z352,z4,z6]),(0,[z23,z8,z418,z3,z4,z6]),(0,[z8,z3,z4,z5,z713,z54]),(0,[z190,z8,z2,z4,z64,z6]),(0,[z8,z2,z3,z1042,z4,z6])],[(0,[z39,z755,z3,z4,z5,z6]),(0,[z143,z2,z3,z4,z133,z96]),(0,[z8,z2,z1043,z4,z5,z6])],[(0,[z7,z237,z8,z82,z4,z6]),(0,[z303,z2,z3,z81,z5,z6]),(0,[z111,z303,z2,z3,z4,z5]),(0,[z8,z2,z89,z5,z758,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 560) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 560).take 458) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1018)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [560, 458] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 93).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 93).take 35).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 128)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [93, 35] = true :=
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

end PEqualNP.Outside.L_meta_87381

theorem PEqualNP.Outside.L_meta_87381 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372928 * 2 ^ 32 + 4008241152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372928 * 2 ^ 32 + 4008241152) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87381.solve