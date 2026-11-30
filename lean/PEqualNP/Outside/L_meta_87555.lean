import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87555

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
  Nat.testBit (3941132480 * 2 ^ 32 + 3936921600) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x40c361be006b6b68#64 ++ 0x02061b0df0035b5b#64 ++ 0xe7c7e3fe03ffffeb#64 ++ 0xff3e3f1ff01fffff#64 : BitVec 256),
   (0x8a18ac56dd18b8a4#64 ++ 0x0450c562b6e8c5c5#64 ++ 0xfa38fc7ffd18f8fd#64 ++ 0x1fd1c7e3ffe8c7c7#64 : BitVec 256),
   (0x342d168b6e1d1d02#64 ++ 0x09a168b45b70e8e8#64 ++ 0xfc3f1f8ffe1f1f1e#64 ++ 0x6fe1f8fc7ff0f8f8#64 : BitVec 256),
   (0x3f401f6037a016c1#64 ++ 0x21fa00fb01bd00b6#64 ++ 0x7fc01ff03fe01fef#64 ++ 0xbbfe00ff81ff00ff#64 : BitVec 256),
   (0x9fbec0003bd6c000#64 ++ 0x9cfdf60001deb600#64 ++ 0xbfffe0003fffe00f#64 ++ 0xcdffff0001ffff00#64 : BitVec 256),
   (0x5ff7fbfd80000000#64 ++ 0x72ffbfdfec000000#64 ++ 0xdfffffffc0000010#64 ++ 0x0efffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 12]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z1 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z2 : W := mkw 0x40c361bc00000000 0x02061b0de0000000 0xc7c7e3fe00000000 0x0e3e3f1ff0000000

def z3 : W := mkw 0x40c361be006b6b68 0x02061b0df0035b5b 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z4 : W := mkw 0x5ff7fbff806b6b68 0x72ffbfdffc035b5b 0xffffffffc3fffffb 0xfffffffffe1fffff

def z5 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z6 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z7 : W := mkw 0x5ff6fb7580000000 0x72ffb7dbac000000 0x1bf8fc71c0000010 0x00dfc7e38e000000

def z8 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0xdfffffffc0000010 0x0efffffffe000000

def z9 : W := mkw 0x1425128900000000 0x00a1289448000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z10 : W := mkw 0x9fbfd2893bd6c000 0x9cfdfe9449deb600 0xffffff8fffffe01f 0xcffffffc7fffff00

def z11 : W := mkw 0x200804026e1d1d02 0x090040201370e8e8 0x200000003e1f1f0e 0x6100000001f0f8f8

def z12 : W := mkw 0x7ff7fffdb7a016c1 0x73ffbfffedbd00b6 0xffffffffffe01fff 0xbfffffffffff00ff

def z13 : W := mkw 0x2000040037a016c1 0x0100002001bd00b6 0x200000003fe01fef 0xb100000001ff00ff

def z14 : W := mkw 0x60c365be37eb7fe9 0x03061b2df1bf5bff 0xe7c7e3fe3fffffef 0xff3e3f1ff1ffffff

def z15 : W := mkw 0x9f18ac56ff98b8a4 0x04f8c562b7fcc5c5 0xfff8fc7ffff8f8ff 0x9fffc7e3ffffc7c7

def z16 : W := mkw 0xcadbedfedd7bfbec 0x0656df6ff6ebdfdf 0xffffffffffffffff 0xffffffffffffffff

def z17 : W := mkw 0x0082400000424000 0x0004120000021200 0xa7c7e00003ffe00b 0xcd3e3f00001fff00

def z18 : W := mkw 0x5ff7fbfd80424000 0x72ffbfdfec021200 0xffffffffc3ffe01b 0xcffffffffe1fff00

def z19 : W := mkw 0x00826016004a6820 0x00041300b0025341 0xe7c7e07e03fff8eb 0xdf3e3f03f01fffc7

def z20 : W := mkw 0x1fb6e85480000000 0x10fdb742a4000000 0xdffffc7fc0000010 0x0effffe3fe000000

def z21 : W := mkw 0x9fbeec56ffdef8a4 0x9cfdf762b7fef7c5 0xfffffc7ffffff8ff 0xdfffffe3ffffffc7

def z22 : W := mkw 0x0040012000200240 0x0002000900010012 0x67c003f003e01feb 0xbb3e001f801f00ff

def z23 : W := mkw 0x3400160026001400 0x01a000b0013000a0 0x7c001f803e001f0e 0x2be000fc01f000f8

def z24 : W := mkw 0x0001008a00090900 0x0000080450004848 0xe407038e021f1f0a 0x6f20381c7010f8f8

def z25 : W := mkw 0x000804024c181800 0x000040201260c0c0 0xf8381c0ffc18181c 0x0fc1c0e07fe0c0c0

def z26 : W := mkw 0x0a000c4015001080 0x0050006200a80084 0x7a001c703d0018ed 0x1bd000e381e800c7

def z27 : W := mkw 0x4bd2e97480000000 0x725e974ba4000000 0xdbf8fc7fc0000010 0x0edfc7e3fe000000

def z28 : W := mkw 0x4083609e004b6928 0x02041b04f0025b49 0x8007e00e001fe000 0x44003f007000ff00

def z29 : W := mkw 0x7fc37ffe37eb7fe9 0x23fe1bfff1bf5bff 0xffc7fffe3fffffef 0xfffe3ffff1ffffff

def z30 : W := mkw 0x9ffedb603bd6c000 0xbcfff6db01deb600 0xfffffff03fffe00f 0xcfffffff81ffff00

def z31 : W := mkw 0x342c16002e141400 0x09a160b00170a0a0 0xfc3f1f803e1f1f0e 0x6fe1f8fc01f0f8f8

def z32 : W := mkw 0x0a18ac56cc181800 0x0050c562b660c0c0 0xfa38fc7ffc18181c 0x0fd1c7e3ffe0c0c0

def z33 : W := mkw 0xaa18ac56ff1dbda6 0x0d50c562b7f8eded 0xfa38fc7fff1fffff 0x7fd1c7e3fff8ffff

def z34 : W := mkw 0x3425128922050502 0x09a1289449102828 0x0407038002070702 0x6020381c00103838

def z35 : W := mkw 0x0a10a85480000000 0x00508542a4000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z36 : W := mkw 0x40412dfec4293bec 0x0202096ff62149df 0x40001fffc0001ff0 0x320000fffe0000ff

def z37 : W := mkw 0x1f40012033a00240 0x00fa0009019d0012 0x7fc003f03fe01fef 0xbbfe001f81ff00ff

def z38 : W := mkw 0x9f3c9e41dd109084 0x74f9e4f20ee88484 0x18381c01fc000014 0x00c1c0e00fe00000

def z39 : W := mkw 0x40c341a800634348 0x02061a0d40031a1a 0xa7c7e38003ffe70b 0xed3e3f1c001fff38

def z40 : W := mkw 0x3f6d1feb7fbd1fc3 0x29fb68ff5bfde8fe 0xffff1fffffff1fff 0xfffff8fffffff8ff

def z41 : W := mkw 0x5ff7fbff804b6928 0x72ffbfdffc025b49 0xdfffffffc01fe010 0x4efffffffe00ff00

def z42 : W := mkw 0x800804025d18b8a4 0x0400402012e8c5c5 0x200000003d18f8ed 0x1100000001e8c7c7

def z43 : W := mkw 0x142d008a2a1d0900 0x08a168045150e848 0xfc3f038e3e1f1f0e 0x6fe1f81c71f0f8f8

def z44 : W := mkw 0x142d168b4c181800 0x00a168b45a60c0c0 0xfc3f1f8ffc18181c 0x0fe1f8fc7fe0c0c0

def z45 : W := mkw 0x8a3dacdfdd1db9a6 0x0c51ed66fee8edcd 0xfa3ffc7ffd1ff8fd 0x5fd1ffe3ffe8ffc7

def z46 : W := mkw 0x142c00002a140000 0x08a160000150a000 0xbc3f00003e1f000e 0x4de1f80001f0f800

def z47 : W := mkw 0x3f001e4037801481 0x21f800f201bc00a4 0x18001c003c000004 0x00c000e001e00000

def z48 : W := mkw 0x4bd2e97491a002c1 0x725e974ba48d0016 0x03c0e07001e000e1 0x901e0703800f0007

def z49 : W := mkw 0x40b7e09d80000000 0x5205bf04ec000000 0x803fe00fc0000010 0x0401ff007e000000

def z50 : W := mkw 0x1f349a4180000000 0x70f9a4d20c000000 0x18381c01c0000010 0x00c1c0e00e000000

def z51 : W := mkw 0x40413bfd80000000 0x620209dfec000000 0x40001fffc0000010 0x020000fffe000000

def z52 : W := mkw 0x40c341aa006b6b68 0x02061a0d50035b5b 0x25c7038003ffffeb 0xf12e381c001fffff

def z53 : W := mkw 0x00002c56c40838a4 0x00000162b62041c5 0x40001c7fc00018f0 0x120000e3fe0000c7

def z54 : W := mkw 0x15a6400022c64000 0x98ad320001163200 0x05c7000002e70002 0xc02e380000173800

def z55 : W := mkw 0x3f411fea37a91fc1 0x21fa08ff51bd48fe 0xffc71ffe3fff1fef 0xfffe38fff1fff8ff

def z56 : W := mkw 0x1400120000000000 0x00a0009000000000 0x5c001f8000000000 0x0ae000fc00000000

def z57 : W := mkw 0x55e753a900000000 0x72af3a9d48000000 0xddff1f8fc0000010 0x0eeff8fc7e000000

def z58 : W := mkw 0xcadbedfedd18b8a4 0x0656df6ff6e8c5c5 0xfffffffffd18f8fd 0x1fffffffffe8c7c7

def z59 : W := mkw 0x74ef57ab6e7f5f4a 0x0ba77abd5b73fafa 0xfdff1f8ffeff1f1e 0xefeff8fc7ff7f8f8

def z60 : W := mkw 0x40af609f485f692a 0x0a057b04fa42fb49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z61 : W := mkw 0x1fbec0002a140000 0x18fdf6000150a000 0xbfffe0003e1f000e 0x4dffff0001f0f800

def z62 : W := mkw 0x00000002006b6b68 0x0000000010035b5b 0x2000000003ffffeb 0xf1000000001fffff

def z63 : W := mkw 0x0009048a4c191900 0x000048245260c8c8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z64 : W := mkw 0x40413fffc40838a4 0x620209fffe2041c5 0x40001fffc00018f0 0x120000fffe0000c7

def z65 : W := mkw 0x80bec0000856c000 0x9c05f6000042b600 0x803fe000001fe000 0x4401ff000000ff00

def z66 : W := mkw 0x9fbee016fbdee824 0x9cfdf700b7def741 0xbfffe00fffffe01f 0xcdffff007fffff00

def z67 : W := mkw 0x0000040004001000 0x0000002000200080 0x78001c003c00180c 0x0bc000e001e000c0

def z68 : W := mkw 0x604137bf44293f6a 0x030209bdfa2149fb 0x40001fffc0001ff0 0x320000fffe0000ff

def z69 : W := mkw 0x0001128900000000 0x0000089448000000 0x40001f8fc0000010 0x020000fc7e000000

def z70 : W := mkw 0x9fbec00019108000 0x14fdf60000c88400 0xbfffe0003d18e00d 0x0dffff0001e8c700

def z71 : W := mkw 0xc0bfe09d8856c000 0xde05ff04ec42b600 0x803fe00fc01fe010 0x4401ff007e00ff00

def z72 : W := mkw 0x00824002006b6b68 0x0004120010035b5b 0xa7c7e00003ffffeb 0xfd3e3f00001fffff

def z73 : W := mkw 0x342d3edfee1d3da6 0x09a169f6ff70e9ed 0xfc3f1ffffe1f1ffe 0x7fe1f8fffff0f8ff

def z74 : W := mkw 0x4ac36dfe156b7be8 0x02561b6ff0ab5bdf 0xffc7fffe3fffffef 0xfffe3ffff1ffffff

def z75 : W := mkw 0x1f00000033800000 0x00f80000019c0000 0x3fc000003fe0000f 0x89fe000001ff0000

def z76 : W := mkw 0x8a188c401d109080 0x0450c46200e88484 0xfa38fc703d18f8ed 0x1fd1c7e381e8c7c7

def z77 : W := mkw 0x9f3c80003b948000 0x9cf9e40001dca400 0x183800003c000004 0x00c1c00001e00000

def z78 : W := mkw 0x8a18800019108000 0x0450c40000c88400 0xba38e0003d18e00d 0x0dd1c70001e8c700

def z79 : W := mkw 0x004101aa00290b40 0x0002080d5001485a 0xe7c703fe03ff1feb 0xff3e381ff01ff8ff

def z80 : W := mkw 0x5fd2fb7480000000 0x72fe97dba4000000 0x5fc0fff000000000 0x0afe07ff80000000

def z81 : W := mkw 0xbe3cbe57ff1cbca6 0x0df1e5f2bff8e5e5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z82 : W := mkw 0x4bd2e97480000000 0x725e974ba4000000 0x03c0e07000000000 0x001e070380000000

def z83 : W := mkw 0x3540132022a00641 0x21aa009901150032 0x05c0038002e00702 0xa02e001c00170038

def z84 : W := mkw 0x4ab7e8dd80000000 0x5255bf46ec000000 0xda3ffc7fc0000010 0x0ed1ffe3fe000000

def z85 : W := mkw 0x404121be00292b68 0x0202090df001495b 0x400003fe00001fe0 0x3200001ff00000ff

def z86 : W := mkw 0x002d008b481d0902 0x080168045a40e848 0x803f000fc01f0010 0x4401f8007e00f800

def z87 : W := mkw 0x9ffec9603bf6c2c1 0xbcfff64b01dfb616 0xbfffe0703fffe0ef 0xddffff0381ffff07

def z88 : W := mkw 0x342c16016e141402 0x09a160b00b70a0a0 0x18381c01fc000014 0x00c1c0e00fe00000

def z89 : W := mkw 0x74ef77bf6e7f7f6a 0x0ba77bbdfb73fbfb 0xffffffffffffffff 0xffffffffffffffff

def z90 : W := mkw 0x1f00000033800000 0x00f80000019c0000 0x180000003c000004 0x00c0000001e00000

def z91 : W := mkw 0x1fb6c00000000000 0x10fdb60000000000 0x9fffe00000000000 0x0cffff0000000000

def z92 : W := mkw 0x7fffffffffbd1fc3 0x7bfffffffffde8fe 0xffffffffffff1fff 0xfffffffffffff8ff

def z93 : W := mkw 0x7ff7fbfda2050502 0x7bffbfdfed102828 0xdfffffffc2070712 0x6efffffffe103838

def z94 : W := mkw 0xbf50bf74b7a0b6e5 0x25fa85fba5bd05b7 0x7fc0fff03fe0ffef 0xbbfe07ff81ff07ff

def z95 : W := mkw 0xaa18ac56ffb8bee5 0x0550c562b7fdc5f7 0xfa38fc7ffff8ffff 0xbfd1c7e3ffffc7ff

def z96 : W := mkw 0x2001168b44091d02 0x010008b45a2048e8 0xe4071f8fc21f1f1a 0x6f2038fc7e10f8f8

def z97 : W := mkw 0xca59bfffdd18b8a4 0x6652cdfffee8c5c5 0xfa38fffffd18f8fd 0x1fd1c7ffffe8c7c7

def z98 : W := mkw 0x3f481f627fbd1fc3 0x29fa40fb13fde8fe 0x7fc01ff03fff1fef 0xfbfe00ff81fff8ff

def z99 : W := mkw 0x000800002a140000 0x080040000150a000 0x200000003e1f000e 0x4100000001f0f800

def z100 : W := mkw 0x8a18800019108000 0x0450c40000c88400 0x183800003c000004 0x00c1c00001e00000

def z101 : W := mkw 0xc0bfe09e085fe928 0x9e05ff04f042ff49 0x803fe00e001fe000 0x4401ff007000ff00

def z102 : W := mkw 0xdfffe1be3bffeb68 0x9effff0df1dfff5b 0xffffe3fe3fffffef 0xffffff1ff1ffffff

def z103 : W := mkw 0x800800003bd6c000 0x8c00400001deb600 0x200000003fffe00f 0xc100000001ffff00

def z104 : W := mkw 0x0000201600082820 0x00000100b0004141 0xe200e07e0118f8e9 0x1f100703f008c7c7

def z105 : W := mkw 0xdffffbfdbbd6c000 0xfeffffdfeddeb600 0xffffffffffffe01f 0xcfffffffffffff00

def z106 : W := mkw 0x9fbee0163bdee820 0x9cfdf700b1def741 0xffffe07e3ffff8ef 0xdfffff03f1ffffc7

def z107 : W := mkw 0x800804025d18b8a4 0x0400402012e8c5c5 0xf8381c0ffd18f8fd 0x1fc1c0e07fe8c7c7

def z108 : W := mkw 0x1e35badd80000000 0x00f1add6ec000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z109 : W := mkw 0xa00804027fdfdd02 0x8d00402013fefee8 0x200000003fffff0f 0xe100000001fffff8

def z110 : W := mkw 0x8a080c425d18b8a4 0x0450406212e8c5c5 0x7a001c703d18f8ed 0x1bd000e381e8c7c7

def z111 : W := mkw 0x8018a016c818a824 0x0400c500b640c541 0x8038e00fc018e010 0x0401c7007e00c700

def z112 : W := mkw 0xbffedf603ff6d6c1 0xbdfff6fb01ffb6b6 0xfffffff03fffffef 0xffffffff81ffffff

def z113 : W := mkw 0x0082400000424000 0x0004120000021200 0x03c0e00001e0e001 0x801e0700000f0700

def z114 : W := mkw 0x8a10800011008000 0x0450840000880400 0x0200e0000100e001 0x0010070000080700

def z115 : W := mkw 0x1f00000000000000 0x00f8000000000000 0x1fc0000000000000 0x08fe000000000000

def z116 : W := mkw 0x0000000200082820 0x0000000010004141 0x200000000118f8e9 0x110000000008c7c7

def z117 : W := mkw 0x0001008a00090900 0x0000080450004848 0x8007000e001f0000 0x440038007000f800

def z118 : W := mkw 0x3f3c9e41ee141402 0x79f9e4f20f70a0a0 0x18381c01fc000014 0x00c1c0e00fe00000

def z119 : W := mkw 0x20403f76c4283ee5 0x210201fbb62141f7 0x40001fffc0001ff0 0x320000fffe0000ff

def z120 : W := mkw 0x40c2613400626268 0x02061309a0031313 0x03c0e07001e0e0e1 0x901e0703800f0707

def z121 : W := mkw 0x000824164c183820 0x00004120b260c1c1 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z122 : W := mkw 0x9f3c80003bd6c000 0x9cf9e40001deb600 0x383800003fffe00f 0xc1c1c00001ffff00

def z123 : W := mkw 0x80188000c8108004 0x0400c40006408400 0x00380001c0000010 0x0001c0000e000000

def z124 : W := mkw 0x0a400d60152012c0 0x0052006b00a90096 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z125 : W := mkw 0xdfffffffffdef8a4 0xfefffffffffef7c5 0xfffffffffffff8ff 0xdfffffffffffffc7

def z126 : W := mkw 0x7ff7ffffc4091d02 0x73ffbffffe2048e8 0xdfffffffc0001f10 0x2efffffffe0000f8

def z127 : W := mkw 0x8a58ad76dd38bae4 0x0452c56bb6e9c5d7 0xfff8fffffff8ffff 0xbfffc7ffffffc7ff

def z128 : W := mkw 0x342d168b7fbd1fc3 0x09a168b45bfde8fe 0xfc3f1f8fffff1fff 0xffe1f8fc7ffff8ff

def z129 : W := mkw 0x0082400000424000 0x0004120000021200 0x05c7000002e70002 0xc02e380000173800

def z130 : W := mkw 0x55e741a822e74348 0x9aaf3a0d41173a1a 0x05c7038002e70702 0xe02e381c00173838

def z131 : W := mkw 0x40c2613400626268 0x02061309a0031313 0xa7c7e07003ffe0eb 0xdd3e3f03801fff07

def z132 : W := mkw 0xbf18be56ff98bca5 0x25f8c5f2b7fcc5e5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z133 : W := mkw 0x800804025d7bfbec 0x0400402012ebdfdf 0x200000003fffffef 0xf100000001ffffff

def z134 : W := mkw 0x800804005d109084 0x0400402002e88484 0x000000003c000004 0x0000000001e00000

def z135 : W := mkw 0x1fb7d28900000000 0x10fdbe9448000000 0xdfffff8fc0000010 0x0efffffc7e000000

def z136 : W := mkw 0x0a002c56d50838a4 0x00500162b6a841c5 0x7a001c7ffd0018fd 0x1bd000e3ffe800c7

def z137 : W := mkw 0x0a10800000000000 0x0050840000000000 0x9a38e00000000000 0x0cd1c70000000000

def z138 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0x9838fc0ffc18e014 0x04c1c7e07fe0c700

def z139 : W := mkw 0xdffffbffbbffeb68 0xfeffffdffddfff5b 0xffffffffffffffff 0xffffffffffffffff

def z140 : W := mkw 0x2a000c4037a016c1 0x0150006201bd00b6 0x7a001c703fe01fef 0xbbd000e381ff00ff

def z141 : W := mkw 0x000804024c181800 0x000040201260c0c0 0x200000003c18180c 0x0100000001e0c0c0

def z142 : W := mkw 0xdfbfe09e3bdfe928 0x9efdff04f1deff49 0xbfffe00e3fffe00f 0xcdffff0071ffff00

def z143 : W := mkw 0xc09be09ec85be92c 0x0604df04f642df49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z144 : W := mkw 0x9fbee854bbd6c000 0x9cfdf742a5deb600 0xfffffc7fffffe01f 0xcfffffe3ffffff00

def z145 : W := mkw 0x4083609e004b6928 0x02041b04f0025b49 0xe407e38e021fff0a 0x6f203f1c7010fff8

def z146 : W := mkw 0x8a10a8569108a8a4 0x04508542b4884545 0xe200e07e0118f8e9 0x1f100703f008c7c7

def z147 : W := mkw 0xa00804003ff6d6c1 0x8d00402001ffb6b6 0x200000003fffffef 0xf100000001ffffff

def z148 : W := mkw 0x7fc35fe837e357c9 0x23fe1aff41bf1abe 0x7fc71ff03fe71fef 0xfbfe38ff81ff38ff

def z149 : W := mkw 0x40c361bc00626268 0x02061b0de0031313 0xc7c7e3fe01e0e0e1 0x9e3e3f1ff00f0707

def z150 : W := mkw 0xffffffffffdfdd02 0xfffffffffffefee8 0xffffffffffffff1f 0xeffffffffffffff8

def z151 : W := mkw 0x0a000c4015001080 0x0050006200a80084 0x18001c003c000004 0x00c000e001e00000

def z152 : W := mkw 0x20401f6037a016c1 0x210200fb01bd00b6 0x60001ff03fe01fef 0xb30000ff81ff00ff

def z153 : W := mkw 0xcadbe1be197beb68 0x0656df0df0cbdf5b 0xffffe3fe3fffffef 0xffffff1ff1ffffff

def z154 : W := mkw 0x2000040237eb7fe9 0x0100002011bf5bff 0x200000003fffffef 0xf100000001ffffff

def z155 : W := mkw 0x7fe75fe937a016c1 0x73ff3aff49bd00b6 0x7fc71ff03fe01fef 0xbbfe38ff81ff00ff

def z156 : W := mkw 0x8a10a8549100a0a4 0x04508542a4880505 0xda38fc7fc100e0f1 0x1ed1c7e3fe080707

def z157 : W := mkw 0xbfbfd68b7fdfdd02 0x9dfdfeb45bfefee8 0xffffff8fffffff1f 0xeffffffc7ffffff8

def z158 : W := mkw 0x1f401b6000000000 0x20fa00db00000000 0x5fc01ff000000000 0x0afe00ff80000000

def z159 : W := mkw 0x342d16896e151502 0x09a168b44b70a8a8 0x1c3f1f81fe070716 0x60e1f8fc0ff03838

def z160 : W := mkw 0x1f34ba5580000000 0x70f9a5d2ac000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z161 : W := mkw 0xdffffffddd109084 0x76ffffffeee88484 0xdffffffffc000014 0x0effffffffe00000

def z162 : W := mkw 0x40bfe09fc81d0902 0x5a05ff04fe40e848 0x803fe00fc01f0010 0x4401ff007e00f800

def z163 : W := mkw 0x4bc2697411e262e9 0x225e134ba08f1317 0x03c0e07001e0e0e1 0x901e0703800f0707

def z164 : W := mkw 0x55e77bfd80000000 0x72af3bdfec000000 0x45c71fffc0000010 0x022e38fffe000000

def z165 : W := mkw 0x356513a922a50743 0x29ab289d4915283a 0x05c7038002e70702 0xe02e381c00173838

def z166 : W := mkw 0x0b40096011a002c1 0x205a004b008d0016 0x03c0007001e000e1 0x901e0003800f0007

def z167 : W := mkw 0x2001168b44091d02 0x010008b45a2048e8 0x40001f8fc0001f10 0x220000fc7e0000f8

def z168 : W := mkw 0x95bec0002ad6c000 0x9cadf6000156b600 0x85ffe00002ffe002 0xc42fff000017ff00

def z169 : W := mkw 0xbf58bf76ffb8bee5 0x25fac5fbb7fdc5f7 0xfff8fffffff8ffff 0xbfffc7ffffffc7ff

def z170 : W := mkw 0x60c37ffe046b7fe9 0x23061bfff0235bff 0xe7c7fffe03ffffeb 0xff3e3ffff01fffff

def z171 : W := mkw 0x5ff7fbfda2c64000 0xfaffbfdfed163200 0xdfffffffc2e70012 0xcefffffffe173800

def z172 : W := mkw 0xfeffffffff7fffee 0x0ff7fffffffbffff 0xffffffffffffffff 0xffffffffffffffff

def z173 : W := mkw 0x3424120122040402 0x09a1209009102020 0x0000000000000000 0x0000000000000000

def z174 : W := mkw 0x1f359ac980000000 0x70f9acd64c000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z175 : W := mkw 0x5ff7fbfd80200240 0x72ffbfdfec010012 0xffffffffc3e01ffb 0xbffffffffe1f00ff

def z176 : W := mkw 0x3f6c1f617fb416c3 0x29fb60fb0bfda0b6 0x7ff81ff1ffe01fff 0xbbffc0ff8fff00ff

def z177 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z178 : W := mkw 0x1424000000000000 0x00a1200000000000 0x9c3f000000000000 0x0ce1f80000000000

def z179 : W := mkw 0x4bd3fbfd80000000 0x725e9fdfec000000 0x43c0ffffc0000010 0x021e07fffe000000

def z180 : W := mkw 0x0082400000424000 0x0004120000021200 0x8007e000001fe000 0x44003f000000ff00

def z181 : W := mkw 0x40c361be006b6b68 0x02061b0df0035b5b 0x85c7e38e02ffe702 0xe42e3f1c7017ff38

def z182 : W := mkw 0x20401f60042016c1 0x210200fb002100b6 0x67c01ff003e01feb 0xbb3e00ff801f00ff

def z183 : W := mkw 0x2b400d6037a016c1 0x215a006b01bd00b6 0x23c000703fe01fef 0xb11e000381ff00ff

def z184 : W := mkw 0x8a10a8549100a0a4 0x04508542a4880505 0x0200e0700100e0e1 0x1010070380080707

def z185 : W := mkw 0x9fbec0000856c000 0x9cfdf6000042b600 0x9fffe000001fe000 0x4cffff000000ff00

def z186 : W := mkw 0x40c2412000624248 0x0206120900031212 0x01c0000000e00000 0x800e000000070000

def z187 : W := mkw 0x3f6c1f603fb416c1 0x29fb60fb01fda0b6 0xffff1ff03fff1fef 0xfffff8ff81fff8ff

def z188 : W := mkw 0x0000040015001080 0x0000002000a80084 0x200000003d0018ed 0x1100000001e800c7

def z189 : W := mkw 0x8a1880003bd6c000 0x8c50c40001deb600 0xba38e0003fffe00f 0xcdd1c70001ffff00

def z190 : W := mkw 0x40f7e1bd80000000 0x5207bf0dec000000 0xc7ffe3ffc0000010 0x0e3fff1ffe000000

def z191 : W := mkw 0x3f401b6022a00641 0x21fa00db01150032 0x5fc01ff002e00702 0xaafe00ff80170038

def z192 : W := mkw 0x54b7f29d80000000 0x52a5bf94ec000000 0xdc3fff8fc0000010 0x0ee1fffc7e000000

def z193 : W := mkw 0xbfbed6017fd6d402 0x9dfdf6b00bfeb6a0 0xbffffc01ffffe01f 0xcdffffe00fffff00

def z194 : W := mkw 0x4040213400202268 0x02020109a0010113 0x00000070000000e0 0x1000000380000007

def z195 : W := mkw 0x9f58bf76dd18b8a4 0x24fac5fbb6e8c5c5 0xfff8fffffd18f8fd 0x1fffc7ffffe8c7c7

def z196 : W := mkw 0x40a7408900000000 0x52053a0448000000 0x0007000000000000 0x0000380000000000

def z197 : W := mkw 0x7f413ffe37a93fe9 0x23fa09fff1bd49ff 0x7fc01ffe3fe01fef 0xbbfe00fff1ff00ff

def z198 : W := mkw 0x1fb6c00022c64000 0x98fdb60001163200 0x9fffe00002e70002 0xccffff0000173800

def z199 : W := mkw 0x74e753a92267474a 0x0ba73a9d49133a3a 0x05c7038002e70702 0xe02e381c00173838

def z200 : W := mkw 0x40c341a800634348 0x02061a0d40031a1a 0x05c7038002e70702 0xe02e381c00173838

def z201 : W := mkw 0x74ef77bf6e1d1d02 0x0ba77bbdfb70e8e8 0xfffffffffe1f1f1e 0x6ffffffffff0f8f8

def z202 : W := mkw 0x9fbec0003b948000 0x9cfdf60001dca400 0x9fffe0003c000004 0x0cffff0001e00000

def z203 : W := mkw 0x7fffffffee1d1d02 0x7bffffffff70e8e8 0xfffffffffe1f1f1e 0x6ffffffffff0f8f8

def z204 : W := mkw 0x3f6d1feb6e1d1d02 0x29fb68ff5b70e8e8 0xffff1ffffe1f1f1e 0x6ffff8fffff0f8f8

def z205 : W := mkw 0x0040213600282a60 0x00020109b0014153 0xe7c0e3fe03f8ffeb 0xbf3e071ff01fc7ff

def z206 : W := mkw 0x55e753a900000000 0x72af3a9d48000000 0x05c7038000000000 0x002e381c00000000

def z207 : W := mkw 0x3425128922050502 0x09a1289449102828 0xdc3f1f8fc2070712 0x6ee1f8fc7e103838

def z208 : W := mkw 0x142d12892a140000 0x08a168944950a000 0xfc3f1f8ffe1f001e 0x4fe1f8fc7ff0f800

def z209 : W := mkw 0x4a51bbfd80000000 0x62528ddfec000000 0xda38ffffc0000010 0x0ed1c7fffe000000

def z210 : W := mkw 0x9fbec4027fded800 0x9cfdf62013fef6c0 0xfffffc0ffffff81f 0xcfffffe07fffffc0

def z211 : W := mkw 0x5ff7fbfdb3800000 0x72ffbfdfed9c0000 0xffffffffffe0001f 0x8fffffffffff0000

def z212 : W := mkw 0x3f001e4037801481 0x21f800f201bc00a4 0x7a001c703d0018ed 0x1bd000e381e800c7

def z213 : W := mkw 0x80082c56dd18b8a4 0x04004162b6e8c5c5 0x60001c7ffd18f8fd 0x130000e3ffe8c7c7

def z214 : W := mkw 0x8092c0000042c000 0x9404960000021600 0x0000e0000000e000 0x0000070000000700

def z215 : W := mkw 0x20001e4004001481 0x210000f2002000a4 0x00001c0000000000 0x000000e000000000

def z216 : W := mkw 0x55e761be22ef6b68 0x9aaf3b0df1177b5b 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z217 : W := mkw 0x40c341a800000000 0x02061a0d40000000 0x05c7038000000000 0x002e381c00000000

def z218 : W := mkw 0x14ae40002a564000 0x08a572000152b200 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z219 : W := mkw 0x5ff7fbfd80626268 0x72ffbfdfec031313 0xdfffffffc1e0e0f1 0x9efffffffe0f0707

def z220 : W := mkw 0x0a080c425d181880 0x0050406212e8c0c4 0xfa381c7ffd1818fd 0x1fd1c0e3ffe8c0c7

def z221 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0x1bc01c703de000e5 0x90de00e381ef0007

def z222 : W := mkw 0xffdbfffefffbffed 0x27fedffff7ffdfff 0xffffffffffffffff 0xffffffffffffffff

def z223 : W := mkw 0x60413ffe04293fe9 0x230209fff02149ff 0x40001ffe00001fe0 0x320000fff00000ff

def z224 : W := mkw 0x0000285480000000 0x00000142a4000000 0x40001c7fc0000010 0x020000e3fe000000

def z225 : W := mkw 0xdfffffffdd18b8a4 0x76fffffffee8c5c5 0xfffffffffd18f8fd 0x1fffffffffe8c7c7

def z226 : W := mkw 0xbf589f603fb096c1 0x25fac4fb01fd84b6 0xfff8fff03ff8ffef 0xbfffc7ff81ffc7ff

def z227 : W := mkw 0x0040012000000000 0x0002000900000000 0x47c003f000000000 0x0a3e001f80000000

def z228 : W := mkw 0x8a18ac54dd109084 0x0450c562a6e88484 0xda38fc7ffc000014 0x0ed1c7e3ffe00000

def z229 : W := mkw 0x40c26136006a6a68 0x02061309b0035353 0xe3c0e07e01f8f8e9 0x9f1e0703f00fc7c7

def z230 : W := mkw 0x8a9ac0001952c000 0x0454d60000ca9600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z231 : W := mkw 0x9fbec4027fdef8a4 0x9cfdf62013fef7c5 0xbfffe0003ffff8ef 0xddffff0001ffffc7

def z232 : W := mkw 0x3ff6df6037a016c1 0x31ffb6fb01bd00b6 0xfffffff03fe01fef 0xbfffffff81ff00ff

def z233 : W := mkw 0x0000000000626268 0x0000000000031313 0x0000000001e0e0e1 0x90000000000f0707

def z234 : W := mkw 0x8b50a97491a0a2e5 0x245a854ba48d0517 0x03c0e07001e0e0e1 0x901e0703800f0707

def z235 : W := mkw 0xbe3dbedfff1dbda6 0x0df1edf6fff8eded 0xfe3fffffff1fffff 0x7ff1fffffff8ffff

def z236 : W := mkw 0x342c16036e1c1c02 0x09a160b01b70e0e0 0xf8381c0ffc18181c 0x0fc1c0e07fe0c0c0

def z237 : W := mkw 0x20013edfc4093da6 0x010009f6fe2049ed 0x40001fffc0001ff0 0x320000fffe0000ff

def z238 : W := mkw 0x1f50bb7480000000 0x20fa85dba4000000 0xdff8ffffc0000010 0x0effc7fffe000000

def z239 : W := mkw 0xbf481f627fb8bee5 0x25fa40fb13fdc5f7 0x7fc01ff03ff8ffef 0xbbfe00ff81ffc7ff

def z240 : W := mkw 0x4083408800434108 0x02041a0440021a08 0x0007000000070000 0x4000380000003800

def z241 : W := mkw 0x15a6400000000000 0x10ad320000000000 0x05c7000000000000 0x002e380000000000

def z242 : W := mkw 0x40c361bc00634348 0x02061b0de0031a1a 0xc7c7e3fe02e70702 0xee3e3f1ff0173838

def z243 : W := mkw 0x9f92c00033c2c000 0x94fc9600019e1600 0x3fc0e0003fe0e00f 0x89fe070001ff0700

def z244 : W := mkw 0x3f651fe937a016c1 0x21fb28ff49bd00b6 0xffff1fffffe01fff 0xbffff8ffffff00ff

def z245 : W := mkw 0x0000000000000000 0x0000000000000000 0x6400038002001f0a 0x2b20001c001000f8

def z246 : W := mkw 0x5ff7fbff80090900 0x72ffbfdffc004848 0xffffffffc21f1f1a 0x6ffffffffe10f8f8

def z247 : W := mkw 0xcad3e9fe916bebec 0x06569f4ff48b5f5f 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z248 : W := mkw 0x4001209d80000000 0x42000904ec000000 0x0000000fc0000010 0x000000007e000000

def z249 : W := mkw 0x202d168b4c1d1d02 0x090168b45a60e8e8 0xc03f1f8fc01f1f10 0x6601f8fc7e00f8f8

def z250 : W := mkw 0x40c361be00082820 0x02061b0df0004141 0xe7c7e3fe0118f8e9 0x1f3e3f1ff008c7c7

def z251 : W := mkw 0x9f3c8c40ff949084 0x9cf9e46207fca484 0x18381c01fc000014 0x00c1c0e00fe00000

def z252 : W := mkw 0x3401168a26091d00 0x01a008b4513048e8 0xfc071f8e3e1f1f0e 0x6fe038fc71f0f8f8

def z253 : W := mkw 0x8a18ac56dd7bfbec 0x0450c562b6ebdfdf 0xfa38fc7fffffffff 0xffd1c7e3ffffffff

def z254 : W := mkw 0x3f2c1e417f941483 0x29f960f20bfca0a4 0x18381c01fc000014 0x00c1c0e00fe00000

def z255 : W := mkw 0x40c341a800634348 0x02061a0d40031a1a 0x67c703f003e71feb 0xfb3e381f801f38ff

def z256 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0x2200e0703d18f8ed 0x1110070381e8c7c7

def z257 : W := mkw 0x8a10ac549500b0a4 0x04508562a4a80585 0x7a00fc703d00f8ed 0x1bd007e381e807c7

def z258 : W := mkw 0xbe3c9e41ff149486 0x0df1e4f20ff8a4a4 0x18381c01fc000014 0x00c1c0e00fe00000

def z259 : W := mkw 0x9fbee854bbd6e0a4 0x9cfdf742a5deb705 0xbfffe0703fffe0ef 0xddffff0381ffff07

def z260 : W := mkw 0x00b6c00000000000 0x1005b60000000000 0x803fe00000000000 0x0401ff0000000000

def z261 : W := mkw 0x0000000011a002c1 0x00000000008d0016 0x0000000001e000e1 0x90000000000f0007

def z262 : W := mkw 0x8a188c42dd18b8a4 0x0450c46216e8c5c5 0x38381c01fd18f8fd 0x11c1c0e00fe8c7c7

def z263 : W := mkw 0x4ad3e9fc80000000 0x02569f4fe4000000 0xdfffffffc0000010 0x0efffffffe000000

def z264 : W := mkw 0x9fbfc08b7bdfc902 0x9cfdfe045bdefe48 0xbfffe00fffffe01f 0xcdffff007fffff00

def z265 : W := mkw 0xfffff7bf7fffff6a 0x9fffffbdfbfffffb 0xffffffffffffffff 0xffffffffffffffff

def z266 : W := mkw 0x746d3fffee1d1d02 0x6ba369ffff70e8e8 0xfc3f1ffffe1f1f1e 0x6fe1f8fffff0f8f8

def z267 : W := mkw 0x0040012000200240 0x0002000900010012 0x05c0038002e00702 0xa02e001c00170038

def z268 : W := mkw 0xbe18be56ff18bca4 0x05f0c5f2b7f8c5e5 0xfe38ffffff18ffff 0x3ff1c7fffff8c7ff

def z269 : W := mkw 0x8b92c00011c2c000 0x945c9600008e1600 0x03c0e00001e0e001 0x801e0700000f0700

def z270 : W := mkw 0x1fa6400033c64000 0x98fd3200019e3200 0x3fc700003fe7000f 0xc9fe380001ff3800

def z271 : W := mkw 0x40f7fbfd80000000 0x7207bfdfec000000 0xc03fffffc0000010 0x0601fffffe000000

def z272 : W := mkw 0x5f413bfd80000000 0x62fa09dfec000000 0x5fc01fffc0000010 0x0afe00fffe000000

def z273 : W := mkw 0x00080002481d0902 0x080040001240e848 0x00000000001f0000 0x400000000000f800

def z274 : W := mkw 0x4083609e004b6928 0x02041b04f0025b49 0xe207e07e011ff8e9 0x5f103f03f008ffc7

def z275 : W := mkw 0xbe3d9ecbff1d9d86 0x0df1ecf65ff8ecec 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z276 : W := mkw 0x00002016c0082824 0x00000100b6004141 0x0000000fc0000010 0x000000007e000000

def z277 : W := mkw 0x8a18a0161918a820 0x0450c500b0c8c541 0xfa38e07e3d18f8ed 0x1fd1c703f1e8c7c7

def z278 : W := mkw 0xbf7c9f603fb496c1 0xbdfbe4fb01fda4b6 0x7ff81ff03fe01fef 0xbbffc0ff81ff00ff

def z279 : W := mkw 0x404121be006b6b68 0x0202090df0035b5b 0x600003fe03ffffeb 0xf300001ff01fffff

def z280 : W := mkw 0x3540172037a016c1 0x21aa00b901bd00b6 0x25c003803fe01fef 0xb12e001c01ff00ff

def z281 : W := mkw 0x3f50bf74b7a016c1 0x21fa85fba5bd00b6 0xfff8ffffffe01fff 0xbfffc7ffffff00ff

def z282 : W := mkw 0x00000402440838a4 0x00000020122041c5 0x00000000000018e0 0x10000000000000c7

def z283 : W := mkw 0x3f411feb77a91fc3 0x21fa08ff5bbd48fe 0x7fc01fffffe01fff 0xbbfe00ffffff00ff

def z284 : W := mkw 0x2000000022a00641 0x0100000001150032 0x0000000002e00702 0xa000000000170038

def z285 : W := mkw 0x1424120100000000 0x00a1209008000000 0x18381c01c0000010 0x00c1c0e00e000000

def z286 : W := mkw 0xcbdaed76dd18b8a4 0x765ed76bb6e8c5c5 0xfbf8fc7ffd18f8fd 0x1fdfc7e3ffe8c7c7

def z287 : W := mkw 0x2009048a6e1d1d02 0x090048245370e8e8 0xe407038e3e1f1f0e 0x6f20381c71f0f8f8

def z288 : W := mkw 0x0000201400002020 0x00000100a0000101 0x0200e0700100e0e1 0x1010070380080707

def z289 : W := mkw 0x9f3cbe57dd18b8a4 0x74f9e5f2bee8c5c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z290 : W := mkw 0x5ff7fbfd80634348 0x72ffbfdfec031a1a 0xdfffffffc2e70712 0xeefffffffe173838

def z291 : W := mkw 0x3f403f7637a83ee1 0x21fa01fbb1bd41f7 0xffc0fffe3ff8ffef 0xbffe07fff1ffc7ff

def z292 : W := mkw 0x40f7e1bf806b6b68 0x5207bf0dfc035b5b 0xe7ffe3ffc3fffffb 0xff3fff1ffe1fffff

def z293 : W := mkw 0x342d369f6e1d3d22 0x09a169b4fb70e9e9 0xfe3fffffff1fffff 0x7ff1fffffff8ffff

def z294 : W := mkw 0x40c361be006b6b68 0x02061b0df0035b5b 0x83c7e07e01ffe0e1 0xd41e3f03f00fff07

def z295 : W := mkw 0xbf189e40ff909485 0x25f8c4f207fc84a4 0x18381c01fc000014 0x00c1c0e00fe00000

def z296 : W := mkw 0x8abeec56dd5ef8a4 0x9c55f762b6eaf7c5 0xfa3ffc7ffd1ff8fd 0x5fd1ffe3ffe8ffc7

def z297 : W := mkw 0x4ad3e9fe806b6b68 0x02569f4ff4035b5b 0xffffffffc3fffffb 0xfffffffffe1fffff

def z298 : W := mkw 0x5ff7fbfd91a002c1 0x72ffbfdfec8d0016 0xdfffffffc1e000f1 0x9efffffffe0f0007

def z299 : W := mkw 0x200804006e141402 0x090040200370a0a0 0x000000003c000004 0x0000000001e00000

def z300 : W := mkw 0x1f40096033a002c1 0x20fa004b019d0016 0x3fc000703fe000ef 0x99fe000381ff0007

def z301 : W := mkw 0x8018a016c818a824 0x0400c500b640c541 0xe238e07fc118f8f9 0x1f11c703fe08c7c7

def z302 : W := mkw 0x1fb6c00033800000 0x10fdb600019c0000 0xbfffe0003fe0000f 0x8dffff0001ff0000

def z303 : W := mkw 0xc0ffe1be087feb68 0x9e07ff0df043ff5b 0xe7ffe3fe03ffffeb 0xff3fff1ff01fffff

def z304 : W := mkw 0x3f001e4037a016c1 0x21f800f201bd00b6 0x38001c003fe01fef 0xb1c000e001ff00ff

def z305 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0x58001ff03c001fe4 0x32c000ff81e000ff

def z306 : W := mkw 0x0025008900050102 0x0801280448002808 0x0007000000070000 0x4000380000003800

def z307 : W := mkw 0x60cb65be6e7f7f6a 0x0b065b2df373fbfb 0xe7c7e3fe3fffffef 0xff3e3f1ff1ffffff

def z308 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0x240703803e1f1f0e 0x6120381c01f0f8f8

def z309 : W := mkw 0x0083408a004b4900 0x00041a0450025a48 0xe7c7e38e03ffff0b 0xef3e3f1c701ffff8

def z310 : W := mkw 0x0000000033800000 0x00000000019c0000 0x200000003fe0000f 0x8100000001ff0000

def z311 : W := mkw 0x5ff7e1bc00000000 0x12ffbf0de0000000 0xdfffe3fe00000000 0x0effff1ff0000000

def z312 : W := mkw 0x9f3c9a41bb948000 0xfcf9e4d20ddca400 0x18381c01fc000014 0x00c1c0e00fe00000

def z313 : W := mkw 0x00c2412000624240 0x0006120900031212 0xe7c7e3f003ffffeb 0xff3e3f1f801fffff

def z314 : W := mkw 0x20401f60042016c1 0x210200fb002100b6 0x40001ff000001fe0 0x320000ff800000ff

def z315 : W := mkw 0x9e3c80003b148000 0x0cf1e40001d8a400 0xbe3fe0003f1fe00f 0x4df1ff0001f8ff00

def z316 : W := mkw 0x4092e01480000000 0x52049700a4000000 0x0000e00000000000 0x0000070000000000

def z317 : W := mkw 0x40cb65be4c7b7b68 0x02065b2df263dbdb 0xffffffffffffffff 0xffffffffffffffff

def z318 : W := mkw 0x7ff7fffda6001400 0x73ffbfffed3000a0 0xfffffffffe001f1e 0x2ffffffffff000f8

def z319 : W := mkw 0x1400000022000000 0x00a0000001100000 0x3c0000003e00000e 0x09e0000001f00000

def z320 : W := mkw 0x0000000000000000 0x0000000000000000 0x27c0000003e0000b 0x893e0000001f0000

def z321 : W := mkw 0x1f401b6000200240 0x20fa00db00010012 0x7fc01ff003e01feb 0xbbfe00ff801f00ff

def z322 : W := mkw 0x8a18a85499108000 0x0450c542a4c88400 0xfa38fc7ffd18e01d 0x0fd1c7e3ffe8c700

def z323 : W := mkw 0x9e3dbedfdd18b8a4 0x04f1edf6fee8c5c5 0xfe3ffffffd18f8fd 0x1ff1ffffffe8c7c7

def z324 : W := mkw 0x0008000008100000 0x0000400000408000 0xb83800003c18000c 0x0dc1c00001e0c000

def z325 : W := mkw 0x8a188c40dd109084 0x0450c46206e88484 0x7a381c71fd0018fd 0x1bd1c0e38fe800c7

def z326 : W := mkw 0x9f0800003bd6c000 0x8cf8400001deb600 0x3fc000003fffe00f 0xc9fe000001ffff00

def z327 : W := mkw 0x404101a800210348 0x0202080d4001081a 0x0000038000000700 0x2000001c00000038

def z328 : W := mkw 0x5ff7d3a900000000 0x72ffbe9d48000000 0x9fffe38000000000 0x0cffff1c00000000

def z329 : W := mkw 0x5f75bbfd80000000 0x72fbaddfec000000 0x58381fffc0000010 0x02c1c0fffe000000

def z330 : W := mkw 0x0000000000000000 0x0000000000000000 0xd8381c0fc0000010 0x0ec1c0e07e000000

def z331 : W := mkw 0x94bec0002a56c000 0x9ca5f6000152b600 0xbc3fe0003e1fe00e 0x4de1ff0001f0ff00

def z332 : W := mkw 0xdff7fbfd9100a0a4 0x76ffbfdfec880505 0xdfffffffc100e0f1 0x1efffffffe080707

def z333 : W := mkw 0x746d37bf6e3d3f6a 0x0ba369bdfb71e9fb 0xfc3f1ffffe1f1ffe 0x7fe1f8fffff0f8ff

def z334 : W := mkw 0xbfbed6003fd6d400 0x9dfdf6b001feb6a0 0xffffff803fffff0f 0xeffffffc01fffff8

def z335 : W := mkw 0x5ff7fffd95001080 0x72ffbfffeca80084 0xfffffffffd0018fd 0x1fffffffffe800c7

def z336 : W := mkw 0x40c361be00090900 0x02061b0df0004848 0xe7c7e3fe021f1f0a 0x6f3e3f1ff010f8f8

def z337 : W := mkw 0xcad2e9749162e2ec 0x0656974ba48b1717 0x03c0e07001e0e0e1 0x901e0703800f0707

def z338 : W := mkw 0x0008000248180800 0x000040001240c040 0x8038000fc0180010 0x0401c0007e00c000

def z339 : W := mkw 0x00000c4004001080 0x0000006200200084 0x40001c70000018e0 0x120000e3800000c7

def z340 : W := mkw 0x9fbecc40ffd6d084 0x9cfdf66207feb684 0xbffffc01ffffe01f 0xcdffffe00fffff00

def z341 : W := mkw 0x8a188c40dd109084 0x0450c46206e88484 0x18381c01fc000014 0x00c1c0e00fe00000

def z342 : W := mkw 0x40c361bc00424000 0x02061b0de0021200 0xe7c7e3fe03ffe00b 0xcf3e3f1ff01fff00

def z343 : W := mkw 0x1f001a4000000000 0x20f800d200000000 0x18001c0000000000 0x00c000e000000000

def z344 : W := mkw 0x40c361be006b6b68 0x02061b0df0035b5b 0x45c703fe02e71fe2 0xf22e381ff01738ff

def z345 : W := mkw 0x803da09fc81da926 0x0c01ed04fe40ed49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z346 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0x983fe0003c1fe004 0x44c1ff0001e0ff00

def z347 : W := mkw 0x002d048b4c1d1902 0x080168245a60e8c8 0xf83f1c0ffc1f181c 0x4fc1f8e07fe0f8c0

def z348 : W := mkw 0x54653bfd80000000 0x62a329dfec000000 0xdc3f1fffc0000010 0x0ee1f8fffe000000

def z349 : W := mkw 0x20000400042016c1 0x01000020002100b6 0x0000000000001fe0 0x30000000000000ff

def z350 : W := mkw 0xbf3d968b7f9d9d02 0x9df9ecb45bfcece8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z351 : W := mkw 0x200804027fbd1fc3 0x0900402013fde8fe 0x200000003fff1fef 0xf100000001fff8ff

def z352 : W := mkw 0xa00804027f1dbda6 0x0d00402013f8eded 0x200000003f1fffef 0x7100000001f8ffff

def z353 : W := mkw 0x142d128b481d0902 0x08a168945a40e848 0xdc3f1f8fc01f0010 0x4ee1f8fc7e00f800

def z354 : W := mkw 0x40b7e09f804b6928 0x5205bf04fc025b49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z355 : W := mkw 0x9f3c80003b948000 0x9cf9e40001dca400 0xba38e0003d18e00d 0x0dd1c70001e8c700

def z356 : W := mkw 0x3425128b220d0d02 0x09a1289459106868 0xe407038e021f1f0a 0x6f20381c7010f8f8

def z357 : W := mkw 0x0a10884080000000 0x0050844204000000 0x18381c01c0000010 0x00c1c0e00e000000

def z358 : W := mkw 0xdff7fbfd91c2c000 0xf6ffbfdfec8e1600 0xdfffffffc1e0e011 0x8efffffffe0f0700

def z359 : W := mkw 0x404121be00292b68 0x0202090df001495b 0xe200e3fe0118ffe9 0x3f10071ff008c7ff

def z360 : W := mkw 0x0000000200090900 0x0000000010004848 0x20000000021f1f0a 0x610000000010f8f8

def z361 : W := mkw 0x3440172026201640 0x01a200b9013100b2 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z362 : W := mkw 0x9fbecc403fd6d080 0x9cfdf66201feb684 0xfffffc703ffff8ef 0xdfffffe381ffffc7

def z363 : W := mkw 0x0000000000000000 0x0000000000000000 0xa200e0000118e009 0x0d1007000008c700

def z364 : W := mkw 0x80bec0000856c000 0x9c05f6000042b600 0xa7ffe00003ffe00b 0xcd3fff00001fff00

def z365 : W := mkw 0xbfbec4003ff6d6c1 0x9dfdf62001ffb6b6 0xbfffe0003fffffef 0xfdffff0001ffffff

def z366 : W := mkw 0x3540132022a00641 0x21aa009901150032 0x67c003f003e01feb 0xbb3e001f801f00ff

def z367 : W := mkw 0x0025008900000000 0x0001280448000000 0x803f000fc0000010 0x0401f8007e000000

def z368 : W := mkw 0x8a1884025d18b8a4 0x0450c42012e8c5c5 0xba38e0003d18f8ed 0x1dd1c70001e8c7c7

def z369 : W := mkw 0x54e773bd00000000 0x02a73b9de8000000 0xdfffffffc0000010 0x0efffffffe000000

def z370 : W := mkw 0x3400160037a016c1 0x01a000b001bd00b6 0x7c001f803fe01fef 0xbbe000fc01ff00ff

def z371 : W := mkw 0x340816026e1d1d02 0x09a040b01370e8e8 0x7c001f803e1f1f0e 0x6be000fc01f0f8f8

def z372 : W := mkw 0x8a18ac56ffdef8a4 0x8c50c562b7fef7c5 0xfa38fc7ffffff8ff 0xdfd1c7e3ffffffc7

def z373 : W := mkw 0x0000000000000000 0x0000000000000000 0xa4070000021f000a 0x4d2038000010f800

def z374 : W := mkw 0x40413bff80292b68 0x620209dffc01495b 0x40001fffc0001ff0 0x320000fffe0000ff

def z375 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0x58381f8ffc001f14 0x22c1c0fc7fe000f8

def z376 : W := mkw 0x3f403f76f7a83ee5 0x21fa01fbb7bd41f7 0x7fc01fffffe01fff 0xbbfe00ffffff00ff

def z377 : W := mkw 0x1f749b6180000000 0x70fba4db0c000000 0x5ff81ff1c0000010 0x0affc0ff8e000000

def z378 : W := mkw 0x7ff7fbfda2a00641 0x73ffbfdfed150032 0xdfffffffc2e00712 0xaefffffffe170038

def z379 : W := mkw 0x342d168b6e7f7f6a 0x09a168b45b73fbfb 0xfc3f1f8fffffffff 0xffe1f8fc7fffffff

def z380 : W := mkw 0x2009168b6e1d1d02 0x090048b45b70e8e8 0x60001f8ffe1f1f1e 0x630000fc7ff0f8f8

def z381 : W := mkw 0x1f000c4037801080 0x00f8006201bc0084 0x7fc01c703fe018ef 0x9bfe00e381ff00c7

def z382 : W := mkw 0xa00804027fb8bee5 0x0500402013fdc5f7 0x200000003ff8ffef 0xb100000001ffc7ff

def z383 : W := mkw 0x808a40003bd6c000 0x8c04520001deb600 0xa7c7e0003fffe00f 0xcd3e3f0001ffff00

def z384 : W := mkw 0xbfbfd2893bd7c502 0x9dfdfe9449debe28 0xbfffe3803fffe70f 0xedffff1c01ffff38

def z385 : W := mkw 0x404121bc00000000 0x0202090de0000000 0x400003fe00000000 0x0200001ff0000000

def z386 : W := mkw 0x342d16896e141402 0x09a168b44b70a0a0 0xdc3f1f8ffc000014 0x0ee1f8fc7fe00000

def z387 : W := mkw 0x8abec0001956c000 0x9c55f60000cab600 0xba3fe0003d1fe00d 0x4dd1ff0001e8ff00

def z388 : W := mkw 0xaa58bf76dd38bee5 0x2552c5fbb6e9c5f7 0xfa38fffffd18fffd 0x3fd1c7ffffe8c7ff

def z389 : W := mkw 0x00002016006b6b68 0x00000100b0035b5b 0xe200e07e03ffffeb 0xff100703f01fffff

def z390 : W := mkw 0x2000040026001400 0x01000020013000a0 0x200000003e001f0e 0x2100000001f000f8

def z391 : W := mkw 0x000804004c101000 0x0000402002608080 0x18381c01fc000014 0x00c1c0e00fe00000

def z392 : W := mkw 0xffffffffff1dbda6 0x7ffffffffff8eded 0xffffffffff1fffff 0x7ffffffffff8ffff

def z393 : W := mkw 0x8b92e85491c2e0a4 0x945c9742a48e1705 0x03c0e07001e0e0e1 0x901e0703800f0707

def z394 : W := mkw 0x9e3cac56ff1cb8a4 0x0cf1e562b7f8e5c5 0xfe3ffc7fff1ff8ff 0x5ff1ffe3fff8ffc7

def z395 : W := mkw 0x8018ac56cc18b8a4 0x0400c562b660c5c5 0xc038fc7fc018f8f0 0x1601c7e3fe00c7c7

def z396 : W := mkw 0x1524000022840000 0x98a9200001142000 0x0000000000000000 0x0000000000000000

def z397 : W := mkw 0x3400120022000400 0x01a0009001100020 0x0400038002000702 0x2020001c00100038

def z398 : W := mkw 0x9fbfc08a3bdfc900 0x9cfdfe0451defe48 0xffffe38e3fffff0f 0xefffff1c71fffff8

def z399 : W := mkw 0x0001008a006b6b68 0x0000080450035b5b 0xe407038e03ffffeb 0xff20381c701fffff

def z400 : W := mkw 0x8a18a8549910a0a4 0x0450c542a4c88505 0xba38e0703d18e0ed 0x1dd1c70381e8c707

def z401 : W := mkw 0x5ff7e1be006b6b68 0x12ffbf0df0035b5b 0xffffe3fe03ffffeb 0xffffff1ff01fffff

def z402 : W := mkw 0x80bee016c85ee824 0x9c05f700b642f741 0x803fe00fc01fe010 0x4401ff007e00ff00

def z403 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0x07c7e3f000000000 0x003e3f1f80000000

def z404 : W := mkw 0x9fb6c00033c6c000 0x9cfdb600019e3600 0x07c7e00003e7e003 0xc03e3f00001f3f00

def z405 : W := mkw 0xdfffe1bc3bd6c000 0x9effff0de1deb600 0xffffe3fe3fffe00f 0xcfffff1ff1ffff00

def z406 : W := mkw 0x3f3d9ecbee1d1d02 0x79f9ecf65f70e8e8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z407 : W := mkw 0x9fbeec56dd18b8a4 0x14fdf762b6e8c5c5 0xfffffc7ffd18f8fd 0x1fffffe3ffe8c7c7

def z408 : W := mkw 0xcbd2e97491c2c000 0xf65e974ba48e1600 0x03c0e07001e0e001 0x801e0703800f0700

def z409 : W := mkw 0x4bd3e9fc80000000 0x725e9f4fe4000000 0xc7c7e3fe00000000 0x0e3e3f1ff0000000

def z410 : W := mkw 0xbfbede403fd6d481 0xbdfdf6f201feb6a4 0xbffffc003fffe00f 0xcdffffe001ffff00

def z411 : W := mkw 0xdfbfe09dbbd6c000 0xdefdff04eddeb600 0xbfffe00fffffe01f 0xcdffff007fffff00

def z412 : W := mkw 0x800804027fdef8a4 0x8c00402013fef7c5 0x200000003ffff8ef 0xd100000001ffffc7

def z413 : W := mkw 0x1f82400033c24000 0x00fc1200019e1200 0xbfc7e0003fffe00f 0xcdfe3f0001ffff00

def z414 : W := mkw 0x3425168926051502 0x09a128b4493028a8 0x7c071f803e071f0e 0x6be038fc01f038f8

def z415 : W := mkw 0x3f401b6033a006c1 0x21fa00db019d0036 0x07c003f003e007e3 0xb03e001f801f003f

def z416 : W := mkw 0x0a10a85680082820 0x00508542b4004141 0xfa38fc7fc118f8f9 0x1fd1c7e3fe08c7c7

def z417 : W := mkw 0x7fc27f7437e276e9 0x23fe13fba1bf13b7 0x7fc0fff03fe0ffef 0xbbfe07ff81ff07ff

def z418 : W := mkw 0xdffee974bbd6c000 0xfefff74ba5deb600 0xbfffe0703fffe00f 0xcdffff0381ffff00

def z419 : W := mkw 0xbffeff76fffefee5 0xbdfff7fbb7fff7f7 0xffffffffffffffff 0xffffffffffffffff

def z420 : W := mkw 0x35401f6026a016c1 0x21aa00fb013500b6 0x45c01ff002e01fe2 0xb22e00ff801700ff

def z421 : W := mkw 0x60c377bf446b7f6a 0x03061bbdfa235bfb 0xe7c7ffffc3fffffb 0xff3e3ffffe1fffff

def z422 : W := mkw 0xffffffffffb8bee5 0x77fffffffffdc5f7 0xfffffffffff8ffff 0xbfffffffffffc7ff

def z423 : W := mkw 0x7fc37ffc37a016c1 0x23fe1bffe1bd00b6 0xffc7fffe3fe01fef 0xbffe3ffff1ff00ff

def z424 : W := mkw 0x95ae40003bd6c000 0x9cad720001deb600 0x25c700003fffe00f 0xc12e380001ffff00

def z425 : W := mkw 0x4082601400426028 0x02041300a0021301 0x0000e0000000e000 0x0000070000000700

def z426 : W := mkw 0xb42d168b7f1dbda6 0x0da168b45bf8eded 0xfc3f1f8fff1fffff 0x7fe1f8fc7ff8ffff

def z427 : W := mkw 0x3425168b660d1d02 0x09a128b45b3068e8 0x44071f8fc2071f12 0x622038fc7e1038f8

def z428 : W := mkw 0x40c361be00292b68 0x02061b0df001495b 0xc7c7e3fe00001fe0 0x3e3e3f1ff00000ff

def z429 : W := mkw 0x8a19acdedd19b9a4 0x0450cd66f6e8cdcd 0xfe3fffffff1fffff 0x7ff1fffffff8ffff

def z430 : W := mkw 0x74e773bf226f6f6a 0x0ba73b9df9137b7b 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z431 : W := mkw 0x3f00040037a016c1 0x01f8002001bd00b6 0x3fc000003fe01fef 0xb9fe000001ff00ff

def z432 : W := mkw 0xdffffbfd99108000 0x76ffffdfecc88400 0xfffffffffd18e01d 0x0fffffffffe8c700

def z433 : W := mkw 0x3fe65f6037e656c1 0xb9ff32fb01bf32b6 0x7fc71ff03fe71fef 0xfbfe38ff81ff38ff

def z434 : W := mkw 0x5fe75be900000000 0x72ff3adf48000000 0x5fc71ff000000000 0x0afe38ff80000000

def z435 : W := mkw 0x3f749f61b7a016c1 0x71fba4fb0dbd00b6 0x7ff81ff1ffe01fff 0xbbffc0ff8fff00ff

def z436 : W := mkw 0x40c2613400626268 0x02061309a0031313 0x67c0e3f003e0ffeb 0xbb3e071f801f07ff

def z437 : W := mkw 0x75e753a922050502 0x7baf3a9d49102828 0x05c7038002070702 0x602e381c00103838

def z438 : W := mkw 0x9f3cac56ff9cb8a4 0x9cf9e562b7fce5c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z439 : W := mkw 0xc0cb61be3bffeb68 0x8e065b0df1dfff5b 0xe7c7e3fe3fffffef 0xff3e3f1ff1ffffff

def z440 : W := mkw 0x4083609e006b6b68 0x02041b04f0035b5b 0xa007e00e03ffffeb 0xf5003f00701fffff

def z441 : W := mkw 0x60413ffd842016c1 0x630209ffec2100b6 0x40001fffc0001ff0 0x320000fffe0000ff

def z442 : W := mkw 0x8018a416dd18b8a4 0x0400c520b6e8c5c5 0xa038e00ffd18f8fd 0x1501c7007fe8c7c7

def z443 : W := mkw 0xdffffbffc818a824 0x76ffffdffe40c541 0xdfffffffc018e010 0x0efffffffe00c700

def z444 : W := mkw 0x8008000019108000 0x0400400000c88400 0x200000003d18e00d 0x0100000001e8c700

def z445 : W := mkw 0x340816026e181c00 0x01a040b01370c0e0 0xfc381f8ffe181f1e 0x2fe1c0fc7ff0c0f8

def z446 : W := mkw 0x1425128b00090900 0x00a1289458004848 0xfc3f1f8fc21f1f1a 0x6fe1f8fc7e10f8f8

def z447 : W := mkw 0x0000000000634348 0x0000000000031a1a 0x0000000002e70702 0xe000000000173838

def z448 : W := mkw 0x0001209e00092920 0x00000904f0004949 0xe607e3fe031fffeb 0x7f303f1ff018ffff

def z449 : W := mkw 0x3f651fe937a517c3 0x29fb28ff49bd28be 0x7fc71ff03fe71fef 0xfbfe38ff81ff38ff

def z450 : W := mkw 0x0a00000011000000 0x0050000000880000 0x3a0000003d00000d 0x09d0000001e80000

def z451 : W := mkw 0x4bd2e97480626268 0x725e974ba4031313 0x03c0e07001e0e0e1 0x901e0703800f0707

def z452 : W := mkw 0x3f401f6037801481 0x21fa00fb01bc00a4 0x5fc01ff03c000004 0x0afe00ff81e00000

def z453 : W := mkw 0x3f001e4037801481 0x21f800f201bc00a4 0x3fc01c003fe0000f 0x89fe00e001ff0000

def z454 : W := mkw 0x54e773bf006b6b68 0x02a73b9df8035b5b 0xffffffffc3fffffb 0xfffffffffe1fffff

def z455 : W := mkw 0x0a10ac5495001080 0x00508562a4a80084 0xfa38fc7ffd0018fd 0x1fd1c7e3ffe800c7

def z456 : W := mkw 0x9fbeda41bbd6c000 0xfcfdf6d20ddeb600 0xbffffc01ffffe01f 0xcdffffe00fffff00

def z457 : W := mkw 0x3fbfd68b6e1d1d02 0x19fdfeb45b70e8e8 0xffffff8ffe1f1f1e 0x6ffffffc7ff0f8f8

def z458 : W := mkw 0xb42d168b7fdfdd02 0x8da168b45bfefee8 0xfc3f1f8fffffff1f 0xefe1f8fc7ffffff8

def z459 : W := mkw 0x0010a01480000000 0x00008500a4000000 0x8038e00fc0000010 0x0401c7007e000000

def z460 : W := mkw 0x8a1884025d189800 0x0450c42012e8c4c0 0xfa38fc0ffd18f81d 0x0fd1c7e07fe8c7c0

def z461 : W := mkw 0xfffffffe3fffffe9 0xbffffffff1ffffff 0xfffffffe3fffffef 0xfffffffff1ffffff

def z462 : W := mkw 0x1f34800000000000 0x10f9a40000000000 0x1838000000000000 0x00c1c00000000000

def z463 : W := mkw 0x80bfc08b485fc902 0x9c05fe045a42fe48 0x803fe00fc01fe010 0x4401ff007e00ff00

def z464 : W := mkw 0xbe3d968b7f1d9d02 0x0df1ecb45bf8ece8 0xfe3fff8fff1fff1f 0x6ff1fffc7ff8fff8

def z465 : W := mkw 0x40c26136006b6b68 0x02061309b0035b5b 0x23c0e07003ffffeb 0xf11e0703801fffff

def z466 : W := mkw 0x200804026e7f7f6a 0x090040201373fbfb 0x200000003fffffef 0xf100000001ffffff

def z467 : W := mkw 0x002d008b481d0902 0x080168045a40e848 0xe43f038fc21f1f1a 0x6f21f81c7e10f8f8

def z468 : W := mkw 0x5ffffbffc81d0902 0x7affffdffe40e848 0xdfffffffc01f0010 0x4efffffffe00f800

def z469 : W := mkw 0x00002854800020a4 0x00000142a4000105 0x00000070000000e0 0x1000000380000007

def z470 : W := mkw 0x3f401f6237eb7fe9 0x21fa00fb11bf5bff 0x7fc01ff03fffffef 0xfbfe00ff81ffffff

def z471 : W := mkw 0x34af568b6e5f5d02 0x09a57ab45b72fae8 0xffffff8fffffff1f 0xeffffffc7ffffff8

def z472 : W := mkw 0x0a00084000000000 0x0050004200000000 0x5a001c7000000000 0x0ad000e380000000

def z473 : W := mkw 0x5ff6e97480000000 0x72ffb74ba4000000 0x9fffe07000000000 0x0cffff0380000000

def z474 : W := mkw 0x5fb7fadd80000000 0x72fdbfd6ec000000 0x983ffc0fc0000010 0x04c1ffe07e000000

def z475 : W := mkw 0xdfffffffdd7bfbec 0x76fffffffeebdfdf 0xffffffffffffffff 0xffffffffffffffff

def z476 : W := mkw 0x0000000022c64000 0x8800000001163200 0x0000000002e70002 0xc000000000173800

def z477 : W := mkw 0x800000001100a0a4 0x0400000000880505 0x000000000100e0e1 0x1000000000080707

def z478 : W := mkw 0x5fffffffcc181800 0x72fffffffe60c0c0 0xfffffffffc18181c 0x0fffffffffe0c0c0

def z479 : W := mkw 0x9f3c80003b948000 0x9cf9e40001dca400 0xbc3f00003e1f000e 0x4de1f80001f0f800

def z480 : W := mkw 0x002c000148140002 0x080160000a40a000 0x00380001c0000010 0x0001c0000e000000

def z481 : W := mkw 0x002c000008140000 0x080160000040a000 0x803f0000001f0000 0x4401f8000000f800

def z482 : W := mkw 0x1500000022800000 0x00a8000001140000 0x05c0000002e00002 0x802e000000170000

def z483 : W := mkw 0x800824165d18b8a4 0x04004120b2e8c5c5 0xe200e07e3d18f8ed 0x1f100703f1e8c7c7

def z484 : W := mkw 0x0000201600082820 0x00000100b0004141 0x4000007e000018e0 0x12000003f00000c7

def z485 : W := mkw 0x4bd3e9fe806b6b68 0x725e9f4ff4035b5b 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z486 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0x983f1c0ffc1f0014 0x44c1f8e07fe0f800

def z487 : W := mkw 0x3f349e41b7801481 0x71f9a4f20dbc00a4 0x18381c01fc000014 0x00c1c0e00fe00000

def z488 : W := mkw 0x2b401f6015a016c1 0x215a00fb00ad00b6 0x43c01ff001e01fe1 0xb21e00ff800f00ff

def z489 : W := mkw 0x75c353a822e34749 0x23ae1a9d41171a3a 0x05c7038002e70702 0xe02e381c00173838

def z490 : W := mkw 0x40c361bc00636368 0x02061b0de0031b1b 0x07c7e3f003e7e7e3 0xf03e3f1f801f3f3f

def z491 : W := mkw 0x3500120022800401 0x21a8009001140020 0x0000000000000000 0x0000000000000000

def z492 : W := mkw 0x9fbec0023bffeb68 0x9cfdf60011dfff5b 0xbfffe0003fffffef 0xfdffff0001ffffff

def z493 : W := mkw 0x2a401f60152016c1 0x215200fb00a900b6 0x7a001ff03d001fed 0x3bd000ff81e800ff

def z494 : W := mkw 0xdffee1343bf6e268 0x9efff709a1dfb713 0xbfffe0703fffe0ef 0xddffff0381ffff07

def z495 : W := mkw 0xcbd3e1be11ebeb68 0x965e9f0df08f5f5b 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z496 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0x1dff00003ee70006 0xc0eff80001f73800

def z497 : W := mkw 0x0001008800010100 0x0000080440000808 0x0407038002070702 0x6020381c00103838

def z498 : W := mkw 0x3f2d1ecb7f9d1d83 0x29f968f65bfce8ec 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z499 : W := mkw 0x9f3c80003b948000 0x9cf9e40001dca400 0x3ff800003fe0000f 0x89ffc00001ff0000

def z500 : W := mkw 0x55e773bd00000000 0x72af3b9de8000000 0xc7c7e3fe00000000 0x0e3e3f1ff0000000

def z501 : W := mkw 0x35af568b6edf5d02 0x99ad7ab45b76fae8 0xfdff1f8ffeff1f1e 0xefeff8fc7ff7f8f8

def z502 : W := mkw 0xbfbec4027fdfdd02 0x9dfdf62013fefee8 0xbfffe0003fffff0f 0xedffff0001fffff8

def z503 : W := mkw 0xca9becdedd5bf9ac 0x0654df66f6eadfcd 0xfa3ffc7ffd1ff8fd 0x5fd1ffe3ffe8ffc7

def z504 : W := mkw 0xc0bfe09fc818a824 0x5605ff04fe40c541 0x803fe00fc018e010 0x0401ff007e00c700

def z505 : W := mkw 0x404113a900000000 0x6202089d48000000 0x0000038000000000 0x0000001c00000000

def z506 : W := mkw 0x8b58ad76ddb8bae5 0x245ac56bb6edc5d7 0xfbf8fc7ffdf8f8fd 0x9fdfc7e3ffefc7c7

def z507 : W := mkw 0xbf3c96017f949402 0x9df9e4b00bfca4a0 0x18381c01fc000014 0x00c1c0e00fe00000

def z508 : W := mkw 0x0000000200292b68 0x000000001001495b 0x0000000000001fe0 0x30000000000000ff

def z509 : W := mkw 0x20411feb44291fc3 0x210208ff5a2148fe 0x40001fffc0001ff0 0x320000fffe0000ff

def z510 : W := mkw 0x9fb6c00011c2c000 0x94fdb600008e1600 0x9fffe00001e0e001 0x8cffff00000f0700

def z511 : W := mkw 0x3e2d1ecb7f1d1d82 0x09f168f65bf8e8ec 0xfe3f1fffff1f1fff 0x7ff1f8fffff8f8ff

def z512 : W := mkw 0x4083609e004b6928 0x02041b04f0025b49 0xa7c7e00e03ffe00b 0xcd3e3f00701fff00

def z513 : W := mkw 0xdfffd3a93bd6c000 0xfefffe9d49deb600 0xbfffe3803fffe00f 0xcdffff1c01ffff00

def z514 : W := mkw 0x7ff7fffdb7801481 0x73ffbfffedbc00a4 0xdffffffffc000014 0x0effffffffe00000

def z515 : W := mkw 0x3f481f627fb81ec1 0x21fa40fb13fdc0f6 0xfff81ffffff81fff 0xbfffc0ffffffc0ff

def z516 : W := mkw 0x3f001e4037801481 0x21f800f201bc00a4 0x7c001f803e001f0e 0x2be000fc01f000f8

def z517 : W := mkw 0x8a188c42dd189884 0x0450c46216e8c4c4 0xf8381c0ffc18181c 0x0fc1c0e07fe0c0c0

def z518 : W := mkw 0x3f401f6026001400 0x21fa00fb013000a0 0x7fc01ff03e001f0e 0x2bfe00ff81f000f8

def z519 : W := mkw 0x00082c56cc1838a4 0x00004162b660c1c5 0xf8381c7ffc1818fc 0x1fc1c0e3ffe0c0c7

def z520 : W := mkw 0x8bd2c96011e2c2c1 0xb45e964b008f1616 0x03c0e07001e0e0e1 0x901e0703800f0707

def z521 : W := mkw 0xbf589f60ffb096c5 0x25fac4fb07fd84b6 0x7ff81ff1ffe01fff 0xbbffc0ff8fff00ff

def z522 : W := mkw 0x5ff7ffffc40838a4 0x72ffbffffe2041c5 0xdfffffffc00018f0 0x1efffffffe0000c7

def z523 : W := mkw 0x2000040244091d02 0x01000020122048e8 0x0000000000001f00 0x20000000000000f8

def z524 : W := mkw 0x3e001e4037001480 0x01f000f201b800a4 0x7e001ff03f001fef 0x3bf000ff81f800ff

def z525 : W := mkw 0x1f401f6015001080 0x20fa00fb00a80084 0x7fc01ff03d0018ed 0x1bfe00ff81e800c7

def z526 : W := mkw 0x40c36dfec46b7bec 0x02061b6ff6235bdf 0xe7c7ffffc3fffffb 0xff3e3ffffe1fffff

def z527 : W := mkw 0xdffffbfdbb948000 0xfeffffdfeddca400 0xdffffffffc000014 0x0effffffffe00000

def z528 : W := mkw 0x55e753a900634348 0x72af3a9d48031a1a 0x05c7038002e70702 0xe02e381c00173838

def z529 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0x1bf8e0003de0e005 0x80dfc70001ef0700

def z530 : W := mkw 0x0a10ac56c40838a4 0x00508562b62041c5 0xda38fc7fc00018f0 0x1ed1c7e3fe0000c7

def z531 : W := mkw 0x35a7528922c74502 0x99ad3a9449163a28 0x05c7038002e70702 0xe02e381c00173838

def z532 : W := mkw 0x8a18a856d918a8a4 0x0450c542b6c8c545 0x8238e07fc118e0f1 0x1411c703fe08c707

def z533 : W := mkw 0x4083609c00000000 0x02041b04e0000000 0x8007e00e00000000 0x04003f0070000000

def z534 : W := mkw 0x3f2d168b7f9d1d02 0x09f968b45bfce8e8 0xffff1f8fffff1f1f 0xeffff8fc7ffff8f8

def z535 : W := mkw 0xdffffbfd8856c000 0xfeffffdfec42b600 0xdfffffffc01fe010 0x4efffffffe00ff00

def z536 : W := mkw 0x7ffffffdee141402 0x7bffffffef70a0a0 0xdffffffffc000014 0x0effffffffe00000

def z537 : W := mkw 0x4bf7e9fd80000000 0x725fbf4fec000000 0x83ffe07fc0000010 0x041fff03fe000000

def z538 : W := mkw 0x80bec0003bd6c000 0x9c05f60001deb600 0xa03fe0003fffe00f 0xc501ff0001ffff00

def z539 : W := mkw 0xc0dbe1bec87beb6c 0x0606df0df643df5b 0xe7ffe3ffc3fffffb 0xff3fff1ffe1fffff

def z540 : W := mkw 0xca59adfedd39bbec 0x0652cd6ff6e9cddf 0xfa38fffffd18fffd 0x3fd1c7ffffe8c7ff

def z541 : W := mkw 0x1f651be900000000 0x20fb28df48000000 0xdfff1fffc0000010 0x0efff8fffe000000

def z542 : W := mkw 0x40c37bff806b6b68 0x62061bdffc035b5b 0xe7c7ffffc3fffffb 0xff3e3ffffe1fffff

def z543 : W := mkw 0x0182400000c24000 0x900c120000061200 0x01c0000000e00000 0x800e000000070000

def z544 : W := mkw 0x4001209e00092928 0x02000904f0004949 0x0000000e00000000 0x0000000070000000

def z545 : W := mkw 0xbfffdfeb7fffdfc3 0xbdfffeff5bfffefe 0xffffffffffffffff 0xffffffffffffffff

def z546 : W := mkw 0x0000000200080800 0x0000000010004040 0xe000000e00181808 0x0f0000007000c0c0

def z547 : W := mkw 0x00002c56c40838a4 0x00000162b62041c5 0xe200fc7fc118f8f9 0x1f1007e3fe08c7c7

def z548 : W := mkw 0x3f00160037801400 0x01f800b001bc00a0 0x7fc01f803fe01f0f 0xabfe00fc01ff00f8

def z549 : W := mkw 0x3f401f60042016c1 0x21fa00fb002100b6 0x5fc01ff000001fe0 0x3afe00ff800000ff

def z550 : W := mkw 0x404121be00292b68 0x0202090df001495b 0x67c003fe03e01feb 0xbb3e001ff01f00ff

def z551 : W := mkw 0x7f413ffdb7a016c1 0x63fa09ffedbd00b6 0x7fc01fffffe01fff 0xbbfe00ffffff00ff

def z552 : W := mkw 0x74af769f6e5f7d2a 0x0ba57bb4fb72fbe9 0xfc3fff8ffe1fff1e 0x6fe1fffc7ff0fff8

def z553 : W := mkw 0x0000000000424000 0x0000000000021200 0x2000000003ffe00b 0xc1000000001fff00

def z554 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0x58381c7ffc0018f4 0x12c1c0e3ffe000c7

def z555 : W := mkw 0xcadaed76dd7afaec 0x0656d76bb6ebd7d7 0xfbf8fc7ffdf8f8fd 0x9fdfc7e3ffefc7c7

def z556 : W := mkw 0xdfffedfefffffbec 0x9effff6ff7ffffdf 0xffffffffffffffff 0xffffffffffffffff

def z557 : W := mkw 0x5ff7fbff80292b68 0x72ffbfdffc01495b 0xdfffffffc0001ff0 0x3efffffffe0000ff

def z558 : W := mkw 0x60413fffc4091d02 0x630209fffe2048e8 0x40001fffc0001f10 0x220000fffe0000f8

def z559 : W := mkw 0x00400122006b6b68 0x0002000910035b5b 0x67c003f003ffffeb 0xfb3e001f801fffff

def z560 : W := mkw 0x1fb6da4180000000 0x70fdb6d20c000000 0x9ffffc01c0000010 0x0cffffe00e000000

def z561 : W := mkw 0x40c2613400000000 0x02061309a0000000 0x03c0e07000000000 0x001e070380000000

def z562 : W := mkw 0x8a10ac56d508b8a4 0x04508562b6a845c5 0x4200fc7fc100f8f1 0x121007e3fe0807c7

def z563 : W := mkw 0x8a188c40dd109084 0x0450c46206e88484 0xba38fc01fd18e01d 0x0dd1c7e00fe8c700

def z564 : W := mkw 0x3e3dbedfee1d1d02 0x09f1edf6ff70e8e8 0xfe3ffffffe1f1f1e 0x6ff1fffffff0f8f8

def z565 : W := mkw 0x8018a416cc18b824 0x0400c520b660c5c1 0xf838fc0ffc18f81c 0x0fc1c7e07fe0c7c0

def z566 : W := mkw 0x8b9ac00019d2c000 0x945cd60000ce9600 0xbbf8e0003df8e00d 0x8ddfc70001efc700

def z567 : W := mkw 0x803c800008148000 0x9c01e4000040a400 0x0038000000000000 0x0001c00000000000

def z568 : W := mkw 0x800800000856c000 0x8c0040000042b600 0x00000000001fe000 0x400000000000ff00

def z569 : W := mkw 0x1524120100000000 0x70a9209008000000 0x0000000000000000 0x0000000000000000

def z570 : W := mkw 0x00001a4180000000 0x600000d20c000000 0x00001c01c0000010 0x000000e00e000000

def z571 : W := mkw 0x0000201400000000 0x00000100a0000000 0xc200e07e00000000 0x0e100703f0000000

def z572 : W := mkw 0x0b400d6015a012c1 0x205a006b00ad0096 0x7bc01c703de018ed 0x9bde00e381ef00c7

def z573 : W := mkw 0xb4bfd68b6e5fdd02 0x9da5feb45b72fee8 0xfc3fff8ffe1fff1e 0x6fe1fffc7ff0fff8

def z574 : W := mkw 0x0b10884080000000 0x7058844204000000 0x0000000000000000 0x0000000000000000

def z575 : W := mkw 0x342c16016e141402 0x09a160b00b70a0a0 0x7c381f81fe001f1e 0x2be1c0fc0ff000f8

def z576 : W := mkw 0x1ff6db6000000000 0x30ffb6db00000000 0xdffffff000000000 0x0effffff80000000

def z577 : W := mkw 0x1f401b6011a002c1 0x20fa00db008d0016 0x5fc01ff001e000e1 0x9afe00ff800f0007

def z578 : W := mkw 0xbffed3203bf6c641 0xbdfff69901dfb632 0xbfffe3803fffe70f 0xedffff1c01ffff38

def z579 : W := mkw 0x55e773bf006b6b68 0x72af3b9df8035b5b 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z580 : W := mkw 0xbf481f603ff6d6c1 0xadfa40fb01ffb6b6 0x7fc01ff03fffffef 0xfbfe00ff81ffffff

def z581 : W := mkw 0x7ff7ffffb7eb7fe9 0x73ffbffffdbf5bff 0xffffffffffffffff 0xffffffffffffffff

def z582 : W := mkw 0x00401b6000000000 0x200200db00000000 0x40001ff000000000 0x020000ff80000000

def z583 : W := mkw 0x00000002004b6928 0x0000000010025b49 0x00000000001fe000 0x400000000000ff00

def z584 : W := mkw 0x54ef61be2a7f6b68 0x0aa77b0df153fb5b 0xffffe3fe3fffffef 0xffffff1ff1ffffff

def z585 : W := mkw 0x0082400000000000 0x0004120000000000 0x87c7e00000000000 0x0c3e3f0000000000

def z586 : W := mkw 0x342d12892a150502 0x09a168944950a828 0xbc3f03803e1f070e 0x6de1f81c01f0f838

def z587 : W := mkw 0xbf3c9e403f949481 0xbdf9e4f201fca4a4 0x18381c003c000004 0x00c1c0e001e00000

def z588 : W := mkw 0x342c04026e1d1d02 0x09a160201370e8e8 0xbc3f00003e1f1f0e 0x6de1f80001f0f8f8

def z589 : W := mkw 0x142c00002a140000 0x08a160000150a000 0x183800003c000004 0x00c1c00001e00000

def z590 : W := mkw 0x0000000000000000 0x0000000000000000 0x62000070010018e9 0x1b100003800800c7

def z591 : W := mkw 0x0a002c56150838a0 0x00500162b0a841c5 0xfa00fc7e3d18f8ed 0x1fd007e3f1e8c7c7

def z592 : W := mkw 0x2040132000200641 0x2102009900010032 0x0000038000000700 0x2000001c00000038

def z593 : W := mkw 0x346d1feb6e3d1fc3 0x29a368ff5b71e8fe 0xfc3f1ffffe1f1ffe 0x7fe1f8fffff0f8ff

def z594 : W := mkw 0x0a10a85480000000 0x00508542a4000000 0x0200e07000000000 0x0010070380000000

def z595 : W := mkw 0xcbd2e9749100a0a4 0x765e974ba4880505 0x03c0e0700100e0e1 0x101e070380080707

def z596 : W := mkw 0x40c341aa006b4b48 0x02061a0d50035a5a 0xe5c7038e02ff1f0a 0xef2e381c7017f8f8

def z597 : W := mkw 0x202d048b6e1d1d02 0x090168245b70e8e8 0xa03f000ffe1f1f1e 0x6501f8007ff0f8f8

def z598 : W := mkw 0x00000c40c4001084 0x0000006206200084 0x00001c01c0000010 0x000000e00e000000

def z599 : W := mkw 0x0b40096000000000 0x205a004b00000000 0x03c0007000000000 0x001e000380000000

def z600 : W := mkw 0x8b92c00011c2c000 0x945c9600008e1600 0xa7c7e00003ffe00b 0xcd3e3f00001fff00

def z601 : W := mkw 0x8018800008108000 0x0400c40000408400 0x8038e0000018e000 0x0401c7000000c700

def z602 : W := mkw 0x40c361be006b6b68 0x02061b0df0035b5b 0xc007e3fe001fffe0 0x76003f1ff000ffff

def z603 : W := mkw 0x3425168b44091d02 0x01a128b45a2048e8 0xdc3f1f8fc0001f10 0x2ee1f8fc7e0000f8

def z604 : W := mkw 0x0b00000011800000 0x00580000008c0000 0x03c0000001e00001 0x801e0000000f0000

def z605 : W := mkw 0x404121be00292b68 0x0202090df001495b 0xe40703fe021f1fea 0x7f20381ff010f8ff

def z606 : W := mkw 0x342d128b6a1d0d02 0x09a168945b50e868 0x843f038fc21f0712 0x6421f81c7e10f838

def z607 : W := mkw 0x5ff7fbff80082820 0x72ffbfdffc004141 0xffffffffc118f8f9 0x1ffffffffe08c7c7

def z608 : W := mkw 0x7fffffffee7f7f6a 0x7bffffffff73fbfb 0xffffffffffffffff 0xffffffffffffffff

def z609 : W := mkw 0x0000040244081800 0x00000020122040c0 0x40001c0fc0001810 0x020000e07e0000c0

def z610 : W := mkw 0x8a9aec56dd5af8a4 0x0454d762b6ead7c5 0xfffffc7ffffff8ff 0xdfffffe3ffffffc7

def z611 : W := mkw 0x0040012000200240 0x0002000900010012 0x03c0007001e000e1 0x901e0003800f0007

def z612 : W := mkw 0x34401f60262016c1 0x21a200fb013100b6 0x7c001ff03e001fee 0x3be000ff81f000ff

def z613 : W := mkw 0x800800023bffeb68 0x8c00400011dfff5b 0x200000003fffffef 0xf100000001ffffff

def z614 : W := mkw 0x8a18ac54dd10b0a4 0x0450c562a6e88585 0x1a38fc71fd00e0f5 0x10d1c7e38fe80707

def z615 : W := mkw 0x8b9ac0003bd6c000 0x9c5cd60001deb600 0x23c0e0003fffe00f 0xc11e070001ffff00

def z616 : W := mkw 0xbf7dbfffffbdbfe7 0x2dfbedfffffdedff 0xffffffffffffffff 0xffffffffffffffff

def z617 : W := mkw 0x2000160144001402 0x010000b00a2000a0 0x00001c01c0000010 0x000000e00e000000

def z618 : W := mkw 0x2000000022050502 0x0900000001102828 0x0000000002070702 0x6000000000103838

def z619 : W := mkw 0x15ae40002ad64000 0x98ad72000156b200 0xbdff00003eff000e 0xcdeff80001f7f800

def z620 : W := mkw 0x800800024818a824 0x040040001240c541 0x000000000018e000 0x000000000000c700

def z621 : W := mkw 0x8b10800011808000 0x94588400008c0400 0x0000000000000000 0x0000000000000000

def z622 : W := mkw 0x75c373be22eb6f69 0x23ae1b9df1175b7b 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z623 : W := mkw 0x40c37bfd80000000 0x62061bdfec000000 0xc7c7ffffc0000010 0x0e3e3ffffe000000

def z624 : W := mkw 0x1f401b6033800000 0x20fa00db019c0000 0x7fc01ff03fe0000f 0x8bfe00ff81ff0000

def z625 : W := mkw 0x0001008b40090902 0x000008045a004848 0x0000000fc0000010 0x000000007e000000

def z626 : W := mkw 0x5ffffbfdaa140000 0x7affffdfed50a000 0xfffffffffe1f001e 0x4ffffffffff0f800

def z627 : W := mkw 0x3fc25f6037e256c1 0x21fe12fb01bf12b6 0xffc7fff03fffffef 0xfffe3fff81ffffff

def z628 : W := mkw 0x356d17ab6ebd1f43 0x29ab68bd5b75e8fa 0xfdff1f8ffeff1f1e 0xefeff8fc7ff7f8f8

def z629 : W := mkw 0x2040052037a016c1 0x0102002901bd00b6 0x67c003f03fe01fef 0xbb3e001f81ff00ff

def z630 : W := mkw 0x1540132000000000 0x20aa009900000000 0x05c0038000000000 0x002e001c00000000

def z631 : W := mkw 0x346d17ab6e3d1f42 0x09a368bd5b71e8fa 0xffff1fffffff1fff 0xfffff8fffffff8ff

def z632 : W := mkw 0x5fb7e09d80000000 0x52fdbf04ec000000 0x9fffe00fc0000010 0x0cffff007e000000

def z633 : W := mkw 0x8000000011c2c000 0x84000000008e1600 0x0000000001e0e001 0x80000000000f0700

def z634 : W := mkw 0x0000000000200240 0x0000000000010012 0x2000000003e01feb 0xb1000000001f00ff

def z635 : W := mkw 0x3425168926001400 0x01a128b4493000a0 0xfc3f1f8ffe001f1e 0x2fe1f8fc7ff000f8

def z636 : W := mkw 0x3f40132033a00641 0x21fa0099019d0032 0x3fc003803fe0070f 0xa9fe001c01ff0038

def z637 : W := mkw 0x1424000022040000 0x08a1200001102000 0x0407000002070002 0x4020380000103800

def z638 : W := mkw 0x5fc37bfe006b6b68 0x22fe1bdff0035b5b 0xffc7fffe03ffffeb 0xfffe3ffff01fffff

def z639 : W := mkw 0x3540172026a01641 0x21aa00b9013500b2 0x7dc01f803ee01f0e 0xabee00fc01f700f8

def z640 : W := mkw 0xcbd2e13411e2e268 0x965e9709a08f1713 0x03c0e07001e0e0e1 0x901e0703800f0707

def z641 : W := mkw 0x7fef7fff7fff7feb 0x2bff7bfffbfffbff 0xffffffffffffffff 0xffffffffffffffff

def z642 : W := mkw 0x8b9aec56dddaf8a4 0x945cd762b6eed7c5 0xfbf8fc7ffdf8f8fd 0x9fdfc7e3ffefc7c7

def z643 : W := mkw 0x2000040037801481 0x0100002001bc00a4 0x000000003c000004 0x0000000001e00000

def z644 : W := mkw 0xb43db69fee1dbd26 0x0da1edb4ff70ede9 0xfc3fff8ffe1fff1e 0x6fe1fffc7ff0fff8

def z645 : W := mkw 0x0a00084011000080 0x0050004200880004 0x02000070010000e1 0x1010000380080007

def z646 : W := mkw 0xaa19bedfdd19bda6 0x0550cdf6fee8cded 0xfa38fffffd18fffd 0x3fd1c7ffffe8c7ff

def z647 : W := mkw 0x15a6400022c64000 0x98ad320001163200 0xa7c7e00003ffe00b 0xcd3e3f00001fff00

def z648 : W := mkw 0xc0cb65be5d7bfbec 0x06065b2df2ebdfdf 0xe7c7e3fe3fffffef 0xff3e3f1ff1ffffff

def z649 : W := mkw 0x5ff7dbe980000000 0x72ffbedf4c000000 0x1dff1f81c0000010 0x00eff8fc0e000000

def z650 : W := mkw 0x75e753a922a00641 0x73af3a9d49150032 0x05c7038002e00702 0xa02e381c00170038

def z651 : W := mkw 0x7ff7fffd842016c1 0x73ffbfffec2100b6 0xdfffffffc0001ff0 0x3efffffffe0000ff

def z652 : W := mkw 0x200804026e1d1d02 0x090040201370e8e8 0xf8381c0ffe1f1f1e 0x6fc1c0e07ff0f8f8

def z653 : W := mkw 0x9f1880003b908000 0x04f8c40001dc8400 0xbff8e0003ff8e00f 0x8dffc70001ffc700

def z654 : W := mkw 0x2000160004001400 0x010000b0002000a0 0x40001f8000001f00 0x220000fc000000f8

def z655 : W := mkw 0x8a18a856c818a824 0x0450c542b640c541 0xda38fc7fc018e010 0x0ed1c7e3fe00c700

def z656 : W := mkw 0xbfbffedfffdffda6 0x9dfdfff6fffeffed 0xffffffffffffffff 0xffffffffffffffff

def z657 : W := mkw 0x0001008a00090900 0x0000080450004848 0x4000038e00001f00 0x2200001c700000f8

def z658 : W := mkw 0x8a10884091008084 0x0450844204880404 0x0000000000000000 0x0000000000000000

def z659 : W := mkw 0x0001008800000000 0x0000080440000000 0xc407038e00000000 0x0e20381c70000000

def z660 : W := mkw 0xfffffffdbff6d6c1 0xffffffffedffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z661 : W := mkw 0x40c361be004b6928 0x02061b0df0025b49 0xc7c7e3fe001fe000 0x4e3e3f1ff000ff00

def z662 : W := mkw 0x1f2c00003b940000 0x08f9600001dca000 0xbfff00003fff000f 0xcdfff80001fff800

def z663 : W := mkw 0xcabfecdfdd18b8a4 0x5655ff66fee8c5c5 0xfa3ffc7ffd18f8fd 0x1fd1ffe3ffe8c7c7

def z664 : W := mkw 0x35e6532022e64641 0xb9af329901173232 0x05c7038002e70702 0xe02e381c00173838

def z665 : W := mkw 0x342c16036e1d1d02 0x09a160b01b70e8e8 0x38381c01fe1f1f1e 0x61c1c0e00ff0f8f8

def z666 : W := mkw 0x0b92c00000000000 0x105c960000000000 0x03c0e00000000000 0x001e070000000000

def z667 : W := mkw 0x2001128900010502 0x0100089448000828 0x0000038000000700 0x2000001c00000038

def z668 : W := mkw 0x74bff69fee1d1d02 0x5ba5ffb4ff70e8e8 0xfc3fff8ffe1f1f1e 0x6fe1fffc7ff0f8f8

def z669 : W := mkw 0x0140012000a00241 0x200a000900050012 0x01c0000000e00000 0x800e000000070000

def z670 : W := mkw 0x41c2412000000000 0x720e120900000000 0x01c0000000000000 0x000e000000000000

def z671 : W := mkw 0x142c04026e1c1800 0x08a160201370e0c0 0xfc3f1c0ffe1f181e 0x4fe1f8e07ff0f8c0

def z672 : W := mkw 0x0034800180000000 0x5001a4000c000000 0x00380001c0000010 0x0001c0000e000000

def z673 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0x1dc01f803ee00706 0xa0ee00fc01f70038

def z674 : W := mkw 0x1425128900000000 0x00a1289448000000 0x0407038000000000 0x0020381c00000000

def z675 : W := mkw 0x342c16016e141402 0x09a160b00b70a0a0 0xbc3f1c01fe1f001e 0x4de1f8e00ff0f800

def z676 : W := mkw 0x7fd2ff74b7a016c1 0x73fe97fba5bd00b6 0x7fc0fff03fe01fef 0xbbfe07ff81ff00ff

def z677 : W := mkw 0x4bc369fe11eb6be9 0x225e1b4ff08f5b5f 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z678 : W := mkw 0x142d008b6a1d0902 0x08a168045b50e848 0xbc3f000ffe1f001e 0x4de1f8007ff0f800

def z679 : W := mkw 0x40ef61bf487f6b6a 0x0a077b0dfa43fb5b 0xe7ffe3ffc3fffffb 0xff3fff1ffe1fffff

def z680 : W := mkw 0x0b40096011a002c1 0x205a004b008d0016 0x67c003f003e01feb 0xbb3e001f801f00ff

def z681 : W := mkw 0xbfd2df6037e2d6c1 0xb5fe96fb01bf16b6 0x7fc0fff03fe0ffef 0xbbfe07ff81ff07ff

def z682 : W := mkw 0x800800003b948000 0x8c00400001dca400 0x000000003c000004 0x0000000001e00000

def z683 : W := mkw 0x9ffec1203bf6c240 0x9cfff60901dfb612 0xffffe3f03fffffef 0xffffff1f81ffffff

def z684 : W := mkw 0x0000201600082820 0x00000100b0004141 0x8000e00e0018e000 0x040007007000c700

def z685 : W := mkw 0x00a6400000464000 0x9805320000023200 0x0007000000070000 0x4000380000003800

def z686 : W := mkw 0x55e753a922c64000 0xfaaf3a9d49163200 0x05c7038002e70002 0xc02e381c00173800

def z687 : W := mkw 0x40c361bc00200240 0x02061b0de0010012 0xe7c7e3fe03e01feb 0xbf3e3f1ff01f00ff

def z688 : W := mkw 0x4040297480000000 0x6202014ba4000000 0x0000007000000000 0x0000000380000000

def z689 : W := mkw 0x0040012000200240 0x0002000900010012 0x400003f000001fe0 0x3200001f800000ff

def z690 : W := mkw 0x74c377be266b7f68 0x03a61bbdf1335bfb 0xffc7fffe3fffffef 0xfffe3ffff1ffffff

def z691 : W := mkw 0x8bbec00019d6c000 0x9c5df60000ceb600 0x83ffe00001ffe001 0xc41fff00000fff00

def z692 : W := mkw 0x942c00003bd6c000 0x8ca1600001deb600 0xbc3f00003fffe00f 0xcde1f80001ffff00

def z693 : W := mkw 0x5fc361be33eb6b68 0x02fe1b0df19f5b5b 0xffc7e3fe3fffffef 0xfffe3f1ff1ffffff

def z694 : W := mkw 0x8a18a016d918a824 0x0450c500b6c8c541 0xba38e00ffd18e01d 0x0dd1c7007fe8c700

def z695 : W := mkw 0x1fb6c00000424000 0x10fdb60000021200 0xbfffe00003ffe00b 0xcdffff00001fff00

def z696 : W := mkw 0x40c361be006b6b68 0x02061b0df0035b5b 0x43c0e3fe01e0ffe1 0xb21e071ff00f07ff

def z697 : W := mkw 0x5fc37bfc00000000 0x22fe1bdfe0000000 0xdfc7fffe00000000 0x0efe3ffff0000000

def z698 : W := mkw 0x0b00084011800081 0x20580042008c0004 0x0000000000000000 0x0000000000000000

def z699 : W := mkw 0x3401168b66091d02 0x01a008b45b3048e8 0x7c001f8ffe001f1e 0x2be000fc7ff000f8

def z700 : W := mkw 0x55f7f3bd80000000 0x72afbf9dec000000 0x85ffe38fc0000010 0x042fff1c7e000000

def z701 : W := mkw 0x2009168b4c191d02 0x010048b45a60c8e8 0xf8381f8ffc181f1c 0x2fc1c0fc7fe0c0f8

def z702 : W := mkw 0x00400960002002c1 0x2002004b00010016 0x00000070000000e0 0x1000000380000007

def z703 : W := mkw 0x75ef57ab6e1d1d02 0x7baf7abd5b70e8e8 0xfdff1f8ffe1f1f1e 0x6feff8fc7ff0f8f8

def z704 : W := mkw 0x3400160026001400 0x01a000b0013000a0 0x18001c003c000004 0x00c000e001e00000

def z705 : W := mkw 0x8010a0148000a024 0x04008500a4000501 0x0000e0000000e000 0x0000070000000700

def z706 : W := mkw 0xdfffc1a83bf7c348 0x9efffe0d41dfbe1a 0xbfffe3803fffe70f 0xedffff1c01ffff38

def z707 : W := mkw 0x3f651be922a50743 0x29fb28df4915283a 0xdfff1fffc2e70712 0xeefff8fffe173838

def z708 : W := mkw 0xaa18ac56ff1dbda6 0x0d50c562b7f8eded 0x2200e0703f1fffef 0x7110070381f8ffff

def z709 : W := mkw 0x9fb6e85491c2e0a4 0x94fdb742a48e1705 0xdffffc7fc1e0e0f1 0x9effffe3fe0f0707

def z710 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0xd838fc7ffc18f8f4 0x16c1c7e3ffe0c7c7

def z711 : W := mkw 0x7f837ede37cb7da9 0x23fc1bf6f1be5bed 0x9807fc0e3c1fe004 0x44c03fe071e0ff00

def z712 : W := mkw 0x1f251ac900000000 0x20f928d648000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z713 : W := mkw 0xb558b336eab8ae65 0x25aac599b755c573 0x85f8e38fc2f8e712 0xa42fc71c7e17c738

def z714 : W := mkw 0x202d048b6e1d1d02 0x090168245b70e8e8 0x200700003e1f1f0e 0x6100380001f0f8f8

def z715 : W := mkw 0x8a0804025d18b8a4 0x0450402012e8c5c5 0x3a0000003d18f8ed 0x19d0000001e8c7c7

def z716 : W := mkw 0xa0fedf600c76d6c1 0xbd07f6fb0063b6b6 0xc03ffff0001fffe0 0x7601ffff8000ffff

def z717 : W := mkw 0x000804024c183820 0x000040201260c1c1 0x200000003d18f8ed 0x1100000001e8c7c7

def z718 : W := mkw 0xb54817227fb8bee5 0x25aa40b913fdc5f7 0x25c003803ff8ffef 0xb12e001c01ffc7ff

def z719 : W := mkw 0x3f401f61b7a016c1 0x61fa00fb0dbd00b6 0x7fc01ff1ffe01fff 0xbbfe00ff8fff00ff

def z720 : W := mkw 0xcbdaed76dd18b8a4 0x765ed76bb6e8c5c5 0x23c0e0703d18f8ed 0x111e070381e8c7c7

def z721 : W := mkw 0x000804026e1c1800 0x080040201370e0c0 0x200000003e1f180e 0x4100000001f0f8c0

def z722 : W := mkw 0x604125be44293f6a 0x0302092df22149fb 0x400003fe00001fe0 0x3200001ff00000ff

def z723 : W := mkw 0x5ff7fbfd80636368 0x72ffbfdfec031b1b 0xdfffffffc3e7e7f3 0xfefffffffe1f3f3f

def z724 : W := mkw 0x80082c56dd18b8a4 0x04004162b6e8c5c5 0x200000703d18f8ed 0x1100000381e8c7c7

def z725 : W := mkw 0x80bec0003bd6c000 0x9c05f60001deb600 0xa7ffe0003fffe00f 0xcd3fff0001ffff00

def z726 : W := mkw 0x1f349a4180000000 0x70f9a4d20c000000 0xd8381c0fc0000010 0x0ec1c0e07e000000

def z727 : W := mkw 0x3409168a6e191d00 0x01a048b45370c8e8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z728 : W := mkw 0x7ff7fbfda2800401 0x73ffbfdfed140020 0xdfffffffc0000010 0x0efffffffe000000

def z729 : W := mkw 0x0b6d09eb59bd0bc3 0x285b684f5acde85e 0x83ff007fc1ff00f1 0xd41ff803fe0ff807

def z730 : W := mkw 0x74ee77356e76766a 0x0ba773b9ab73b3b3 0x1bf8fc71fde0e0f5 0x90dfc7e38fef0707

def z731 : W := mkw 0x1424000000000000 0x00a1200000000000 0xdc3f1c0fc0000010 0x0ee1f8e07e000000

def z732 : W := mkw 0x204805226e3d1f42 0x090240291371e8fa 0x67c003f03fff1fef 0xfb3e001f81fff8ff

def z733 : W := mkw 0x7ff7fbfda267474a 0x7bffbfdfed133a3a 0xdfffffffc2e70712 0xeefffffffe173838

def z734 : W := mkw 0x9fbec840bbd6c084 0x9cfdf64205deb604 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z735 : W := mkw 0xc0bfe09ec85fe92c 0x9e05ff04f642ff49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z736 : W := mkw 0x3f401f6026201640 0x21fa00fb013100b2 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z737 : W := mkw 0x3540172026a01641 0x21aa00b9013500b2 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z738 : W := mkw 0x35ae44026edf5d02 0x99ad72201376fae8 0x25c700003eff1f0e 0xe12e380001f7f8f8

def z739 : W := mkw 0x3f509f60b7a016c1 0x21fa84fb05bd00b6 0x7ff81ff1ffe01fff 0xbbffc0ff8fff00ff

def z740 : W := mkw 0x5ff7fbfd80424000 0x72ffbfdfec021200 0xdfffffffc2e70012 0xcefffffffe173800

def z741 : W := mkw 0x200804027fff7feb 0x0900402013fffbff 0x200000003fffffef 0xf100000001ffffff

def z742 : W := mkw 0xdff7fbfd91a0a2e5 0x76ffbfdfec8d0517 0xdfffffffc1e0e0f1 0x9efffffffe0f0707

def z743 : W := mkw 0x1425128900010100 0x00a1289448000808 0xdc3f1f8fc2070712 0x6ee1f8fc7e103838

def z744 : W := mkw 0x0a40012011200240 0x0052000900890012 0x7fc003f03fe01fef 0xbbfe001f81ff00ff

def z745 : W := mkw 0x1f759be980000000 0x70fbacdf4c000000 0xdfff1fffc0000010 0x0efff8fffe000000

def z746 : W := mkw 0x35401f6037a016c1 0x21aa00fb01bd00b6 0x65c01ff03fe01fef 0xb32e00ff81ff00ff

def z747 : W := mkw 0xd5ef57ab5d18b8a4 0x76af7abd5ae8c5c5 0x25c703803d18f8ed 0x112e381c01e8c7c7

def z748 : W := mkw 0x200804026edf5d02 0x890040201376fae8 0x200000003eff1f0e 0xe100000001f7f8f8

def z749 : W := mkw 0xc0bfe09fc85fe92e 0x0e05ff04fe42ff49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z750 : W := mkw 0xb42d168b6e1dbd26 0x0da168b45b70ede9 0xfc3f1f8ffe1fff1e 0x6fe1f8fc7ff0fff8

def z751 : W := mkw 0x5ff7fbfda2800000 0x72ffbfdfed140000 0xdfffffffc2e00012 0x8efffffffe170000

def z752 : W := mkw 0x8a18a4165d18b820 0x0450c520b2e8c5c1 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z753 : W := mkw 0x40c361be006b6b68 0x02061b0df0035b5b 0x27c7e3f003ffffeb 0xf13e3f1f801fffff

def z754 : W := mkw 0x0001128900000000 0x0000089448000000 0xd8381f8fc0000010 0x0ec1c0fc7e000000

def z755 : W := mkw 0x3f641f6037a016c1 0x21fb20fb01bd00b6 0xffff1ff03fe01fef 0xbffff8ff81ff00ff

def z756 : W := mkw 0x40b7e09d80000000 0x5205bf04ec000000 0xd83ffc0fc0000010 0x0ec1ffe07e000000

def z757 : W := mkw 0x1fb7fadd80000000 0x10fdbfd6ec000000 0xdfffffffc0000010 0x0efffffffe000000

def z758 : W := mkw 0x0ab6e85480000000 0x1055b742a4000000 0xda3ffc7fc0000010 0x0ed1ffe3fe000000

def z759 : W := mkw 0x3f509f60b7a016c1 0x71fa84fb05bd00b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z760 : W := mkw 0x356513a922a00641 0x21ab289d49150032 0xddff1f8fc2e00712 0xaeeff8fc7e170038

def z761 : W := mkw 0xaa18ac56dd19bda6 0x0550c562b6e8cded 0xfa38fc7ffd18fffd 0x3fd1c7e3ffe8c7ff

def z762 : W := mkw 0x800804025d38bae4 0x0400402012e9c5d7 0x200000003ff8ffef 0xb100000001ffc7ff

def z763 : W := mkw 0x1f10ba5480000000 0x20f885d2a4000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z764 : W := mkw 0x1425128922000000 0x00a1289449100000 0xfc3f1f8ffe00001e 0x0fe1f8fc7ff00000

def z765 : W := mkw 0x5ff6fb7580000000 0x72ffb7dbac000000 0xdbf8fc7fc0000010 0x0edfc7e3fe000000

def z766 : W := mkw 0x5ff7fbfd80c24000 0xf2ffbfdfec061200 0xdfffffffc0e00010 0x8efffffffe070000

def z767 : W := mkw 0x0a92e85480000000 0x00549742a4000000 0xdffffc7fc0000010 0x0effffe3fe000000

def z768 : W := mkw 0x15a66c56e6ce78a4 0x98ad3362b73673c5 0x45c71c7fc2e718f2 0xd22e38e3fe1738c7

def z769 : W := mkw 0x8a18a8549910a0a4 0x0450c542a4c88505 0xfa38fc7ffd18e0fd 0x1fd1c7e3ffe8c707

def z770 : W := mkw 0x352d168b6e9d1d02 0x09a968b45b74e8e8 0xfdff1f8ffeff1f1e 0xefeff8fc7ff7f8f8

def z771 : W := mkw 0x1f25128933800000 0x00f92894499c0000 0xffff1f8fffe0001f 0x8ffff8fc7fff0000

def z772 : W := mkw 0x342d168b6e1d3da6 0x09a168b45b70e9ed 0xfc3f1f8ffe1f1ffe 0x7fe1f8fc7ff0f8ff

def z773 : W := mkw 0xc0493bfdbbd6c000 0xee0249dfeddeb600 0x60001fffffffe01f 0xc30000ffffffff00

def z774 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0xfff81fffffe01fff 0xbfffc0ffffff00ff

def z775 : W := mkw 0x000804024c1d1902 0x080040201260e8c8 0x200000003c1f180c 0x4100000001e0f8c0

def z776 : W := mkw 0x9fbec8403bd6c000 0x9cfdf64201deb600 0xfffffc703fffe00f 0xcfffffe381ffff00

def z777 : W := mkw 0x5ff7fbfd80634348 0x72ffbfdfec031a1a 0xffffffffc3ffe71b 0xeffffffffe1fff38

def z778 : W := mkw 0xab58ad76ffb8bee5 0x255ac56bb7fdc5f7 0x23c0e0703ff8ffef 0xb11e070381ffc7ff

def z779 : W := mkw 0x1435928980000000 0x50a1ac944c000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z780 : W := mkw 0xa00804027fffff6a 0x8d00402013fffffb 0x200000003fffffef 0xf100000001ffffff

def z781 : W := mkw 0x2040052026201640 0x01020029013100b2 0x67c003f03fe01fef 0xbb3e001f81ff00ff

def z782 : W := mkw 0x5ff7fbfd80624240 0x72ffbfdfec031212 0xffffffffc3fffffb 0xfffffffffe1fffff

def z783 : W := mkw 0x1425128900000000 0x00a1289448000000 0xfc3f1f8fc2001f1a 0x2fe1f8fc7e1000f8

def z784 : W := mkw 0xbf3c9e40ff949485 0xbdf9e4f207fca4a4 0x18381c01fc000014 0x00c1c0e00fe00000

def z785 : W := mkw 0xa00804027f1d9d86 0x0d00402013f8ecec 0x200000003e1f1f0e 0x6100000001f0f8f8

def z786 : W := mkw 0x55e773bd00000000 0x72af3b9de8000000 0xdfffffffc0000010 0x0efffffffe000000

def z787 : W := mkw 0x0a34a85580000000 0x5051a542ac000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z788 : W := mkw 0xa00804027ffefee5 0x8d00402013fff7f7 0x200000003fffffef 0xf100000001ffffff

def z789 : W := mkw 0x800804027ffffbec 0x8c00402013ffffdf 0x200000003fffffef 0xf100000001ffffff

def z790 : W := mkw 0x15ae40002ad64000 0x98ad72000156b200 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z791 : W := mkw 0x6bdaed76ee1d1d02 0x7b5ed76bb770e8e8 0x23c0e0703e1f1f0e 0x611e070381f0f8f8

def z792 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0x5a38fc7ffd00f8f5 0x12d1c7e3ffe807c7

def z793 : W := mkw 0x40c361be006b6b68 0x02061b0df0035b5b 0xffffffffc3fffffb 0xfffffffffe1fffff

def z794 : W := mkw 0x2009048a6e1d1d02 0x090048245370e8e8 0x240703803e1f1f0e 0x6120381c01f0f8f8

def z795 : W := mkw 0x808a40001952c000 0x0404520000ca9600 0xa7c7e0003fffe00f 0xcd3e3f0001ffff00

def z796 : W := mkw 0xbf3c9e41ff949487 0x2df9e4f20ffca4a4 0x18381c01fc000014 0x00c1c0e00fe00000

def z797 : W := mkw 0x5fb7fadd80000000 0x72fdbfd6ec000000 0xdc3fff8fc0000010 0x0ee1fffc7e000000

def z798 : W := mkw 0x8bbec0003bd6c000 0x9c5df60001deb600 0xa3ffe0003fffe00f 0xc51fff0001ffff00

def z799 : W := mkw 0x1f359ac980000000 0x70f9acd64c000000 0x58381f8fc0000010 0x02c1c0fc7e000000

def z800 : W := mkw 0xa00804025d19bda6 0x0500402012e8cded 0x200000003d18ffed 0x3100000001e8c7ff

def z801 : W := mkw 0xdff7fbfd9162e2ec 0x76ffbfdfec8b1717 0xdfffffffc1e0e0f1 0x9efffffffe0f0707

def z802 : W := mkw 0x9f8a40003bd6c000 0x8cfc520001deb600 0xbfc7e0003fffe00f 0xcdfe3f0001ffff00

def z803 : W := mkw 0x0082400033c24000 0x00041200019e1200 0xa7c7e0003fffe00f 0xcd3e3f0001ffff00

def z804 : W := mkw 0x5ff7f3bd00000000 0x12ffbf9de8000000 0xdfffffffc0000010 0x0efffffffe000000

def z805 : W := mkw 0x0a11badd80000000 0x00508dd6ec000000 0xda38ffffc0000010 0x0ed1c7fffe000000

def z806 : W := mkw 0x0b10a85480000000 0x70588542a4000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z807 : W := mkw 0x200804026e1d1d02 0x090040201370e8e8 0x000000003c001f04 0x2000000001e000f8

def z808 : W := mkw 0x4af7e9fd80000000 0x5257bf4fec000000 0xdfffffffc0000010 0x0efffffffe000000

def z809 : W := mkw 0x7ff7fbfda2000400 0x73ffbfdfed100020 0xdfffffffc2000712 0x2efffffffe100038

def z810 : W := mkw 0xc0ca65365d7afaec 0x06065329b2ebd7d7 0x23c0e0703df8f8ed 0x911e070381efc7c7

def z811 : W := mkw 0x1fae40003bd64000 0x08fd720001deb200 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z812 : W := mkw 0x54f7fbfd80000000 0x72a7bfdfec000000 0xdc3fffffc0000010 0x0ee1fffffe000000

def z813 : W := mkw 0x1fb6c00000000000 0x10fdb60000000000 0xdffffc0fc0000010 0x0effffe07e000000

def z814 : W := mkw 0x4ad3fbfd80000000 0x62569fdfec000000 0xdfffffffc0000010 0x0efffffffe000000

def z815 : W := mkw 0x356d17ab7fbd1fc3 0x29ab68bd5bfde8fe 0x25c703803fff1fef 0xf12e381c01fff8ff

def z816 : W := mkw 0x95bec0003bd6c000 0x9cadf60001deb600 0xa5ffe0003fffe00f 0xc52fff0001ffff00

def z817 : W := mkw 0x5f51bbfd80000000 0x62fa8ddfec000000 0xdff8ffffc0000010 0x0effc7fffe000000

def z818 : W := mkw 0x342d168b6e1d3d22 0x09a168b45b70e9e9 0xfc3f1f8fff1fffff 0x7fe1f8fc7ff8ffff

def z819 : W := mkw 0xa00804027f18bca4 0x0500402013f8c5e5 0x200000003f18ffef 0x3100000001f8c7ff

def z820 : W := mkw 0x75e753a922e7474a 0x9baf3a9d49173a3a 0x05c7038002e70702 0xe02e381c00173838

def z821 : W := mkw 0x342c16026e1c1c00 0x09a160b01370e0e0 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z822 : W := mkw 0x5ff7fbfd80464000 0xfaffbfdfec023200 0xdfffffffc0070010 0x4efffffffe003800

def z823 : W := mkw 0x142d168b4c191900 0x00a168b45a60c8c8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z824 : W := mkw 0xa00804027fffdfc3 0x8d00402013fffefe 0x200000003fffffef 0xf100000001ffffff

def z825 : W := mkw 0x8a188c425d189880 0x0450c46212e8c4c4 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z826 : W := mkw 0x8a18a8569918a820 0x0450c542b4c8c541 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z827 : W := mkw 0x3425168926051502 0x09a128b4493028a8 0xfc3f1f8ffe071f1e 0x6fe1f8fc7ff038f8

def z828 : W := mkw 0x2b400d6037a016c1 0x215a006b01bd00b6 0x67c003f03fe01fef 0xbb3e001f81ff00ff

def z829 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0x9dffff8fc0000010 0x04effffc7e000000

def z830 : W := mkw 0xbe35baddb305a5a6 0x0df1add6ed982d2d 0x0607e3f00307e7e3 0x70303f1f80183f3f

def z831 : W := mkw 0x200804026e3d1fc3 0x090040201371e8fe 0x200000003e1f1fee 0x7100000001f0f8ff

def z832 : W := mkw 0x1f349a43806b6b68 0x70f9a4d21c035b5b 0x38381c01c3fffffb 0xf1c1c0e00e1fffff

def z833 : W := mkw 0x8018a416dd18b8a4 0x0400c520b6e8c5c5 0x2000e0003d18f8ed 0x1100070001e8c7c7

def z834 : W := mkw 0x5ff7fbfd91800000 0x72ffbfdfec8c0000 0xdfffffffc1e00011 0x8efffffffe0f0000

def z835 : W := mkw 0x000804024c191900 0x000040201260c8c8 0x200000003e1f1f0e 0x6100000001f0f8f8

def z836 : W := mkw 0x40c341a800634348 0x02061a0d40031a1a 0xe7c7e3f003ffffeb 0xff3e3f1f801fffff

def z837 : W := mkw 0x352d168b6e9d1d02 0x99a968b45b74e8e8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z838 : W := mkw 0x1e35928900000000 0x00f1ac9448000000 0xde3fff8fc0000010 0x0ef1fffc7e000000

def z839 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0xfffffc0fffffe01f 0xcfffffe07fffff00

def z840 : W := mkw 0x75e753a922e34749 0x73af3a9d49171a3a 0x05c7038002e70702 0xe02e381c00173838

def z841 : W := mkw 0x5ff7fbfdb3800000 0x72ffbfdfed9c0000 0xdffffffffc000014 0x0effffffffe00000

def z842 : W := mkw 0x95ae40003bd6c000 0x9cad720001deb600 0xa7c7e0003fffe00f 0xcd3e3f0001ffff00

def z843 : W := mkw 0x9fb7d28911c2c000 0x94fdbe94488e1600 0xdfffff8fc1e0e011 0x8efffffc7e0f0700

def z844 : W := mkw 0x3425128922040402 0x09a1289449102020 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z845 : W := mkw 0x4bf7e9fd80000000 0x725fbf4fec000000 0xdbfffc7fc0000010 0x0edfffe3fe000000

def z846 : W := mkw 0x74e773bd2267474a 0x0ba73b9de9133a3a 0xdfffffffc2e70712 0xeefffffffe173838

def z847 : W := mkw 0x60413fff84293fe9 0x630209fffc2149ff 0x40001fffc0001ff0 0x320000fffe0000ff

def z848 : W := mkw 0xcadbcde8dd73d3cc 0x0656de6f46eb9e9e 0x1dff1f81fee70716 0xe0eff8fc0ff73838

def z849 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0xfe3ffc7fff1ff8ff 0x5ff1ffe3fff8ffc7

def z850 : W := mkw 0x800804025d7afaec 0x0400402012ebd7d7 0x200000003df8f8ed 0x9100000001efc7c7

def z851 : W := mkw 0x208a44026e5f5d02 0x090452201372fae8 0xa7c7e0003fffff0f 0xed3e3f0001fffff8

def z852 : W := mkw 0x800804025d18b8a4 0x0400402012e8c5c5 0xa200e0003d18f8ed 0x1d10070001e8c7c7

def z853 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0xd83fffffc0000010 0x06c1fffffe000000

def z854 : W := mkw 0x00082c56cc1838a4 0x00004162b660c1c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z855 : W := mkw 0x3f509f6037a016c1 0x21fa84fb01bd00b6 0xfff8fff03fe01fef 0xbfffc7ff81ff00ff

def z856 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0x5dc01ff03ee01fe6 0xb2ee00ff81f700ff

def z857 : W := mkw 0x9fbec840bbd6c000 0x9cfdf64205deb600 0xbffffc01ffffe01f 0xcdffffe00fffff00

def z858 : W := mkw 0x60ca65366e7f7f6a 0x0b065329b373fbfb 0x23c0e0703fffffef 0xf11e070381ffffff

def z859 : W := mkw 0x95ae44027fdef8a4 0x9cad722013fef7c5 0x25c700003ffff8ef 0xd12e380001ffffc7

def z860 : W := mkw 0x800804025db8bae5 0x0400402012edc5d7 0x200000003df8f8ed 0x9100000001efc7c7

def z861 : W := mkw 0x5f75bbfd80000000 0x72fbaddfec000000 0xdc3f1fffc0000010 0x0ee1f8fffe000000

def z862 : W := mkw 0xab93d68b55cbdd02 0x955c9eb45aae5ee8 0x43c0ff8fc1e0ff11 0xa21e07fc7e0f07f8

def z863 : W := mkw 0x1425128900000000 0x00a1289448000000 0xfc3f1f8fc21f001a 0x4fe1f8fc7e10f800

def z864 : W := mkw 0x60b7e49db7a016c1 0x5305bf24edbd00b6 0xa03fe00fffe01fff 0xb501ff007fff00ff

def z865 : W := mkw 0xa00804026e1dbd26 0x0d0040201370ede9 0x200000003e1fff0e 0x6100000001f0fff8

def z866 : W := mkw 0xdff7fbfd91008000 0x76ffbfdfec880400 0xdfffffffc100e011 0x0efffffffe080700

def z867 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0x9dffe0003effe006 0xc4efff0001f7ff00

def z868 : W := mkw 0x5f35badd80000000 0x72f9add6ec000000 0x18381c0fc0000010 0x00c1c0e07e000000

def z869 : W := mkw 0xc08b609e485be92c 0x06045b04f242df49 0x8007e00e001fe000 0x44003f007000ff00

def z870 : W := mkw 0x1424120100000000 0x00a1209008000000 0xd8381c0fc0000010 0x0ec1c0e07e000000

def z871 : W := mkw 0x3f641f6037a416c1 0xb9fb20fb01bd20b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z872 : W := mkw 0xdff7fbfd8042c000 0xf6ffbfdfec021600 0xdfffffffc000e010 0x0efffffffe000700

def z873 : W := mkw 0x5fb7f29d80000000 0x52fdbf94ec000000 0xdfffff8fc0000010 0x0efffffc7e000000

def z874 : W := mkw 0x8a18ac56dd19b9a4 0x0450c562b6e8cdcd 0xfa38fc7fff1fffff 0x7fd1c7e3fff8ffff

def z875 : W := mkw 0x5ff7fbfd80434108 0x72ffbfdfec021a08 0xdfffffffc0070010 0x4efffffffe003800

def z876 : W := mkw 0x008a40002a564000 0x080452000152b200 0xa7c7e0003fffe00f 0xcd3e3f0001ffff00

def z877 : W := mkw 0x200804026e1d1d02 0x090040201370e8e8 0x000000003c1f0004 0x4000000001e0f800

def z878 : W := mkw 0x54e753a900634348 0x02a73a9d48031a1a 0xddff1f8fc2e70712 0xeeeff8fc7e173838

def z879 : W := mkw 0x5ff7fbfdb3a002c1 0x72ffbfdfed9d0016 0xffffffffffe000ff 0x9fffffffffff0007

def z880 : W := mkw 0x9fbed2013bd6c000 0xfcfdf69009deb600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z881 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0xffc71ff03fff1fef 0xfffe38ff81fff8ff

def z882 : W := mkw 0x8a18ac54dd10b0a4 0x0450c562a6e88585 0xda38fc7ffd00e0f5 0x1ed1c7e3ffe80707

def z883 : W := mkw 0x15a7528900000000 0x10ad3a9448000000 0xddff1f8fc0000010 0x0eeff8fc7e000000

def z884 : W := mkw 0x5ff7fbfd80050102 0x7affbfdfec002808 0xdfffffffc0070010 0x4efffffffe003800

def z885 : W := mkw 0x7ff7fbfd80010502 0x73ffbfdfec000828 0xdfffffffc0000710 0x2efffffffe000038

def z886 : W := mkw 0x40b7e8dd80000000 0x5205bf46ec000000 0xc03ffc7fc0000010 0x0601ffe3fe000000

def z887 : W := mkw 0x54f7f3bd80000000 0x52a7bf9dec000000 0xdfffffffc0000010 0x0efffffffe000000

def z888 : W := mkw 0x95bec0002ad6c000 0x9cadf6000156b600 0xbdffe0003effe00e 0xcdefff0001f7ff00

def z889 : W := mkw 0x3f641f6037a416c1 0x29fb20fb01bd20b6 0x7fc71ff03fe71fef 0xfbfe38ff81ff38ff

def z890 : W := mkw 0x146513a900000000 0x00a3289d48000000 0xdfff1fffc0000010 0x0efff8fffe000000

def z891 : W := mkw 0x3425128922000400 0x01a1289449100020 0xdc3f1f8fc2000712 0x2ee1f8fc7e100038

def z892 : W := mkw 0xc0bfe09fc85be92c 0x5605ff04fe42df49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z893 : W := mkw 0x5ef7fbfd80000000 0x02f7bfdfec000000 0xdfffffffc0000010 0x0efffffffe000000

def z894 : W := mkw 0x342d16896e151502 0x09a168b44b70a8a8 0xdc3f1f8ffe070716 0x6ee1f8fc7ff03838

def z895 : W := mkw 0x40bfe09fc85f692a 0x5a05ff04fe42fb49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z896 : W := mkw 0x146513a900200240 0x00a3289d48010012 0xffff1fffc3e01ffb 0xbffff8fffe1f00ff

def z897 : W := mkw 0xc0cb45aa5d7bfbec 0x06065a2d52ebdfdf 0x25c703803fffffef 0xf12e381c01ffffff

def z898 : W := mkw 0x1f651be911a002c1 0x20fb28df488d0016 0xdfff1fffc1e000f1 0x9efff8fffe0f0007

def z899 : W := mkw 0x800804025d189884 0x0400402012e8c4c4 0x200000003c18180c 0x0100000001e0c0c0

def z900 : W := mkw 0x1525128900000000 0x70a9289448000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z901 : W := mkw 0x200804026e1d1d02 0x090040201370e8e8 0xa40700003e1f1f0e 0x6d20380001f0f8f8

def z902 : W := mkw 0x604137be04293f68 0x030209bdf02149fb 0x40001ffe00001fe0 0x320000fff00000ff

def z903 : W := mkw 0x7ff7fbfda2040402 0x7bffbfdfed102020 0xdfffffffc0000010 0x0efffffffe000000

def z904 : W := mkw 0x200804024c1d1d02 0x090040201260e8e8 0x00000000001f1f00 0x600000000000f8f8

def z905 : W := mkw 0xdff7fbfdb3c2c000 0xf6ffbfdfed9e1600 0xffffffffffe0e01f 0x8fffffffffff0700

def z906 : W := mkw 0x200804027f9d1d83 0x0900402013fce8ec 0x200000003e1f1f0e 0x6100000001f0f8f8

def z907 : W := mkw 0x0a10a85480000000 0x00508542a4000000 0x58381c7fc0000010 0x02c1c0e3fe000000

def z908 : W := mkw 0x342c04026e1d1d02 0x09a160201370e8e8 0x240700003e1f1f0e 0x6120380001f0f8f8

def z909 : W := mkw 0x1f401b6000000000 0x20fa00db00000000 0xdff81fffc0000010 0x0effc0fffe000000

def z910 : W := mkw 0x0a10ba5580000000 0x605085d2ac000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z911 : W := mkw 0x546513a900000000 0x62a3289d48000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z912 : W := mkw 0x1e34ba5580000000 0x00f1a5d2ac000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z913 : W := mkw 0x200804026e1c1c02 0x090040201370e0e0 0x200000003c18180c 0x0100000001e0c0c0

def z914 : W := mkw 0x14651be900000000 0x20a328df48000000 0xdc3f1fffc0000010 0x0ee1f8fffe000000

def z915 : W := mkw 0x352d168b6e1d1d02 0x79a968b45b70e8e8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z916 : W := mkw 0x9fbed2003bd6c000 0x9cfdf69001deb600 0xffffff803fffe00f 0xcffffffc01ffff00

def z917 : W := mkw 0x40b7fadd80000000 0x7205bfd6ec000000 0x803ffc0fc0000010 0x0401ffe07e000000

def z918 : W := mkw 0x5ff7fbfdb3a00240 0x72ffbfdfed9d0012 0xffffffffffe01fff 0xbfffffffffff00ff

def z919 : W := mkw 0x00400520152012c0 0x0002002900a90096 0x67c003f03fe01fef 0xbb3e001f81ff00ff

def z920 : W := mkw 0x8a10a8548000a024 0x04508542a4000501 0xda38fc7fc000e010 0x0ed1c7e3fe000700

def z921 : W := mkw 0x2009168b6e1d1d02 0x090048b45b70e8e8 0x200003803e1f1f0e 0x6100001c01f0f8f8

def z922 : W := mkw 0x2b480d627fbd1fc3 0x295a406b13fde8fe 0x23c000703fff1fef 0xf11e000381fff8ff

def z923 : W := mkw 0x60413fffc4293fee 0x030209fffe2149ff 0x40001fffc0001ff0 0x320000fffe0000ff

def z924 : W := mkw 0x4bd3fbfd80000000 0x725e9fdfec000000 0xdbf8ffffc0000010 0x0edfc7fffe000000

def z925 : W := mkw 0x5ff7fbfd80202268 0x72ffbfdfec010113 0xdfffffffc00000f0 0x1efffffffe000007

def z926 : W := mkw 0x5fd2fb7480000000 0x72fe97dba4000000 0xdff8ffffc0000010 0x0effc7fffe000000

def z927 : W := mkw 0xdff7fbfd91c2c000 0xf6ffbfdfec8e1600 0xffffffffc3ffe01b 0xcffffffffe1fff00

def z928 : W := mkw 0x0a10a854800020a4 0x00508542a4000105 0xda38fc7fc00000f0 0x1ed1c7e3fe000007

def z929 : W := mkw 0x1425128900000000 0x00a1289448000000 0x58381f8fc0000010 0x02c1c0fc7e000000

def z930 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0x27c003f03fe01fef 0xb13e001f81ff00ff

def z931 : W := mkw 0x3425128900010502 0x01a1289448000828 0xdc3f1f8fc0000710 0x2ee1f8fc7e000038

def z932 : W := mkw 0x1400120000000000 0x00a0009000000000 0xdc381f8fc0000010 0x0ee1c0fc7e000000

def z933 : W := mkw 0x9f3c80003b948000 0x0cf9e40001dca400 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z934 : W := mkw 0x0000201400000000 0x00000100a0000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z935 : W := mkw 0x800824165d18b8a4 0x04004120b2e8c5c5 0x2200e0703d18f8ed 0x1110070381e8c7c7

def z936 : W := mkw 0x0a082c565d1838a0 0x00504162b2e8c1c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z937 : W := mkw 0x5ff7dbe980000000 0x72ffbedf4c000000 0xddff1f8fc0000010 0x0eeff8fc7e000000

def z938 : W := mkw 0x1f35badd80000000 0x70f9add6ec000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z939 : W := mkw 0x0a92e85480424000 0x00549742a4021200 0xfffffc7fc3ffe01b 0xcfffffe3fe1fff00

def z940 : W := mkw 0x1482400022424000 0x00a4120001121200 0xbfc7e0003fffe00f 0xcdfe3f0001ffff00

def z941 : W := mkw 0x75e753a922e7474b 0x2baf3a9d49173a3a 0x05c7038002e70702 0xe02e381c00173838

def z942 : W := mkw 0x4a50a97480000000 0x6252854ba4000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z943 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0x27c7e0003fffe00f 0xc13e3f0001ffff00

def z944 : W := mkw 0x1f34ba5580000000 0x70f9a5d2ac000000 0x9838fc0fc0000010 0x04c1c7e07e000000

def z945 : W := mkw 0x7ff7fbfda2c74502 0xfbffbfdfed163a28 0xdfffffffc2e70712 0xeefffffffe173838

def z946 : W := mkw 0x4af7fbfd80000000 0x7257bfdfec000000 0xda3fffffc0000010 0x0ed1fffffe000000

def z947 : W := mkw 0x5ff7fbfd80634348 0x72ffbfdfec031a1a 0xffffffffc3e71ffb 0xfffffffffe1f38ff

def z948 : W := mkw 0x342d12892a150502 0x09a168944950a828 0xfc3f1f8ffe1f071e 0x6fe1f8fc7ff0f838

def z949 : W := mkw 0x0b50a97480000000 0x205a854ba4000000 0xdbf8fc7fc0000010 0x0edfc7e3fe000000

def z950 : W := mkw 0x5f75bbfd80000000 0x72fbaddfec000000 0xda38ffffc0000010 0x0ed1c7fffe000000

def z951 : W := mkw 0x200804026e181c00 0x010040201370c0e0 0x200000003e181f0e 0x2100000001f0c0f8

def z952 : W := mkw 0x5fe77bfd00000000 0x22ff3bdfe8000000 0xdfffffffc0000010 0x0efffffffe000000

def z953 : W := mkw 0x0a10a85491000080 0x00508542a4880004 0xda38fc7fc10000f1 0x1ed1c7e3fe080007

def z954 : W := mkw 0x4075bbfd80000000 0x7203addfec000000 0x40381fffc0000010 0x0201c0fffe000000

def z955 : W := mkw 0x404125be44293bec 0x0202092df22149df 0x400003fe00001fe0 0x3200001ff00000ff

def z956 : W := mkw 0x4a93e8dc80000000 0x02549f46e4000000 0xda3ffc7fc0000010 0x0ed1ffe3fe000000

def z957 : W := mkw 0x604125be04293fe9 0x0302092df02149ff 0x400003fe00001fe0 0x3200001ff00000ff

def z958 : W := mkw 0x800804027f98b8a4 0x0400402013fcc5c5 0x200000003ff8f8ef 0x9100000001ffc7c7

def z959 : W := mkw 0x3f40052037a016c1 0x01fa002901bd00b6 0x7fc003f03fe01fef 0xbbfe001f81ff00ff

def z960 : W := mkw 0x14a7528900424000 0x00a53a9448021200 0xffffff8fc3ffe01b 0xcffffffc7e1fff00

def z961 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0xfe3fff8fff1fff1f 0x6ff1fffc7ff8fff8

def z962 : W := mkw 0x8a10a85491008000 0x04508542a4880400 0xda38fc7fc100e011 0x0ed1c7e3fe080700

def z963 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0xd83f1f8ffc1f1f14 0x66c1f8fc7fe0f8f8

def z964 : W := mkw 0x40653bfd80000000 0x620329dfec000000 0xc03f1fffc0000010 0x0601f8fffe000000

def z965 : W := mkw 0x5ff7fbfd80002020 0x72ffbfdfec000101 0xdfffffffc100e0f1 0x1efffffffe080707

def z966 : W := mkw 0xcbd2e97491e2e2ed 0x265e974ba48f1717 0x03c0e07001e0e0e1 0x901e0703800f0707

def z967 : W := mkw 0x5ff7fbfd80210348 0x72ffbfdfec01081a 0xdfffffffc0000710 0x2efffffffe000038

def z968 : W := mkw 0x1e10ba5480000000 0x00f085d2a4000000 0xde38ffffc0000010 0x0ef1c7fffe000000

def z969 : W := mkw 0x1ff7dbe900000000 0x30ffbedf48000000 0xdfffffffc0000010 0x0efffffffe000000

def z970 : W := mkw 0x40413fffc4293bec 0x620209fffe2149df 0x40001fffc0001ff0 0x320000fffe0000ff

def z971 : W := mkw 0x35401f6026a016c1 0x21aa00fb013500b6 0x7dc01ff03ee01fee 0xbbee00ff81f700ff

def z972 : W := mkw 0x0010a01480000000 0x00008500a4000000 0xd838fc0fc0000010 0x0ec1c7e07e000000

def z973 : W := mkw 0x5ff7fbfd80200240 0x72ffbfdfec010012 0xdfffffffc0001ff0 0x3efffffffe0000ff

def z974 : W := mkw 0x342d16892e141400 0x09a168b44970a0a0 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z975 : W := mkw 0x4ad3e9fc80634348 0x02569f4fe4031a1a 0xdfffffffc2e70712 0xeefffffffe173838

def z976 : W := mkw 0x3f401f60f7a016c5 0x21fa00fb07bd00b6 0x7fc01ff1ffe01fff 0xbbfe00ff8fff00ff

def z977 : W := mkw 0x7ff7fbfda2a00641 0x73ffbfdfed150032 0xffffffffc3e01ffb 0xbffffffffe1f00ff

def z978 : W := mkw 0x200804026e5f5d02 0x090040201372fae8 0x200000003fffff0f 0xe100000001fffff8

def z979 : W := mkw 0xdf7da1be3bbdab68 0x9efbed0df1dded5b 0x583803fe3c001fe4 0x32c1c01ff1e000ff

def z980 : W := mkw 0x60413ffec4293fed 0x230209fff62149ff 0x40001fffc0001ff0 0x320000fffe0000ff

def z981 : W := mkw 0x200804026e1d3d22 0x090040201370e9e9 0x200000003f1fffef 0x7100000001f8ffff

def z982 : W := mkw 0xdff7fbfd91e2e268 0xf6ffbfdfec8f1713 0xdfffffffc1e0e0f1 0x9efffffffe0f0707

def z983 : W := mkw 0xdff7fbfd91008084 0x76ffbfdfec880404 0xdfffffffc0000010 0x0efffffffe000000

def z984 : W := mkw 0x75ef57ab6e1d1d02 0x7baf7abd5b70e8e8 0x25c703803e1f1f0e 0x612e381c01f0f8f8

def z985 : W := mkw 0x408b609e485f692a 0x0a045b04f242fb49 0x8007e00e001fe000 0x44003f007000ff00

def z986 : W := mkw 0x9f50bb7491a0a2e5 0x24fa85dba48d0517 0xdff8ffffc1e0e0f1 0x9effc7fffe0f0707

def z987 : W := mkw 0x800804025d19b9a4 0x0400402012e8cdcd 0x200000003f1fffef 0x7100000001f8ffff

def z988 : W := mkw 0xc09be09e085be928 0x0604df04f042df49 0x803fe00e001fe000 0x4401ff007000ff00

def z989 : W := mkw 0x5eb7fadd80000000 0x52f5bfd6ec000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z990 : W := mkw 0x4bd3e9fc80000000 0x725e9f4fe4000000 0xdfffffffc0000010 0x0efffffffe000000

def z991 : W := mkw 0x200804024c191d02 0x010040201260c8e8 0x200000003c181f0c 0x2100000001e0c0f8

def z992 : W := mkw 0x0040012033a00240 0x00020009019d0012 0x67c003f03fe01fef 0xbb3e001f81ff00ff

def z993 : W := mkw 0xcadaed76dd7bfbec 0x0656d76bb6ebdfdf 0x23c0e0703fffffef 0xf11e070381ffffff

def z994 : W := mkw 0x14b7d28900000000 0x10a5be9448000000 0xdc3fff8fc0000010 0x0ee1fffc7e000000

def z995 : W := mkw 0x0a50a97480000000 0x0052854ba4000000 0xdff8ffffc0000010 0x0effc7fffe000000

def z996 : W := mkw 0x5fb7fadd80000000 0x72fdbfd6ec000000 0x9ffffc0fc0000010 0x0cffffe07e000000

def z997 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0x9bffe0003dffe005 0xc4dfff0001efff00

def z998 : W := mkw 0x8b18ac56dd98b8a5 0x2458c562b6ecc5c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z999 : W := mkw 0x354817226ebd1f43 0x29aa40b91375e8fa 0x25c003803eff1f0e 0xe12e001c01f7f8f8

def z1000 : W := mkw 0xbf509f6037a096c1 0x25fa84fb01bd04b6 0x7fc0fff03fe0ffef 0xbbfe07ff81ff07ff

def z1001 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0xffffffffc2001f1a 0x2ffffffffe1000f8

def z1002 : W := mkw 0x800804027f1cb8a4 0x0c00402013f8e5c5 0x200000003f1ff8ef 0x5100000001f8ffc7

def z1003 : W := mkw 0x5ff7fbfd80200240 0x72ffbfdfec010012 0xdfffffffc2e00712 0xaefffffffe170038

def z1004 : W := mkw 0x1f401f60152012c0 0x20fa00fb00a90096 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1005 : W := mkw 0x8b9ac0003bd6c000 0x9c5cd60001deb600 0xa7c7e0003fffe00f 0xcd3e3f0001ffff00

def z1006 : W := mkw 0xdff7fbfd91e2c2c1 0xf6ffbfdfec8f1616 0xdfffffffc1e0e0f1 0x9efffffffe0f0707

def z1007 : W := mkw 0x342c16036e1d1d02 0x09a160b01b70e8e8 0x200000003e1f1f0e 0x6100000001f0f8f8

def z1008 : W := mkw 0x1fb6fa5580000000 0x70fdb7d2ac000000 0xdffffc7fc0000010 0x0effffe3fe000000

def z1009 : W := mkw 0x20413fffc4293fe7 0x210209fffe2149ff 0x40001fffc0001ff0 0x320000fffe0000ff

def z1010 : W := mkw 0x0a10ac56950838a0 0x00508562b4a841c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z1011 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0x5dff1fffc0000010 0x02eff8fffe000000

def z1012 : W := mkw 0x800804027f9cb8a4 0x8c00402013fce5c5 0x200000003d18f8ed 0x1100000001e8c7c7

def z1013 : W := mkw 0x804805225d38bae4 0x0402402912e9c5d7 0x67c003f03ff8ffef 0xbb3e001f81ffc7ff

def z1014 : W := mkw 0x5fb7fadd80000000 0x72fdbfd6ec000000 0xda3ffc7fc0000010 0x0ed1ffe3fe000000

def z1015 : W := mkw 0x546533bd00000000 0x02a3299de8000000 0xdc3f1fffc0000010 0x0ee1f8fffe000000

def z1016 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0x5bc01ff03de01fe5 0xb2de00ff81ef00ff

def z1017 : W := mkw 0x3f401f6177a016c3 0x21fa00fb0bbd00b6 0x7fc01ff1ffe01fff 0xbbfe00ff8fff00ff

def z1018 : W := mkw 0x8a18ac549d109080 0x0450c562a4e88484 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z1019 : W := mkw 0x8a18ac56dd1db9a6 0x0c50c562b6e8edcd 0xfa38fc7ffd1ff8fd 0x5fd1c7e3ffe8ffc7

def z1020 : W := mkw 0x54e77bfd80000000 0x62a73bdfec000000 0xdfffffffc0000010 0x0efffffffe000000

def z1021 : W := mkw 0xbf509f60b7a096c5 0x25fa84fb05bd04b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1022 : W := mkw 0x5ff7fbfd80426028 0x72ffbfdfec021301 0xdfffffffc000e010 0x0efffffffe000700

def z1023 : W := mkw 0x404125be44293b68 0x0202092df22149db 0x40001fffc0001ff0 0x320000fffe0000ff

def z1024 : W := mkw 0x5ff7fbfda2e74348 0xfaffbfdfed173a1a 0xdfffffffc2e70712 0xeefffffffe173838

def z1025 : W := mkw 0x5fe75be900000000 0x72ff3adf48000000 0xdfff1fffc0000010 0x0efff8fffe000000

def z1026 : W := mkw 0x3f0804027f9d1d02 0x09f8402013fce8e8 0x3fc000003fff1f0f 0xe9fe000001fff8f8

def z1027 : W := mkw 0x156513a900000000 0x20ab289d48000000 0xddff1f8fc0000010 0x0eeff8fc7e000000

def z1028 : W := mkw 0x94ae40003bd6c000 0x8ca5720001deb600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1029 : W := mkw 0xb5af568b7fdfdd02 0x9dad7ab45bfefee8 0x25c703803fffff0f 0xe12e381c01fffff8

def z1030 : W := mkw 0x200804026e3d1f42 0x090040201371e8fa 0x200000003fff1fef 0xf100000001fff8ff

def z1031 : W := mkw 0x0010a85480000000 0x00008542a4000000 0xc038fc7fc0000010 0x0601c7e3fe000000

def z1032 : W := mkw 0x9f92c00033c2c000 0x94fc9600019e1600 0xbfc7e0003fffe00f 0xcdfe3f0001ffff00

def z1033 : W := mkw 0xc0bfe09f485fe92a 0x9e05ff04fa42ff49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z1034 : W := mkw 0x800804025d18b8a4 0x0400402012e8c5c5 0x620000703d18f8ed 0x1b10000381e8c7c7

def z1035 : W := mkw 0x5fb7e8dd80000000 0x52fdbf46ec000000 0xdffffc7fc0000010 0x0effffe3fe000000

def z1036 : W := mkw 0x4051bbfd80000000 0x62028ddfec000000 0xc038ffffc0000010 0x0601c7fffe000000

def z1037 : W := mkw 0x0a00084000000000 0x0050004200000000 0xda381c7fc0000010 0x0ed1c0e3fe000000

def z1038 : W := mkw 0x2a401f60152016c1 0x215200fb00a900b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1039 : W := mkw 0x14251ac980000000 0x60a128d64c000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z1040 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0x9bfffc7fc0000010 0x04dfffe3fe000000

def z1041 : W := mkw 0x8018a416cc18b824 0x0400c520b660c5c1 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z1042 : W := mkw 0x1f359ac980000000 0x70f9acd64c000000 0x983f1c0fc0000010 0x04c1f8e07e000000

def z1043 : W := mkw 0x0b50a97491a002c1 0x205a854ba48d0016 0xdbf8fc7fc1e000f1 0x9edfc7e3fe0f0007

def z1044 : W := mkw 0x1fbec0002a564000 0x18fdf6000152b200 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1045 : W := mkw 0x54653bfd80000000 0x62a329dfec000000 0x58381fffc0000010 0x02c1c0fffe000000

def z1046 : W := mkw 0xcbd2e9749162e2ec 0x765e974ba48b1717 0x03c0e07001e0e0e1 0x901e0703800f0707

def z1047 : W := mkw 0x200804027fb81ec1 0x0100402013fdc0f6 0x200000003ff81fef 0xb100000001ffc0ff

def z1048 : W := mkw 0x1fb6e854a2c64000 0x98fdb742a5163200 0xdffffc7fc2e70012 0xceffffe3fe173800

def z1049 : W := mkw 0xdff7fbfd8000a024 0x76ffbfdfec000501 0xdfffffffc000e010 0x0efffffffe000700

def z1050 : W := mkw 0xcad3e9fc9162e2ec 0x06569f4fe48b1717 0xdfffffffc1e0e0f1 0x9efffffffe0f0707

def z1051 : W := mkw 0x8b9aec56ffdef8a4 0x9c5cd762b7fef7c5 0x23c0e0703ffff8ef 0xd11e070381ffffc7

def z1052 : W := mkw 0x3f401f6037a016c1 0x21fa00fb01bd00b6 0xffc0fff03ff8ffef 0xbffe07ff81ffc7ff

def z1053 : W := mkw 0xa00804027f1cbca6 0x0d00402013f8e5e5 0x200000003d18f8ed 0x1100000001e8c7c7

def z1054 : W := mkw 0x7ff7fbfda2e64641 0xfbffbfdfed173232 0xdfffffffc2e70712 0xeefffffffe173838

def z1055 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0x9a38fc7ffd18e0f5 0x14d1c7e3ffe8c707

def z1056 : W := mkw 0x8b92e85491c2c000 0x945c9742a48e1600 0xdbf8fc7fc1e0e011 0x8edfc7e3fe0f0700

def z1057 : W := mkw 0x1425329d00000000 0x00a12994e8000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z1058 : W := mkw 0x60413fffc4293f6a 0x630209fffe2149fb 0x40001fffc0001ff0 0x320000fffe0000ff

def z1059 : W := mkw 0x3fb7d28922c74502 0x99fdbe9449163a28 0xdfffff8fc2e70712 0xeefffffc7e173838

def z1060 : W := mkw 0x0a35a8dd80000000 0x0051ad46ec000000 0xda3ffc7fc0000010 0x0ed1ffe3fe000000

def z1061 : W := mkw 0x7ff7fbfdb3a006c1 0x73ffbfdfed9d0036 0xdfffffffc3e007f3 0xbefffffffe1f003f

def z1062 : W := mkw 0x9f9ac0003bd2c000 0x04fcd60001de9600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1063 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0xffffffffc21f001a 0x4ffffffffe10f800

def z1064 : W := mkw 0x004121be00292b60 0x0002090df001495b 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z1065 : W := mkw 0x8a188c42dd18b8a4 0x0450c46216e8c5c5 0x200000003d18f8ed 0x1100000001e8c7c7

def z1066 : W := mkw 0x1f35928900000000 0x10f9ac9448000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z1067 : W := mkw 0x40f7fbfd80000000 0x7207bfdfec000000 0xc7ffffffc0000010 0x0e3ffffffe000000

def z1068 : W := mkw 0x5f653bfd80000000 0x62fb29dfec000000 0xdfff1fffc0000010 0x0efff8fffe000000

def z1069 : W := mkw 0x5ff7fbfda2c64000 0xfaffbfdfed163200 0xffffffffc3ffe01b 0xcffffffffe1fff00

def z1070 : W := mkw 0x1f75bbfd80000000 0x20fbaddfec000000 0xdfffffffc0000010 0x0efffffffe000000

def z1071 : W := mkw 0x000804024c1838a4 0x000040201260c1c5 0x200000003c1818ec 0x1100000001e0c0c7

def z1072 : W := mkw 0x75e753a922e64641 0xfbaf3a9d49173232 0x05c7038002e70702 0xe02e381c00173838

def z1073 : W := mkw 0x340816026e1d1d02 0x09a040b01370e8e8 0x240003803e1f1f0e 0x6120001c01f0f8f8

def z1074 : W := mkw 0xbf3c9e417f949483 0xbdf9e4f20bfca4a4 0x18381c01fc000014 0x00c1c0e00fe00000

def z1075 : W := mkw 0x15a7528922c64000 0x98ad3a9449163200 0xddff1f8fc2e70012 0xceeff8fc7e173800

def z1076 : W := mkw 0x3425168b26091d00 0x01a128b4593048e8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z1077 : W := mkw 0x7ff7fbfdb3a00641 0x73ffbfdfed9d0032 0xffffffffffe0071f 0xafffffffffff0038

def z1078 : W := mkw 0x8bbec00019d6c000 0x9c5df60000ceb600 0xbbffe0003dffe00d 0xcddfff0001efff00

def z1079 : W := mkw 0x200804026e1d1d02 0x090040201370e8e8 0x640003803e1f1f0e 0x6b20001c01f0f8f8

def z1080 : W := mkw 0x5ff7fbfdb3c24000 0x72ffbfdfed9e1200 0xffffffffffffe01f 0xcfffffffffffff00

def z1081 : W := mkw 0x8b18ac56dd18b8a4 0x7458c562b6e8c5c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z1082 : W := mkw 0x0a10884080000000 0x0050844204000000 0xd8381c0fc0000010 0x0ec1c0e07e000000

def z1083 : W := mkw 0x0025128900000000 0x0001289448000000 0xc03f1f8fc0000010 0x0601f8fc7e000000

def z1084 : W := mkw 0xa00804027fdffda6 0x8d00402013feffed 0x200000003fffffef 0xf100000001ffffff

def z1085 : W := mkw 0x40c361bc00000000 0x02061b0de0000000 0xdfffffffc0000010 0x0efffffffe000000

def z1086 : W := mkw 0x1f401b6033a00240 0x20fa00db019d0012 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1087 : W := mkw 0x5ff7fbfd802002c1 0x72ffbfdfec010016 0xdfffffffc00000f0 0x1efffffffe000007

def z1088 : W := mkw 0x200804026e5f7d2a 0x090040201372fbe9 0x200000003e1fff0e 0x6100000001f0fff8

def z1089 : W := mkw 0x5ff7fbfd80a00241 0x72ffbfdfec050012 0xdfffffffc0e00010 0x8efffffffe070000

def z1090 : W := mkw 0x3f40172037a01640 0x01fa00b901bd00b2 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1091 : W := mkw 0xa00804025d38bee5 0x0500402012e9c5f7 0x200000003d18ffed 0x3100000001e8c7ff

def z1092 : W := mkw 0x2009048a6e1d1d02 0x090048245370e8e8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z1093 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0x9c3f1f8ffe1f0716 0x64e1f8fc7ff0f838

def z1094 : W := mkw 0x1f10a85480000000 0x00f88542a4000000 0xdff8fc7fc0000010 0x0effc7e3fe000000

def z1095 : W := mkw 0x1f40096033a002c1 0x20fa004b019d0016 0x7fc003f03fe01fef 0xbbfe001f81ff00ff

def z1096 : W := mkw 0x2b401f6037a016c1 0x215a00fb01bd00b6 0x63c01ff03fe01fef 0xb31e00ff81ff00ff

def z1097 : W := mkw 0x54e753a900000000 0x02a73a9d48000000 0xddff1f8fc0000010 0x0eeff8fc7e000000

def z1098 : W := mkw 0x1435b29d80000000 0x00a1ad94ec000000 0xdc3fff8fc0000010 0x0ee1fffc7e000000

def z1099 : W := mkw 0x54e773bd00626268 0x02a73b9de8031313 0xdfffffffc1e0e0f1 0x9efffffffe0f0707

def z1100 : W := mkw 0x1fb7dac980000000 0x70fdbed64c000000 0xdfffff8fc0000010 0x0efffffc7e000000

def z1101 : W := mkw 0x800804025d5af8a4 0x0400402012ead7c5 0x200000003ffff8ef 0xd100000001ffffc7

def z1102 : W := mkw 0x34401f60262016c1 0x21a200fb013100b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1103 : W := mkw 0x000804025d181880 0x0000402012e8c0c4 0x200000003d1818ed 0x1100000001e8c0c7

def z1104 : W := mkw 0x5ff7fbfd80626268 0x72ffbfdfec031313 0xffffffffc3e0fffb 0xbffffffffe1f07ff

def z1105 : W := mkw 0x7ff7fbfda2e34749 0x73ffbfdfed171a3a 0xdfffffffc2e70712 0xeefffffffe173838

def z1106 : W := mkw 0x9fbec0017bd6c002 0x9cfdf6000bdeb600 0xbfffe001ffffe01f 0xcdffff000fffff00

def z1107 : W := mkw 0x0a18ac56cc183820 0x0050c562b660c1c1 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z1108 : W := mkw 0x200804027f9d1d02 0x0900402013fce8e8 0x200000003fff1f0f 0xe100000001fff8f8

def z1109 : W := mkw 0xc0bfe09f885fe928 0xde05ff04fc42ff49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z1110 : W := mkw 0x7ff7fbfda2a50743 0x7bffbfdfed15283a 0xdfffffffc2e70712 0xeefffffffe173838

def z1111 : W := mkw 0x800804025ddaf8a4 0x8400402012eed7c5 0x200000003df8f8ed 0x9100000001efc7c7

def z1112 : W := mkw 0x5f75bbfd80000000 0x72fbaddfec000000 0x5ff81fffc0000010 0x0affc0fffe000000

def z1113 : W := mkw 0x5ff7d3a900000000 0x72ffbe9d48000000 0xdfffff8fc0000010 0x0efffffc7e000000

def z1114 : W := mkw 0x8bd2e97491e2e2e5 0xb45e974ba48f1717 0x03c0e07001e0e0e1 0x901e0703800f0707

def z1115 : W := mkw 0x54a7729d00000000 0x02a53b94e8000000 0xdc3fff8fc0000010 0x0ee1fffc7e000000

def z1116 : W := mkw 0x0a11a8dc80000000 0x00508d46e4000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z1117 : W := mkw 0x55f7fbfd80000000 0x72afbfdfec000000 0xc5ffffffc0000010 0x062ffffffe000000

def z1118 : W := mkw 0x8a9ac0003bd6c000 0x8c54d60001deb600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1119 : W := mkw 0xa00804027f9d9d02 0x8d00402013fcece8 0x200000003e1f1f0e 0x6100000001f0f8f8

def z1120 : W := mkw 0x1440012022200240 0x00a2000901110012 0x7fc003f03fe01fef 0xbbfe001f81ff00ff

def z1121 : W := mkw 0x142d128b2a1d0900 0x08a168945950e848 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z1122 : W := mkw 0x40c361bec06b6b6c 0x02061b0df6035b5b 0xe7c7e3ffc3fffffb 0xff3e3f1ffe1fffff

def z1123 : W := mkw 0x9fbed2013bd6c000 0x9cfdf69009deb600 0xbffffc01ffffe01f 0xcdffffe00fffff00

def z1124 : W := mkw 0xbf3c9e41ff949486 0x9df9e4f20ffca4a4 0x18381c01fc000014 0x00c1c0e00fe00000

def z1125 : W := mkw 0x40c2613400626268 0x02061309a0031313 0xe7c7e3f003ffffeb 0xff3e3f1f801fffff

def z1126 : W := mkw 0x4ad2e97480000000 0x0256974ba4000000 0xdbf8fc7fc0000010 0x0edfc7e3fe000000

def z1127 : W := mkw 0x4a11a8dd80000000 0x42508d46ec000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z1128 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0x5c3f1f8ffe071f16 0x62e1f8fc7ff038f8

def z1129 : W := mkw 0x3f641f6137a416c3 0x29fb20fb09bd20b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1130 : W := mkw 0x40b7f29d80000000 0x5205bf94ec000000 0xc03fff8fc0000010 0x0601fffc7e000000

def z1131 : W := mkw 0x40412dfe04293be8 0x0202096ff02149df 0x40001ffe00001fe0 0x320000fff00000ff

def z1132 : W := mkw 0x8b9ac00019d2c000 0x945cd60000ce9600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1133 : W := mkw 0x4ab7e8dd80000000 0x5255bf46ec000000 0x983ffc0fc0000010 0x04c1ffe07e000000

def z1134 : W := mkw 0x7ff7fbfd80200641 0x73ffbfdfec010032 0xdfffffffc0000710 0x2efffffffe000038

def z1135 : W := mkw 0x9fbec0001952c000 0x14fdf60000ca9600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1136 : W := mkw 0x0083609e004b6920 0x00041b04f0025b49 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z1137 : W := mkw 0x1f25128900000000 0x00f9289448000000 0xdfff1f8fc0000010 0x0efff8fc7e000000

def z1138 : W := mkw 0x40c361bf406b6b6a 0x02061b0dfa035b5b 0xe7c7e3ffc3fffffb 0xff3e3f1ffe1fffff

def z1139 : W := mkw 0x3f641f6137a016c1 0x21fb20fb09bd00b6 0x7ff81ff1ffe01fff 0xbbffc0ff8fff00ff

def z1140 : W := mkw 0xdff7fbfdb3c6c000 0xfeffbfdfed9e3600 0xdfffffffc3e7e013 0xcefffffffe1f3f00

def z1141 : W := mkw 0x200804026e7f5f4a 0x090040201373fafa 0x200000003eff1f0e 0xe100000001f7f8f8

def z1142 : W := mkw 0xa00804027fbdbfe7 0x0d00402013fdedff 0x200000003fffffef 0xf100000001ffffff

def z1143 : W := mkw 0x800804027fded800 0x8c00402013fef6c0 0x200000003ffff80f 0xc100000001ffffc0

def z1144 : W := mkw 0x200804026e3d3f6a 0x090040201371e9fb 0x200000003e1f1fee 0x7100000001f0f8ff

def z1145 : W := mkw 0x1fb6c00033c24000 0x10fdb600019e1200 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1146 : W := mkw 0x0a82400011424000 0x00541200008a1200 0xbfc7e0003fffe00f 0xcdfe3f0001ffff00

def z1147 : W := mkw 0x00c341aa006b4b40 0x00061a0d50035a5a 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z1148 : W := mkw 0x800824165d18b8a4 0x04004120b2e8c5c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z1149 : W := mkw 0x55e753a922e74348 0xfaaf3a9d49173a1a 0x05c7038002e70702 0xe02e381c00173838

def z1150 : W := mkw 0x2009168b4c191d02 0x010048b45a60c8e8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z1151 : W := mkw 0x0000285480000000 0x00000142a4000000 0xd8381c7fc0000010 0x0ec1c0e3fe000000

def z1152 : W := mkw 0x0a50a97480200240 0x0052854ba4010012 0xfff8ffffc3e01ffb 0xbfffc7fffe1f00ff

def z1153 : W := mkw 0x00c24122006b6b68 0x0006120910035b5b 0xe7c7e3f003ffffeb 0xff3e3f1f801fffff

def z1154 : W := mkw 0x3f641f6137a016c1 0x71fb20fb09bd00b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1155 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0xffffffffc118e019 0x0ffffffffe08c700

def z1156 : W := mkw 0x40c361bf806b6b68 0x42061b0dfc035b5b 0xe7c7e3ffc3fffffb 0xff3e3f1ffe1fffff

def z1157 : W := mkw 0x340804026e1d1d02 0x09a040201370e8e8 0x3c0000003e1f1f0e 0x69e0000001f0f8f8

def z1158 : W := mkw 0x800804025d5ef8a4 0x8c00402012eaf7c5 0x200000003d1ff8ed 0x5100000001e8ffc7

def z1159 : W := mkw 0x1425128900000000 0x00a1289448000000 0x983f1c0fc0000010 0x04c1f8e07e000000

def z1160 : W := mkw 0x5ff7fbfd80626268 0x72ffbfdfec031313 0xffffffffc3ffe0fb 0xdffffffffe1fff07

def z1161 : W := mkw 0x002d048b4c1d1902 0x080168245a60e8c8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z1162 : W := mkw 0x5ff7fbfd80200240 0x72ffbfdfec010012 0xdfffffffc1e000f1 0x9efffffffe0f0007

def z1163 : W := mkw 0x8a080c425d18b8a4 0x0450406212e8c5c5 0x220000703d18f8ed 0x1110000381e8c7c7

def z1164 : W := mkw 0x0b400d6015a012c1 0x205a006b00ad0096 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1165 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0xffffffffc10018f9 0x1ffffffffe0800c7

def z1166 : W := mkw 0x1e251ac900000000 0x00f128d648000000 0xde3f1fffc0000010 0x0ef1f8fffe000000

def z1167 : W := mkw 0x0025008900000000 0x0001280448000000 0xd83f1c0fc0000010 0x0ec1f8e07e000000

def z1168 : W := mkw 0x800804024c18b8a4 0x040040201260c5c5 0x000000000018f8e0 0x100000000000c7c7

def z1169 : W := mkw 0x75e753a92267474a 0x7baf3a9d49133a3a 0x05c7038002e70702 0xe02e381c00173838

def z1170 : W := mkw 0x9e35badd9100a0a4 0x04f1add6ec880505 0xde3fffffc100e0f1 0x1ef1fffffe080707

def z1171 : W := mkw 0x3f749f6037a016c1 0x31fba4fb01bd00b6 0x7ff81ff03fe01fef 0xbbffc0ff81ff00ff

def z1172 : W := mkw 0x5ff7fbfd91800081 0x72ffbfdfec8c0004 0xdfffffffc0000010 0x0efffffffe000000

def z1173 : W := mkw 0x352d168b6e9d1d03 0x29a968b45b74e8e8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z1174 : W := mkw 0x200804026e1d3da6 0x090040201370e9ed 0x200000003e1f1fee 0x7100000001f0f8ff

def z1175 : W := mkw 0x80bfe09fc85fe926 0x9c05ff04fe42ff49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z1176 : W := mkw 0x8b480d625db8bae5 0x245a406b12edc5d7 0x23c000703df8f8ed 0x911e000381efc7c7

def z1177 : W := mkw 0x9fbec001bbd6c000 0xdcfdf6000ddeb600 0xbfffe001ffffe01f 0xcdffff000fffff00

def z1178 : W := mkw 0x5ff7fbfdb3c64000 0xfaffbfdfed9e3200 0xffffffffffe7001f 0xcfffffffffff3800

def z1179 : W := mkw 0x142d048a6e1d1900 0x08a168245370e8c8 0xfc3f1f8ffe1f1f1e 0x6fe1f8fc7ff0f8f8

def z1180 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0xfe3f1fffff1f1fff 0x7ff1f8fffff8f8ff

def z1181 : W := mkw 0x800804024c18b824 0x040040201260c5c1 0x200000003c18f80c 0x0100000001e0c7c0

def z1182 : W := mkw 0x8b9ac4025ddaf8a4 0x945cd62012eed7c5 0x23c0e0003df8f8ed 0x911e070001efc7c7

def z1183 : W := mkw 0x55e77bfd80000000 0x72af3bdfec000000 0xddff1fffc0000010 0x0eeff8fffe000000

def z1184 : W := mkw 0xa00804027f7fffee 0x0d00402013fbffff 0x200000003fffffef 0xf100000001ffffff

def z1185 : W := mkw 0x0040052004201240 0x0002002900210092 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1186 : W := mkw 0x9f0804027f98b8a4 0x04f8402013fcc5c5 0x3fc000003ff8f8ef 0x99fe000001ffc7c7

def z1187 : W := mkw 0x40af609e085f6928 0x0a057b04f042fb49 0x803fe00e001fe000 0x4401ff007000ff00

def z1188 : W := mkw 0x8a10a85491008084 0x04508542a4880404 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z1189 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0xffffffffc3e0001b 0x8ffffffffe1f0000

def z1190 : W := mkw 0x1f400d6037a012c0 0x00fa006b01bd0096 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1191 : W := mkw 0x8abec0001956c000 0x9c55f60000cab600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1192 : W := mkw 0x54a7528900000000 0x52a53a9448000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z1193 : W := mkw 0x35e753a922e74743 0xb9af3a9d49173a3a 0x05c7038002e70702 0xe02e381c00173838

def z1194 : W := mkw 0xab9ac4027fdfdd02 0x9d5cd62013fefee8 0x23c0e0003fffff0f 0xe11e070001fffff8

def z1195 : W := mkw 0x5ff7fbfd800020a4 0x72ffbfdfec000105 0xdfffffffc00000f0 0x1efffffffe000007

def z1196 : W := mkw 0x5ff7fbfda2000000 0x72ffbfdfed100000 0xfffffffffe00001e 0x0ffffffffff00000

def z1197 : W := mkw 0x1ff6fb7480000000 0x30ffb7dba4000000 0xdfffffffc0000010 0x0efffffffe000000

def z1198 : W := mkw 0x54b7f29d80000000 0x52a5bf94ec000000 0x983ffc0fc0000010 0x04c1ffe07e000000

def z1199 : W := mkw 0x200804027f1d1d82 0x0900402013f8e8ec 0x200000003f1f1fef 0x7100000001f8f8ff

def z1200 : W := mkw 0x3f50bb74a2a00641 0x21fa85dba5150032 0xdff8ffffc2e00712 0xaeffc7fffe170038

def z1201 : W := mkw 0x1e359ac980000000 0x00f1acd64c000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z1202 : W := mkw 0x800804025d5bf9ac 0x0400402012eadfcd 0x200000003d1ff8ed 0x5100000001e8ffc7

def z1203 : W := mkw 0x40c361bc00624240 0x02061b0de0031212 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z1204 : W := mkw 0x3540172037a016c1 0x21aa00b901bd00b6 0x67c003f03fe01fef 0xbb3e001f81ff00ff

def z1205 : W := mkw 0x5ff7e9fc80000000 0x12ffbf4fe4000000 0xdfffffffc0000010 0x0efffffffe000000

def z1206 : W := mkw 0xbfbed2013bd6c402 0x9dfdf69009deb620 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1207 : W := mkw 0x0a10a85480000000 0x00508542a4000000 0xfa38fc7fc10018f9 0x1fd1c7e3fe0800c7

def z1208 : W := mkw 0x0b92e85480000000 0x105c9742a4000000 0xdbf8fc7fc0000010 0x0edfc7e3fe000000

def z1209 : W := mkw 0x5fd3fbfc80000000 0x22fe9fdfe4000000 0xdfffffffc0000010 0x0efffffffe000000

def z1210 : W := mkw 0x5ff7fbfd80010100 0x72ffbfdfec000808 0xdfffffffc2070712 0x6efffffffe103838

def z1211 : W := mkw 0x1e34a85480000000 0x00f1a542a4000000 0xde3ffc7fc0000010 0x0ef1ffe3fe000000

def z1212 : W := mkw 0x9fbeda403bd6c000 0xbcfdf6d201deb600 0xbffffc003fffe00f 0xcdffffe001ffff00

def z1213 : W := mkw 0xcbd2e97491e2e268 0xf65e974ba48f1713 0x03c0e07001e0e0e1 0x901e0703800f0707

def z1214 : W := mkw 0x14a7528900000000 0x00a53a9448000000 0xdfffff8fc0000010 0x0efffffc7e000000

def z1215 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0xffffe3803fffff0f 0xefffff1c01fffff8

def z1216 : W := mkw 0x800804025d1db9a6 0x0c00402012e8edcd 0x200000003d1ff8ed 0x5100000001e8ffc7

def z1217 : W := mkw 0x3f001e4037801480 0x01f800f201bc00a4 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1218 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0xfff8fc7ffff8f8ff 0x9fffc7e3ffffc7c7

def z1219 : W := mkw 0x5ff7fbfd80624248 0x72ffbfdfec031212 0xdfffffffc0e00010 0x8efffffffe070000

def z1220 : W := mkw 0x4ad2e97480626268 0x0256974ba4031313 0xdbf8fc7fc1e0e0f1 0x9edfc7e3fe0f0707

def z1221 : W := mkw 0x0001008800000000 0x0000080440000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z1222 : W := mkw 0xb42d168b7f1dbda6 0x0da168b45bf8eded 0x240703803f1fffef 0x7120381c01f8ffff

def z1223 : W := mkw 0xa00804027ffbffed 0x0500402013ffdfff 0x200000003fffffef 0xf100000001ffffff

def z1224 : W := mkw 0x0a10a85491000000 0x00508542a4880000 0xfa38fc7ffd00001d 0x0fd1c7e3ffe80000

def z1225 : W := mkw 0x2a400d6037a016c1 0x0152006b01bd00b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1226 : W := mkw 0x4a92e85480000000 0x52549742a4000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z1227 : W := mkw 0x8b18ac56dd98b8a4 0x0458c562b6ecc5c5 0xfbf8fc7ffdf8f8fd 0x9fdfc7e3ffefc7c7

def z1228 : W := mkw 0x808a44025d5af8a4 0x0404522012ead7c5 0xa7c7e0003ffff8ef 0xdd3e3f0001ffffc7

def z1229 : W := mkw 0x408b609e485b6928 0x02045b04f242db49 0x803fe00fc01fe010 0x4401ff007e00ff00

def z1230 : W := mkw 0x800804025d189800 0x0400402012e8c4c0 0x200000003d18f80d 0x0100000001e8c7c0

def z1231 : W := mkw 0x1f74bb7580000000 0x70fba5dbac000000 0xdff8ffffc0000010 0x0effc7fffe000000

def z1232 : W := mkw 0x5425329d80000000 0x42a12994ec000000 0xdc3f1f8fc0000010 0x0ee1f8fc7e000000

def z1233 : W := mkw 0x5ff7fbfda2040000 0x7affbfdfed102000 0xdfffffffc2070012 0x4efffffffe103800

def z1234 : W := mkw 0x1f34a85480000000 0x10f9a542a4000000 0xda38fc7fc0000010 0x0ed1c7e3fe000000

def z1235 : W := mkw 0xa00804027f98bca5 0x0500402013fcc5e5 0x200000003d18f8ed 0x1100000001e8c7c7

def z1236 : W := mkw 0x0a50bb7480000000 0x205285dba4000000 0xda38ffffc0000010 0x0ed1c7fffe000000

def z1237 : W := mkw 0x8a1884025d18b8a4 0x0450c42012e8c5c5 0x2200e0003d18f8ed 0x1110070001e8c7c7

def z1238 : W := mkw 0xcbd2e97491e2c2c1 0xf65e974ba48f1616 0x03c0e07001e0e0e1 0x901e0703800f0707

def z1239 : W := mkw 0x4bf7fbfd80000000 0x725fbfdfec000000 0xc3ffffffc0000010 0x061ffffffe000000

def z1240 : W := mkw 0x5ff7fbfd91000080 0x72ffbfdfec880004 0xdfffffffc10000f1 0x1efffffffe080007

def z1241 : W := mkw 0x5ff7fbfd91a002c1 0x72ffbfdfec8d0016 0xffffffffc3e01ffb 0xbffffffffe1f00ff

def z1242 : W := mkw 0x40413bfd80000000 0x620209dfec000000 0xd8381fffc0000010 0x0ec1c0fffe000000

def z1243 : W := mkw 0x5ff7fbfda2840000 0xfaffbfdfed142000 0xdfffffffc0000010 0x0efffffffe000000

def z1244 : W := mkw 0x9fbec000fbd6c004 0x9cfdf60007deb600 0xbfffe001ffffe01f 0xcdffff000fffff00

def z1245 : W := mkw 0x1fa6400033c64000 0x98fd3200019e3200 0xbfc7e0003fffe00f 0xcdfe3f0001ffff00

def z1246 : W := mkw 0xa00804027f1d9d02 0x0d00402013f8ece8 0x200000003f1fff0f 0x6100000001f8fff8

def z1247 : W := mkw 0x1425128922040000 0x08a1289449102000 0xdc3f1f8fc2070012 0x4ee1f8fc7e103800

def z1248 : W := mkw 0x5ff7fbfd80000000 0x72ffbfdfec000000 0x5bf8ffffc0000010 0x02dfc7fffe000000

def z1249 : W := mkw 0x342d168b6e1d1d02 0x09a168b45b70e8e8 0xffff1f8fffff1f1f 0xeffff8fc7ffff8f8

def z1250 : W := mkw 0x4a51bbfd80000000 0x62528ddfec000000 0x58381fffc0000010 0x02c1c0fffe000000

def z1251 : W := mkw 0xa00804026e5fdd02 0x8d0040201372fee8 0x200000003e1fff0e 0x6100000001f0fff8

def z1252 : W := mkw 0x9fbec840bbd6c000 0xfcfdf64205deb600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1253 : W := mkw 0x000804024c7b7b68 0x000040201263dbdb 0x200000003fffffef 0xf100000001ffffff

def z1254 : W := mkw 0x5ff7fbfd91000000 0x72ffbfdfec880000 0xfffffffffd00001d 0x0fffffffffe80000

def z1255 : W := mkw 0x8a18ac56dd18b8a4 0x0450c562b6e8c5c5 0xfe38ffffff18ffff 0x3ff1c7fffff8c7ff

def z1256 : W := mkw 0x9fbec0003bd6c000 0x9cfdf60001deb600 0xffffe0703ffff8ef 0xdfffff0381ffffc7

def z1257 : W := mkw 0x20401f6037a016c1 0x210200fb01bd00b6 0x67c01ff03fe01fef 0xbb3e00ff81ff00ff

def z1258 : W := mkw 0x55f7f3bd80000000 0x72afbf9dec000000 0xddffff8fc0000010 0x0eeffffc7e000000

def z1259 : W := mkw 0x5e75bbfd80000000 0x62f3addfec000000 0xde3fffffc0000010 0x0ef1fffffe000000

def z1260 : W := mkw 0x5ff6e97480000000 0x72ffb74ba4000000 0xdffffc7fc0000010 0x0effffe3fe000000

def z1261 : W := mkw 0x800804025d18b8a4 0x0400402012e8c5c5 0x000000003c18e004 0x0000000001e0c700

def z1262 : W := mkw 0xdff7fbfd91c2e0a4 0xf6ffbfdfec8e1705 0xdfffffffc1e0e0f1 0x9efffffffe0f0707

def z1263 : W := mkw 0x9ebec0003b56c000 0x0cf5f60001dab600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1264 : W := mkw 0x008a400008524000 0x0004520000429200 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1265 : W := mkw 0x0a10a85480000000 0x00508542a4000000 0x9838fc0fc0000010 0x04c1c7e07e000000

def z1266 : W := mkw 0x202d168b4c1d1d02 0x090168b45a60e8e8 0xf83f1f8ffc1f1f1c 0x6fc1f8fc7fe0f8f8

def z1267 : W := mkw 0x5ff7fbfd80424000 0x72ffbfdfec021200 0xdfffffffc1e0e011 0x8efffffffe0f0700

def z1268 : W := mkw 0x2b401f6015a016c1 0x215a00fb00ad00b6 0x7bc01ff03de01fed 0xbbde00ff81ef00ff

def z1269 : W := mkw 0x5ff7fbfd91e262e9 0x72ffbfdfec8f1317 0xdfffffffc1e0e0f1 0x9efffffffe0f0707

def z1270 : W := mkw 0x9fbec8403bd6c081 0xbcfdf64201deb604 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1271 : W := mkw 0x0a10800000000000 0x0050840000000000 0xda38fc0fc0000010 0x0ed1c7e07e000000

def z1272 : W := mkw 0x4bd2e97491e262e9 0x725e974ba48f1317 0x03c0e07001e0e0e1 0x901e0703800f0707

def z1273 : W := mkw 0x800804025d18b8a4 0x0400402012e8c5c5 0x000000003c0018e4 0x1000000001e000c7

def z1274 : W := mkw 0x14253add80000000 0x00a129d6ec000000 0xdc3f1fffc0000010 0x0ee1f8fffe000000

def z1275 : W := mkw 0xbfbed2003bd6c400 0x9dfdf69001deb620 0xbfffe3803fffe70f 0xedffff1c01ffff38

def z1276 : W := mkw 0x8a10ac549500b0a4 0x04508562a4a80585 0xfa38fc7ffd00f8fd 0x1fd1c7e3ffe807c7

def z1277 : W := mkw 0x3440172037a016c1 0x01a200b901bd00b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1278 : W := mkw 0x74ef57ab6e7f7f6a 0x0ba77abd5b73fbfb 0x25c703803fffffef 0xf12e381c01ffffff

def z1279 : W := mkw 0x3e401f60372016c0 0x01f200fb01b900b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1280 : W := mkw 0x94bec0002a56c000 0x9ca5f6000152b600 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1281 : W := mkw 0xcbd2e97491e2e2ec 0x965e974ba48f1717 0x03c0e07001e0e0e1 0x901e0703800f0707

def z1282 : W := mkw 0x00c26136006a6a60 0x00061309b0035353 0xe7c7e3fe03ffffeb 0xff3e3f1ff01fffff

def z1283 : W := mkw 0x3f40132033a00641 0x21fa0099019d0032 0x7fc003f03fe01fef 0xbbfe001f81ff00ff

def z1284 : W := mkw 0x1f34ba5580000000 0x70f9a5d2ac000000 0x58381c7fc0000010 0x02c1c0e3fe000000

def z1285 : W := mkw 0x5ff7fbfd80424000 0x72ffbfdfec021200 0xdfffffffc01fe010 0x4efffffffe00ff00

def z1286 : W := mkw 0x1425128900050102 0x08a1289448002808 0xdc3f1f8fc0070010 0x4ee1f8fc7e003800

def z1287 : W := mkw 0x0a10a85480002020 0x00508542a4000101 0xda38fc7fc100e0f1 0x1ed1c7e3fe080707

def z1288 : W := mkw 0xbf3c9e41bf949481 0xfdf9e4f20dfca4a4 0x18381c01fc000014 0x00c1c0e00fe00000

def z1289 : W := mkw 0xbf509f6037a096c1 0xb5fa84fb01bd04b6 0x7fc01ff03fe01fef 0xbbfe00ff81ff00ff

def z1290 : W := mkw 0x200804026ebd1f43 0x090040201375e8fa 0x200000003eff1f0e 0xe100000001f7f8f8

def z1291 : W := mkw 0x9fbec8403bd6c080 0x9cfdf64201deb604 0xbfffe0703fffe0ef 0xddffff0381ffff07

def z1292 : W := mkw 0x8b18ac56dd98b8a4 0x9458c562b6ecc5c5 0xfa38fc7ffd18f8fd 0x1fd1c7e3ffe8c7c7

def z1293 : W := mkw 0x3e35badda2050502 0x09f1add6ed102828 0xde3fffffc2070712 0x6ef1fffffe103838

def z1294 : W := mkw 0x1f10a854b3800000 0x00f88542a59c0000 0xfff8fc7fffe0001f 0x8fffc7e3ffff0000

def z1295 : W := mkw 0x0a10a85480000000 0x00508542a4000000 0xfa38fc7fc118e019 0x0fd1c7e3fe08c700

def z1296 : W := mkw 0x4a51a9fc80000000 0x02528d4fe4000000 0xda38ffffc0000010 0x0ed1c7fffe000000

def z1297 : W := mkw 0xdff7fbfd91808000 0xf6ffbfdfec8c0400 0xdfffffffc0000010 0x0efffffffe000000

def z1298 : W := mkw 0xbfbed2003bd6c401 0xbdfdf69001deb620 0xbfffe0003fffe00f 0xcdffff0001ffff00

def z1299 : W := mkw 0x800804025d39bbec 0x0400402012e9cddf 0x200000003d18ffed 0x3100000001e8c7ff

def z1300 : W := mkw 0x8018ac56cc18b8a4 0x0400c562b660c5c5 0xf838fc7ffc18f8fc 0x1fc1c7e3ffe0c7c7

def z1301 : W := mkw 0x60cb45aa6e7f5f4a 0x0b065a2d5373fafa 0x25c703803eff1f0e 0xe12e381c01f7f8f8

def z1302 : W := mkw 0xc08b609e085fe928 0x8e045b04f042ff49 0x8007e00e001fe000 0x44003f007000ff00

def z1303 : W := mkw 0x60413fff44293feb 0x230209fffa2149ff 0x40001fffc0001ff0 0x320000fffe0000ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(0,[z0,z1,z3,z7,z8,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z10]),(0,[z11,z0,z1,z3,z12,z5,z6]),(0,[z13,z0,z1,z3,z12,z5,z6]),(0,[z0,z1,z3,z8,z14,z5,z6]),(0,[z0,z1,z3,z8,z5,z15,z6]),(0,[z0,z1,z3,z8,z5,z6,z16]),(0,[z17,z0,z1,z3,z18,z5,z6]),(0,[z19,z0,z1,z3,z8,z5,z6]),(0,[z20,z0,z1,z3,z5,z6,z21])],[(0,[z22,z23,z0,z3,z8,z5,z6]),(0,[z24,z25,z1,z3,z8,z5,z6]),(0,[z26,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z27,z8,z5,z6]),(0,[z0,z28,z3,z8,z29,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z30]),(0,[z31,z0,z1,z3,z8,z5,z6])],[(1,[z0,z1,z3,z8,z5,z6]),(0,[z32,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z33]),(0,[z34,z0,z1,z3,z27,z5,z6]),(0,[z35,z0,z1,z3,z5,z6,z16]),(0,[z0,z1,z36,z3,z8,z5,z16]),(0,[z37,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z38,z6]),(0,[z0,z1,z39,z3,z8,z5,z6])],[(0,[z23,z1,z40,z3,z8,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z16]),(0,[z0,z1,z3,z8,z41,z5,z6]),(0,[z0,z1,z3,z4,z42,z5,z6]),(0,[z43,z0,z1,z3,z8,z5,z6]),(0,[z44,z0,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z45,z6]),(0,[z46,z0,z1,z3,z8,z5,z6]),(0,[z0,z47,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z48,z8,z5,z6]),(0,[z35,z0,z1,z49,z3,z5,z6]),(0,[z50,z0,z1,z51,z3,z5,z6]),(0,[z0,z1,z52,z3,z8,z5,z6]),(0,[z53,z54,z0,z1,z3,z8,z6])],[(0,[z0,z1,z55,z3,z8,z5,z6]),(0,[z56,z9,z0,z1,z3,z5,z6]),(0,[z11,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z57,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z58]),(0,[z0,z1,z3,z8,z59,z5,z6])],[(0,[z0,z1,z60,z3,z8,z5,z6]),(0,[z61,z0,z1,z3,z8,z5,z6]),(0,[z62,z0,z1,z3,z42,z5,z6]),(0,[z63,z1,z3,z8,z5,z6,z16]),(0,[z0,z1,z64,z3,z8,z5,z6])]],
   [[(0,[z11,z0,z1,z3,z65,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z66])],[(0,[z67,z0,z1,z3,z8,z5,z6]),(1,[z0,z1,z3,z8,z68,z5]),(0,[z69,z9,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z70,z6]),(0,[z0,z1,z3,z8,z5,z6,z71]),(0,[z72,z0,z1,z3,z8,z5,z6]),(1,[z20,z0,z1,z3,z5,z6]),(0,[z0,z73,z1,z3,z8,z5,z6]),(1,[z53,z54,z0,z1,z3,z8])],[(0,[z0,z1,z3,z74,z8,z5,z6]),(0,[z75,z0,z1,z3,z8,z65,z5]),(0,[z0,z1,z3,z8,z76,z5,z6]),(0,[z17,z0,z1,z3,z8,z5,z77]),(0,[z0,z1,z3,z8,z78,z5,z6])],[(0,[z79,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z80,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z81]),(0,[z11,z1,z3,z82,z8,z5,z6]),(0,[z0,z83,z1,z3,z84,z5,z6]),(0,[z0,z1,z85,z3,z8,z5,z6])],[(0,[z86,z0,z40,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z87]),(0,[z88,z0,z1,z8,z89,z5,z6]),(0,[z90,z0,z1,z3,z8,z5,z6]),(0,[z91,z0,z1,z51,z3,z5,z6])],[(0,[z0,z1,z3,z8,z92,z5,z6]),(0,[z9,z0,z1,z3,z78,z5,z6]),(1,[z0,z1,z3,z93,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z94]),(0,[z0,z1,z3,z8,z5,z6,z95]),(0,[z96,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z97])],[(0,[z69,z0,z1,z3,z8,z5,z6]),(0,[z11,z0,z1,z98,z3,z5,z6]),(0,[z99,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z100,z5,z6]),(0,[z0,z3,z8,z5,z6,z101,z102]),(0,[z0,z1,z85,z3,z8,z103,z5])],[(0,[z104,z9,z0,z1,z3,z5,z6]),(0,[z0,z1,z49,z3,z5,z6,z105]),(0,[z0,z1,z3,z8,z5,z6,z106])]],
   [[(0,[z35,z0,z1,z40,z3,z5,z6]),(0,[z0,z1,z3,z8,z107,z5,z6]),(1,[z108,z0,z1,z3,z5,z6]),(1,[z0,z1,z3,z5,z6,z109]),(1,[z13,z0,z49,z3,z5,z6]),(0,[z0,z1,z3,z8,z110,z5,z6]),(0,[z0,z83,z1,z3,z8,z111,z6]),(0,[z53,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z51,z3,z8,z5,z6])],[(0,[z9,z0,z1,z40,z3,z5,z6]),(0,[z86,z22,z0,z3,z8,z5,z6]),(0,[z11,z0,z0,z1,z3,z5,z6]),(0,[z25,z35,z0,z1,z3,z5,z6]),(0,[z75,z0,z3,z8,z5,z6,z112])],[(0,[z113,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z114,z5,z6]),(0,[z115,z0,z1,z3,z8,z5,z6])],[(0,[z0,z47,z1,z8,z5,z77,z6]),(0,[z13,z0,z49,z3,z8,z5,z6]),(0,[z116,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z51,z3,z8,z103,z5])],[(0,[z117,z0,z1,z3,z8,z5,z6]),(0,[z0,z118,z1,z3,z8,z5,z6]),(0,[z22,z0,z3,z8,z12,z5,z6]),(0,[z119,z0,z1,z3,z8,z5,z6])],[(0,[z24,z0,z1,z120,z8,z5,z6]),(1,[z121,z0,z1,z3,z8,z6]),(0,[z0,z1,z3,z8,z5,z122,z6]),(0,[z17,z0,z1,z3,z8,z5,z105])],[(0,[z0,z1,z120,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z123,z5,z6]),(0,[z124,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z125])],[(0,[z0,z1,z3,z8,z126,z5,z6]),(0,[z0,z1,z3,z8,z5,z127,z6]),(0,[z0,z128,z1,z3,z8,z5,z6]),(0,[z129,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z130,z8,z5,z6])]],
   [[(0,[z11,z23,z0,z1,z3,z5,z6]),(0,[z104,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z131,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z132]),(0,[z0,z83,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z133,z5,z6,z16]),(0,[z0,z1,z3,z134,z42,z5,z6])],[(0,[z86,z0,z1,z3,z42,z5,z6]),(0,[z0,z60,z3,z8,z89,z5,z6]),(1,[z135,z0,z1,z3,z5,z6]),(0,[z136,z0,z1,z3,z8,z5,z6]),(0,[z137,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z103,z5,z6,z105])],[(0,[z75,z0,z28,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z138,z5,z6]),(0,[z22,z0,z3,z8,z65,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z139]),(0,[z104,z0,z1,z8,z5,z6,z16]),(0,[z140,z0,z1,z3,z8,z5,z6])],[(0,[z22,z9,z0,z1,z3,z5,z6]),(1,[z141,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z142]),(0,[z0,z3,z8,z5,z6,z143,z16]),(0,[z35,z0,z1,z3,z5,z6,z144])],[(0,[z0,z1,z145,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z146,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z147]),(0,[z0,z1,z3,z8,z148,z5,z6])],[(0,[z11,z0,z1,z149,z3,z5,z6])],[(0,[z0,z1,z3,z8,z5,z6,z150]),(0,[z11,z0,z1,z3,z42,z5,z6]),(0,[z151,z0,z1,z3,z8,z5,z6]),(0,[z13,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z105]),(0,[z104,z0,z1,z3,z8,z6,z16]),(0,[z152,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z153])]],
   [[(0,[z154,z0,z1,z3,z8,z5,z6]),(0,[z50,z0,z1,z3,z8,z5,z6]),(0,[z35,z35,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z155,z5,z6])],[(1,[z0,z1,z3,z156,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z157]),(0,[z22,z0,z1,z3,z8,z5,z6]),(0,[z158,z0,z1,z49,z3,z5,z6]),(0,[z159,z0,z1,z3,z8,z5,z6]),(0,[z160,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z161]),(0,[z35,z91,z0,z1,z3,z5,z6])],[(0,[z9,z91,z0,z1,z3,z5,z6]),(0,[z0,z1,z162,z3,z8,z5,z6]),(0,[z0,z1,z3,z163,z8,z5,z6]),(0,[z0,z83,z3,z8,z111,z5,z6]),(0,[z0,z1,z3,z164,z8,z5,z6])],[(0,[z0,z165,z1,z3,z8,z5,z6]),(0,[z35,z166,z0,z1,z3,z5,z6]),(0,[z35,z0,z1,z3,z5,z6,z157]),(0,[z167,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z8,z5,z168,z6]),(1,[z26,z0,z3,z8,z6,z169]),(0,[z0,z1,z3,z8,z170,z5,z6]),(0,[z0,z1,z85,z3,z8,z5,z102]),(0,[z0,z1,z3,z8,z171,z5,z6])],[(0,[z0,z1,z3,z8,z5,z6,z172]),(0,[z173,z0,z1,z3,z8,z5,z6]),(0,[z174,z0,z1,z3,z8,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z157]),(1,[z0,z1,z3,z175,z5,z6]),(0,[z158,z0,z1,z3,z12,z5,z6]),(0,[z0,z1,z2,z3,z8,z5,z6])],[(0,[z24,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z176,z3,z8,z5,z6]),(0,[z177,z9,z0,z1,z3,z5,z6]),(0,[z178,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z179,z8,z5,z6]),(0,[z180,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z181,z3,z8,z5,z6]),(0,[z17,z0,z1,z3,z8,z78,z5]),(0,[z182,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z51,z3,z103,z5,z6])],[(0,[z183,z0,z1,z3,z8,z5,z6]),(0,[z34,z1,z3,z8,z184,z5,z6]),(0,[z35,z34,z0,z1,z3,z5,z6]),(0,[z135,z0,z1,z3,z5,z6,z157]),(0,[z0,z1,z3,z8,z5,z185,z6])],[(0,[z0,z1,z186,z3,z8,z5,z6]),(0,[z9,z34,z0,z1,z3,z5,z6]),(0,[z0,z1,z187,z3,z8,z5,z6]),(0,[z167,z0,z1,z85,z3,z8,z5]),(0,[z188,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z189,z5,z6]),(0,[z91,z0,z1,z3,z8,z5,z6])]],
   [[(0,[z0,z1,z3,z190,z8,z5,z6]),(0,[z0,z191,z1,z3,z8,z5,z6])],[(0,[z166,z0,z1,z3,z192,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z193]),(0,[z0,z1,z194,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z195,z6]),(0,[z0,z1,z196,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z197,z5,z6]),(0,[z198,z0,z1,z3,z42,z5,z6])],[(0,[z177,z0,z1,z3,z8,z5,z6]),(0,[z11,z0,z1,z3,z5,z6,z112]),(0,[z91,z0,z1,z3,z8,z103,z5])],[(1,[z0,z1,z3,z8,z199,z6]),(0,[z34,z0,z1,z200,z3,z8,z6]),(1,[z46,z1,z3,z8,z5,z157]),(0,[z0,z1,z3,z8,z201,z5,z6]),(0,[z0,z1,z3,z8,z5,z202,z6])],[(0,[z0,z1,z3,z203,z42,z5,z6]),(0,[z0,z1,z204,z3,z8,z5,z6]),(0,[z205,z0,z1,z3,z8,z5,z6]),(0,[z17,z0,z1,z3,z42,z5,z6]),(1,[z0,z1,z3,z206,z42,z6]),(0,[z0,z1,z3,z206,z8,z42,z6]),(1,[z207,z0,z1,z3,z5,z6]),(0,[z208,z0,z1,z3,z8,z5,z6]),(1,[z0,z1,z3,z209,z5,z6])],[(0,[z0,z1,z3,z82,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z210]),(0,[z34,z0,z1,z3,z8,z184,z6]),(0,[z0,z1,z3,z12,z42,z5,z6]),(0,[z0,z1,z3,z8,z211,z5,z6]),(0,[z0,z212,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z213,z5,z6])],[(0,[z0,z1,z3,z8,z214,z5,z6]),(0,[z177,z11,z0,z1,z3,z5,z6]),(0,[z215,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z216,z8,z5,z6])],[(0,[z11,z0,z1,z3,z5,z6,z21]),(0,[z34,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z217,z3,z8,z5,z6])]],
   [[(0,[z218,z0,z1,z3,z8,z5,z6]),(1,[z0,z1,z3,z219,z5,z6]),(0,[z35,z0,z1,z51,z3,z5,z6])],[(0,[z220,z0,z1,z3,z8,z5,z6]),(0,[z0,z221,z1,z3,z8,z5,z6]),(0,[z9,z0,z1,z51,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z222]),(1,[z0,z1,z3,z8,z223,z5]),(0,[z224,z35,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z206,z8,z5,z6]),(0,[z35,z0,z1,z3,z8,z6,z225]),(0,[z0,z1,z3,z8,z5,z6,z226])],[(0,[z227,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z228,z5,z6])],[(0,[z0,z1,z229,z3,z8,z5,z6]),(1,[z158,z0,z3,z12,z5,z6]),(0,[z0,z1,z3,z8,z5,z230,z16]),(0,[z54,z0,z1,z3,z8,z78,z5])],[(0,[z23,z0,z28,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z231]),(0,[z0,z1,z232,z3,z8,z5,z6])],[(0,[z233,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z234,z6])],[(0,[z0,z1,z3,z42,z5,z6,z235]),(0,[z236,z0,z1,z3,z8,z5,z6])],[(0,[z25,z9,z0,z1,z3,z5,z6]),(0,[z237,z0,z1,z3,z8,z5,z6]),(0,[z238,z0,z1,z3,z8,z5,z6]),(0,[z141,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z239])]],
   [[(0,[z0,z1,z3,z8,z184,z5,z6]),(0,[z34,z0,z1,z3,z8,z6,z235]),(0,[z0,z1,z3,z8,z223,z5,z6]),(0,[z0,z1,z240,z3,z8,z5,z6]),(0,[z75,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z225]),(0,[z241,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z242,z3,z42,z5,z6])],[],[(0,[z0,z1,z3,z8,z5,z243,z6]),(1,[z0,z60,z3,z8,z5,z6]),(0,[z9,z0,z1,z244,z3,z5,z6]),(0,[z11,z0,z1,z3,z5,z6,z105]),(0,[z35,z0,z1,z3,z184,z5,z6]),(0,[z54,z0,z1,z3,z42,z5,z6])],[(0,[z245,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z246,z5,z6]),(0,[z9,z0,z1,z3,z184,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z247]),(0,[z0,z1,z248,z3,z8,z5,z6]),(0,[z249,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z250,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z251,z6])],[(0,[z75,z11,z0,z1,z3,z5,z6]),(0,[z25,z0,z1,z3,z8,z5,z6]),(0,[z252,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z253,z6]),(0,[z0,z1,z3,z8,z133,z5,z6])],[(0,[z0,z254,z1,z3,z8,z5,z6]),(0,[z0,z1,z255,z3,z8,z5,z6])],[(1,[z0,z1,z3,z256,z5,z6]),(1,[z25,z1,z3,z8,z6,z235]),(0,[z0,z3,z8,z65,z5,z6,z112]),(0,[z35,z0,z1,z52,z3,z5,z6])],[(0,[z0,z1,z3,z8,z257,z5,z6]),(0,[z9,z167,z0,z1,z3,z5,z6]),(0,[z11,z0,z1,z3,z5,z6,z16]),(0,[z0,z1,z3,z8,z5,z6,z258]),(0,[z0,z1,z3,z8,z5,z6,z259]),(0,[z260,z0,z1,z3,z8,z5,z6])]],
   [[(0,[z261,z0,z1,z3,z8,z5,z6]),(0,[z25,z11,z0,z1,z3,z5,z6]),(0,[z17,z167,z0,z1,z3,z8,z5]),(0,[z0,z1,z3,z8,z262,z5,z6]),(0,[z0,z1,z3,z263,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z6,z264]),(0,[z0,z1,z3,z8,z5,z6,z265]),(0,[z11,z0,z1,z3,z5,z6,z33]),(0,[z13,z0,z1,z49,z3,z5,z6]),(0,[z0,z1,z3,z8,z266,z5,z6])],[(0,[z9,z1,z3,z8,z203,z5,z6]),(0,[z22,z0,z1,z3,z175,z5,z6]),(0,[z267,z0,z1,z3,z8,z5,z6]),(0,[z158,z0,z1,z3,z42,z5,z6])],[(0,[z0,z1,z3,z8,z5,z6,z268]),(0,[z0,z1,z120,z3,z219,z5,z6]),(0,[z46,z0,z1,z3,z8,z5,z269]),(0,[z270,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z271,z8,z5,z6]),(0,[z0,z1,z3,z272,z8,z5,z6]),(0,[z62,z50,z0,z1,z8,z5,z6]),(1,[z160,z0,z1,z3,z5,z6]),(0,[z0,z1,z200,z3,z42,z5,z6])],[(1,[z9,z11,z1,z3,z5,z6]),(0,[z9,z183,z0,z1,z3,z5,z6]),(0,[z273,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z274,z3,z8,z5,z6]),(0,[z62,z35,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z275])],[(0,[z86,z23,z1,z3,z8,z5,z6]),(0,[z276,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z277,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z278]),(0,[z0,z1,z279,z3,z8,z5,z6])],[(0,[z88,z0,z1,z3,z42,z5,z6]),(0,[z9,z0,z1,z3,z82,z5,z6]),(0,[z35,z0,z280,z1,z3,z5,z6]),(0,[z0,z1,z281,z3,z8,z5,z6]),(0,[z35,z0,z1,z3,z8,z42,z6]),(0,[z282,z0,z1,z3,z8,z5,z6])],[(0,[z1,z120,z3,z8,z184,z5,z6]),(0,[z9,z9,z0,z1,z3,z5,z6]),(0,[z0,z1,z283,z3,z8,z5,z6]),(0,[z22,z17,z0,z1,z8,z5,z6]),(0,[z284,z0,z1,z3,z8,z5,z6]),(0,[z124,z0,z3,z8,z5,z6,z16])]],
   [[(0,[z285,z0,z1,z3,z8,z5,z6]),(0,[z11,z0,z1,z3,z78,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z286]),(0,[z0,z1,z3,z12,z5,z6,z105]),(0,[z0,z83,z1,z3,z8,z6,z169]),(0,[z287,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z78,z6,z21])],[(0,[z288,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z8,z5,z6]),(0,[z141,z25,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z289,z6]),(0,[z0,z1,z200,z3,z290,z5,z6])],[(1,[z11,z0,z1,z3,z5,z6]),(0,[z25,z34,z1,z3,z8,z5,z6]),(0,[z0,z1,z28,z3,z42,z5,z6]),(0,[z0,z1,z291,z3,z8,z5,z6])],[(0,[z0,z1,z3,z292,z8,z5,z6]),(0,[z0,z293,z1,z3,z8,z5,z6]),(0,[z35,z0,z1,z3,z8,z5,z6])],[(0,[z0,z1,z294,z3,z8,z5,z6]),(0,[z11,z0,z1,z40,z3,z5,z6]),(0,[z9,z0,z1,z3,z8,z5,z6]),(0,[z46,z11,z0,z1,z3,z5,z6]),(0,[z0,z28,z3,z8,z12,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z295]),(0,[z0,z1,z3,z8,z5,z296,z6]),(1,[z0,z1,z3,z8,z5,z230]),(1,[z0,z1,z36,z3,z8,z5]),(0,[z35,z0,z1,z3,z297,z5,z6])],[(0,[z166,z0,z1,z3,z298,z5,z6]),(1,[z0,z1,z3,z192,z5,z6]),(0,[z299,z0,z1,z3,z8,z5,z6]),(0,[z300,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z301,z5,z6]),(0,[z302,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z303]),(0,[z0,z304,z1,z3,z8,z5,z6]),(0,[z0,z305,z1,z3,z8,z5,z6]),(0,[z53,z35,z0,z1,z3,z5,z6])],[(0,[z306,z0,z1,z3,z8,z5,z6]),(0,[z135,z0,z1,z3,z8,z5,z6])],[(0,[z9,z13,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z307,z5,z6]),(0,[z35,z0,z1,z3,z78,z5,z6]),(0,[z308,z0,z1,z3,z8,z5,z6])]],
   [[(0,[z309,z0,z1,z3,z8,z5,z6]),(0,[z310,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z311,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z312,z6])],[(0,[z299,z11,z0,z1,z3,z5,z6]),(0,[z313,z0,z1,z8,z5,z6,z112])],[(0,[z23,z0,z1,z3,z8,z5,z6]),(0,[z314,z0,z1,z85,z3,z8,z5])],[(0,[z0,z1,z98,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z315,z6]),(0,[z0,z1,z3,z8,z93,z5,z6]),(0,[z0,z28,z3,z8,z65,z5,z6]),(0,[z26,z0,z1,z3,z42,z5,z6])],[(0,[z0,z1,z316,z3,z8,z5,z6]),(0,[z0,z1,z3,z317,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z235]),(0,[z0,z1,z3,z42,z111,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z143])],[(0,[z0,z1,z3,z8,z318,z5,z6]),(0,[z319,z0,z1,z3,z8,z5,z6]),(1,[z22,z0,z8,z29,z5,z6]),(1,[z104,z0,z1,z8,z6,z16]),(0,[z0,z1,z3,z8,z5,z6,z239])],[(0,[z86,z35,z0,z1,z3,z5,z6]),(0,[z108,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z109]),(0,[z320,z0,z1,z3,z8,z5,z6]),(0,[z321,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z322,z5,z6])],[(0,[z9,z0,z1,z3,z5,z6,z235]),(0,[z0,z1,z3,z8,z5,z323,z6]),(0,[z324,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z325,z5,z6]),(0,[z0,z1,z3,z8,z5,z326,z6]),(0,[z0,z1,z327,z3,z8,z5,z6])]],
   [[(0,[z0,z1,z3,z8,z89,z5,z6]),(0,[z0,z1,z3,z328,z8,z5,z6])],[(0,[z17,z0,z1,z3,z329,z5,z6]),(0,[z330,z35,z0,z1,z3,z5,z6]),(0,[z53,z0,z1,z3,z8,z78,z6]),(0,[z20,z0,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z331,z6]),(0,[z35,z0,z1,z3,z89,z5,z6]),(0,[z9,z0,z1,z3,z5,z323,z6]),(0,[z0,z1,z3,z184,z5,z6,z332]),(0,[z0,z1,z3,z8,z333,z5,z6]),(1,[z91,z0,z1,z3,z5,z105])],[(0,[z0,z1,z3,z8,z5,z6,z334]),(0,[z0,z1,z40,z3,z8,z5,z6]),(0,[z9,z0,z1,z3,z89,z5,z6]),(0,[z121,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z335,z5,z6])],[(0,[z121,z0,z1,z3,z8,z89,z6]),(0,[z0,z1,z336,z3,z8,z5,z6]),(0,[z0,z1,z49,z3,z8,z5,z6]),(0,[z1,z3,z8,z5,z6,z337,z16]),(0,[z224,z0,z1,z3,z8,z5,z6])],[(0,[z338,z0,z1,z3,z8,z5,z6]),(0,[z339,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z169]),(0,[z0,z1,z3,z8,z5,z6,z340])],[(0,[z46,z0,z1,z85,z3,z8,z5]),(0,[z0,z1,z3,z42,z341,z5,z6]),(0,[z0,z1,z3,z8,z103,z5,z6]),(0,[z0,z1,z342,z3,z8,z5,z6])],[(0,[z11,z0,z1,z3,z5,z6,z157]),(0,[z343,z0,z1,z3,z8,z5,z6]),(0,[z313,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z344,z3,z8,z5,z6])]],
   [[(0,[z0,z1,z3,z8,z345,z5,z6]),(1,[z0,z1,z3,z57,z5,z6]),(0,[z0,z1,z3,z8,z5,z346,z6]),(0,[z347,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z134,z5,z6])],[(0,[z9,z0,z1,z3,z103,z5,z6]),(0,[z108,z0,z1,z3,z5,z6,z235]),(0,[z0,z1,z3,z348,z8,z5,z6]),(0,[z349,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z84,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z350])],[(0,[z351,z0,z1,z40,z3,z5,z6]),(0,[z11,z34,z0,z1,z3,z5,z6]),(1,[z0,z1,z3,z5,z6,z352]),(0,[z353,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z354,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z355,z6]),(0,[z356,z0,z1,z3,z8,z5,z6]),(0,[z357,z35,z0,z1,z3,z5,z6])],[(0,[z86,z0,z28,z3,z8,z5,z6]),(0,[z24,z9,z0,z1,z3,z5,z6]),(0,[z178,z9,z0,z1,z3,z5,z6]),(0,[z11,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z5,z6,z358]),(0,[z0,z1,z3,z297,z8,z5,z6]),(0,[z0,z1,z359,z3,z8,z5,z6])],[(0,[z360,z0,z1,z3,z8,z5,z6]),(0,[z0,z361,z3,z8,z89,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z362]),(0,[z363,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z5,z77,z6]),(0,[z0,z1,z3,z209,z8,z5,z6])],[(0,[z0,z1,z3,z5,z6,z109,z157]),(0,[z0,z1,z3,z8,z364,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z365]),(0,[z0,z1,z200,z3,z8,z341,z6]),(0,[z0,z366,z1,z3,z8,z5,z6])],[(0,[z25,z1,z120,z3,z8,z5,z6]),(0,[z367,z9,z0,z1,z3,z5,z6])],[(0,[z1,z120,z3,z8,z89,z5,z6]),(0,[z0,z1,z3,z8,z156,z5,z6]),(0,[z50,z11,z0,z1,z3,z5,z6]),(1,[z167,z1,z3,z8,z5,z269]),(0,[z0,z1,z3,z8,z368,z5,z6])]],
   [[(0,[z0,z1,z3,z369,z8,z5,z6]),(0,[z360,z11,z0,z1,z3,z5,z6]),(0,[z22,z11,z0,z1,z3,z5,z6]),(0,[z370,z0,z1,z3,z8,z5,z6]),(0,[z371,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z4,z5,z6]),(0,[z0,z1,z3,z8,z5,z372,z6])],[(0,[z373,z0,z1,z3,z8,z5,z6]),(0,[z13,z0,z28,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z65,z5,z6]),(0,[z0,z1,z374,z3,z8,z5,z6]),(0,[z104,z0,z1,z3,z42,z5,z6]),(0,[z160,z0,z1,z200,z3,z5,z6]),(0,[z17,z35,z0,z1,z3,z5,z6])],[(0,[z62,z9,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z175,z5,z6]),(0,[z314,z0,z1,z3,z8,z5,z112]),(0,[z35,z0,z1,z3,z4,z5,z6]),(0,[z375,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z376,z3,z8,z5,z6])],[(0,[z367,z0,z1,z3,z8,z5,z6]),(0,[z9,z0,z1,z3,z4,z5,z6]),(0,[z377,z0,z1,z3,z8,z5,z6]),(1,[z0,z1,z3,z378,z5,z6]),(0,[z0,z379,z1,z3,z8,z5,z6]),(0,[z380,z0,z1,z3,z8,z5,z6]),(0,[z381,z0,z1,z3,z8,z5,z6])],[(0,[z24,z11,z0,z1,z3,z5,z6]),(0,[z11,z0,z1,z51,z3,z5,z6]),(1,[z0,z1,z3,z5,z6,z382]),(1,[z62,z50,z0,z1,z5,z6]),(1,[z0,z1,z3,z8,z383,z5])],[],[(0,[z91,z11,z0,z1,z3,z5,z6]),(0,[z46,z167,z1,z3,z8,z5,z6]),(1,[z0,z83,z3,z8,z111,z6])],[(0,[z9,z158,z0,z1,z3,z5,z6]),(1,[z0,z1,z3,z27,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z384]),(0,[z62,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z385,z3,z8,z5,z6]),(0,[z386,z0,z1,z3,z8,z5,z6])]],
   [[(0,[z1,z3,z82,z8,z203,z5,z6]),(0,[z0,z1,z3,z8,z5,z387,z6]),(0,[z0,z1,z3,z8,z5,z6,z388]),(0,[z17,z0,z1,z8,z5,z6,z102]),(0,[z389,z0,z1,z3,z8,z5,z6])],[(0,[z390,z0,z1,z3,z8,z5,z6]),(1,[z0,z1,z3,z298,z5,z6]),(0,[z391,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z392]),(1,[z313,z0,z1,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z393,z6])],[(0,[z11,z0,z1,z3,z206,z5,z6]),(0,[z0,z1,z3,z8,z5,z394,z6]),(0,[z0,z1,z3,z8,z111,z5,z6]),(0,[z0,z1,z3,z8,z395,z5,z6]),(0,[z396,z0,z1,z3,z8,z5,z6]),(0,[z53,z54,z0,z1,z3,z8,z5])],[(0,[z397,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z398]),(0,[z174,z0,z1,z120,z3,z5,z6]),(0,[z53,z9,z0,z1,z3,z5,z6]),(0,[z399,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z400,z5,z6]),(0,[z0,z1,z3,z401,z8,z5,z6]),(0,[z0,z1,z3,z8,z402,z5,z6])],[(0,[z0,z1,z3,z403,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z404,z6]),(0,[z167,z0,z1,z3,z8,z5,z157]),(0,[z22,z13,z0,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z405]),(0,[z0,z406,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z407]),(0,[z0,z1,z3,z8,z5,z6,z408])],[(1,[z351,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z409,z8,z5,z6]),(0,[z35,z88,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z111,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z410]),(0,[z0,z1,z3,z8,z5,z6,z411]),(0,[z0,z1,z3,z42,z5,z6,z102]),(1,[z0,z1,z3,z412,z5,z6])],[(0,[z9,z88,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z219,z5,z6]),(0,[z11,z0,z1,z3,z184,z5,z6]),(0,[z413,z0,z1,z3,z8,z5,z6]),(0,[z414,z0,z1,z3,z8,z5,z6])],[(0,[z166,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z369,z89,z5,z6]),(0,[z0,z415,z1,z3,z8,z5,z6]),(0,[z416,z0,z1,z3,z8,z5,z6]),(1,[z0,z1,z85,z8,z5,z77])]],
   [[(0,[z53,z0,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z417,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z418]),(0,[z22,z26,z0,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z29,z5,z6]),(1,[z413,z0,z1,z3,z8,z5]),(0,[z0,z1,z3,z8,z5,z6,z419]),(0,[z0,z1,z2,z3,z42,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z337]),(0,[z35,z0,z1,z3,z206,z5,z6]),(0,[z0,z420,z1,z3,z8,z5,z6])],[(0,[z9,z0,z1,z3,z206,z5,z6]),(0,[z0,z1,z8,z341,z5,z6,z16])],[(0,[z0,z1,z3,z8,z5,z6,z6]),(0,[z0,z1,z3,z8,z421,z5,z6]),(0,[z35,z0,z1,z3,z29,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z422]),(0,[z0,z1,z49,z3,z4,z5,z6]),(0,[z35,z75,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z423,z5,z6]),(0,[z0,z1,z3,z8,z5,z424,z6]),(1,[z35,z0,z1,z3,z6,z225])],[(0,[z0,z1,z425,z3,z8,z5,z6]),(0,[z86,z9,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z29,z5,z6]),(0,[z9,z75,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z426]),(0,[z427,z0,z1,z3,z8,z5,z6]),(0,[z54,z0,z1,z3,z171,z5,z6])],[(0,[z46,z1,z3,z8,z5,z6,z157]),(0,[z17,z75,z0,z1,z3,z8,z5]),(0,[z0,z1,z36,z3,z8,z5,z6]),(0,[z35,z0,z1,z3,z5,z424,z6]),(0,[z0,z1,z428,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z429,z6]),(0,[z9,z0,z1,z28,z3,z5,z6])],[(0,[z330,z9,z0,z1,z3,z5,z6]),(0,[z9,z50,z0,z1,z3,z5,z6]),(0,[z0,z1,z149,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z430,z5,z6]),(0,[z177,z0,z1,z3,z42,z5,z6]),(0,[z0,z431,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z432]),(0,[z0,z1,z433,z3,z8,z5,z6])]],
   [[(0,[z0,z83,z1,z3,z8,z5,z6]),(0,[z0,z3,z8,z111,z5,z6,z169]),(0,[z0,z1,z3,z434,z8,z5,z6]),(0,[z0,z1,z435,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z42,z5,z6])],[(0,[z86,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z436,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z437,z5,z6]),(0,[z11,z0,z1,z3,z82,z5,z6]),(0,[z35,z167,z0,z1,z3,z5,z6]),(0,[z0,z1,z85,z3,z8,z5,z77]),(0,[z0,z1,z3,z8,z5,z438,z6]),(0,[z0,z1,z3,z8,z5,z6,z439])],[(0,[z0,z1,z440,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z441,z5,z6]),(1,[z308,z0,z1,z3,z5,z6])],[(0,[z0,z1,z8,z5,z77,z6,z102])],[(0,[z0,z1,z3,z8,z68,z89,z5]),(0,[z330,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z256,z5,z6]),(0,[z104,z25,z0,z1,z3,z8,z6]),(0,[z0,z1,z3,z8,z442,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z443]),(0,[z35,z314,z0,z1,z3,z5,z6]),(1,[z17,z0,z1,z8,z5,z102]),(0,[z0,z1,z3,z8,z444,z5,z6])],[(0,[z9,z314,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z5,z77,z6]),(0,[z445,z0,z1,z3,z8,z5,z6])],[(0,[z285,z9,z0,z1,z3,z5,z6]),(0,[z17,z314,z0,z1,z3,z8,z5]),(0,[z446,z0,z1,z3,z8,z5,z6]),(0,[z447,z0,z1,z3,z8,z5,z6])],[(0,[z9,z0,z1,z3,z256,z5,z6]),(0,[z11,z0,z1,z3,z8,z5,z6]),(0,[z448,z0,z1,z3,z8,z5,z6]),(0,[z13,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z51,z49,z3,z5,z6]),(1,[z0,z3,z8,z5,z6,z143])]],
   [[(0,[z35,z0,z1,z3,z82,z5,z6]),(0,[z0,z1,z449,z3,z8,z5,z6]),(0,[z450,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z451,z8,z5,z6]),(0,[z0,z452,z1,z3,z8,z5,z6]),(1,[z37,z0,z3,z8,z5,z6]),(0,[z0,z453,z1,z3,z8,z5,z6])],[(0,[z35,z9,z0,z1,z3,z5,z6]),(0,[z207,z0,z1,z3,z42,z5,z6])],[(0,[z0,z1,z51,z3,z12,z5,z6])],[(0,[z0,z1,z3,z8,z199,z5,z6]),(0,[z0,z1,z3,z454,z8,z5,z6]),(0,[z167,z0,z1,z3,z8,z5,z6]),(0,[z455,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z112]),(1,[z0,z1,z3,z8,z5,z456]),(0,[z104,z0,z1,z3,z8,z341,z6]),(0,[z0,z1,z457,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z458])],[(0,[z86,z166,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z199,z89,z6]),(0,[z0,z1,z85,z3,z8,z5,z105]),(0,[z459,z35,z0,z1,z3,z5,z6]),(0,[z35,z54,z0,z1,z3,z5,z6])],[(0,[z9,z54,z0,z1,z3,z5,z6]),(0,[z11,z0,z1,z3,z307,z5,z6]),(0,[z0,z1,z3,z8,z460,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z461]),(0,[z0,z1,z3,z5,z6,z382,z169]),(0,[z357,z0,z1,z3,z8,z5,z6]),(0,[z462,z0,z1,z3,z8,z5,z6])],[(0,[z26,z0,z1,z3,z8,z111,z6]),(1,[z0,z1,z3,z84,z5,z6]),(0,[z62,z0,z1,z3,z4,z5,z6])],[(1,[z0,z1,z3,z369,z5,z6]),(0,[z17,z9,z0,z1,z3,z5,z6]),(0,[z62,z0,z1,z2,z8,z5,z6])]],
   [[(0,[z0,z1,z3,z8,z463,z5,z6]),(0,[z26,z35,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z21]),(0,[z0,z1,z3,z8,z5,z6,z464])],[(0,[z166,z1,z40,z3,z8,z5,z6]),(0,[z0,z1,z465,z3,z8,z5,z6]),(0,[z35,z13,z0,z1,z3,z5,z6]),(0,[z75,z0,z1,z85,z3,z8,z5]),(0,[z314,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z51,z3,z8,z5,z105])],[(0,[z466,z0,z1,z3,z8,z5,z6]),(0,[z11,z0,z1,z3,z5,z6,z235]),(0,[z35,z11,z0,z1,z3,z5,z6]),(0,[z467,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z2,z8,z4,z5,z6]),(0,[z17,z0,z1,z85,z8,z5,z6])],[(0,[z0,z1,z3,z8,z468,z5,z6]),(1,[z88,z1,z120,z8,z5,z6]),(0,[z9,z11,z0,z1,z3,z5,z6]),(0,[z469,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z470,z3,z8,z5,z6]),(0,[z0,z471,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z102]),(0,[z472,z35,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z200,z3,z5,z6]),(0,[z0,z1,z3,z473,z8,z5,z6]),(1,[z0,z1,z3,z474,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z475]),(0,[z17,z0,z1,z3,z8,z5,z6]),(0,[z476,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z412,z5,z6,z21])],[(1,[z23,z40,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z477,z5,z6]),(0,[z0,z1,z3,z8,z478,z5,z6]),(0,[z0,z1,z3,z42,z5,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z231])],[(0,[z11,z0,z1,z3,z89,z5,z6]),(0,[z0,z1,z3,z8,z5,z479,z6]),(0,[z9,z0,z1,z3,z5,z6,z102]),(0,[z26,z0,z83,z3,z8,z5,z6])],[(0,[z480,z0,z1,z3,z8,z5,z6]),(0,[z481,z0,z1,z3,z8,z5,z6]),(1,[z86,z166,z3,z8,z5,z6]),(0,[z34,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z5,z269,z6]),(0,[z482,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z483,z5,z6]),(0,[z484,z0,z1,z3,z8,z5,z6]),(0,[z17,z0,z1,z3,z8,z103,z5])]],
   [[(0,[z17,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z485,z8,z5,z6]),(0,[z486,z0,z1,z3,z8,z5,z6]),(0,[z0,z49,z3,z8,z12,z5,z6]),(0,[z0,z487,z1,z3,z8,z5,z6])],[(0,[z35,z0,z1,z3,z5,z6,z235]),(0,[z488,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z489,z5,z6]),(0,[z0,z1,z3,z8,z383,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z225])],[(0,[z0,z1,z490,z3,z8,z5,z6]),(0,[z35,z46,z0,z1,z3,z5,z6]),(0,[z0,z491,z1,z3,z8,z5,z6]),(0,[z50,z0,z1,z3,z12,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z492]),(0,[z493,z0,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z6,z494]),(0,[z9,z46,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z495]),(1,[z238,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z496,z6]),(1,[z0,z1,z3,z42,z5,z6]),(0,[z35,z0,z1,z3,z5,z6,z225]),(0,[z0,z1,z3,z42,z5,z6,z105])],[(0,[z9,z0,z1,z3,z5,z6,z225]),(0,[z11,z0,z1,z3,z103,z5,z6]),(0,[z17,z46,z0,z1,z3,z8,z5]),(0,[z0,z1,z85,z3,z8,z78,z5])],[(0,[z351,z0,z1,z3,z8,z5,z6]),(0,[z497,z0,z1,z3,z8,z5,z6]),(0,[z46,z0,z1,z3,z42,z5,z6]),(0,[z0,z498,z1,z3,z8,z5,z6]),(0,[z17,z0,z47,z1,z8,z5,z6]),(0,[z0,z47,z1,z3,z42,z5,z6]),(0,[z26,z0,z28,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z499,z6]),(0,[z158,z0,z3,z8,z12,z5,z6]),(0,[z0,z1,z3,z500,z8,z5,z6]),(1,[z0,z1,z3,z8,z78,z21]),(0,[z0,z501,z1,z3,z8,z5,z6])],[(0,[z88,z0,z1,z120,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z502]),(0,[z0,z1,z3,z8,z5,z6,z503]),(0,[z0,z1,z3,z8,z5,z6,z504]),(0,[z0,z1,z505,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z506,z6]),(0,[z0,z1,z3,z8,z203,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z507]),(0,[z50,z0,z1,z2,z3,z5,z6]),(0,[z508,z0,z1,z3,z8,z5,z6])]],
   [[(0,[z509,z0,z1,z3,z8,z5,z6]),(0,[z11,z0,z1,z3,z5,z510,z6]),(0,[z0,z511,z1,z3,z8,z5,z6]),(0,[z0,z1,z512,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z16]),(0,[z0,z1,z3,z8,z5,z6,z513]),(0,[z0,z1,z242,z3,z8,z5,z6])],[(0,[z466,z0,z1,z3,z89,z5,z6]),(0,[z34,z0,z1,z3,z93,z5,z6]),(0,[z1,z3,z8,z5,z269,z6,z157]),(0,[z22,z75,z0,z3,z8,z5,z6]),(1,[z314,z0,z3,z8,z65,z5]),(1,[z0,z1,z3,z290,z5,z6])],[(0,[z9,z0,z1,z3,z203,z5,z6]),(0,[z413,z0,z1,z3,z8,z29,z5]),(0,[z0,z1,z3,z8,z514,z5,z6]),(0,[z54,z0,z1,z3,z8,z5,z6])],[(0,[z0,z1,z515,z3,z8,z5,z6]),(0,[z0,z1,z85,z3,z42,z5,z6]),(0,[z35,z0,z1,z3,z103,z5,z6])],[(0,[z0,z516,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z517,z5,z6])],[(0,[z0,z518,z1,z3,z8,z5,z6]),(0,[z11,z0,z1,z3,z156,z5,z6]),(0,[z0,z1,z3,z8,z5,z510,z6]),(1,[z0,z1,z3,z348,z5,z6]),(0,[z519,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z29,z42,z5,z6])],[(0,[z0,z1,z3,z89,z42,z5,z6]),(0,[z9,z0,z1,z465,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z520,z6]),(0,[z104,z35,z0,z1,z3,z5,z6]),(1,[z0,z1,z200,z8,z341,z6]),(0,[z0,z1,z3,z8,z5,z6,z521]),(0,[z0,z1,z3,z8,z522,z5,z6])],[(0,[z523,z0,z1,z3,z8,z5,z6]),(0,[z0,z524,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z223,z29,z5]),(0,[z525,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z526,z8,z5,z6])]],
   [[(0,[z0,z1,z3,z8,z5,z6,z352]),(0,[z50,z0,z1,z3,z8,z5,z456]),(0,[z0,z1,z3,z8,z5,z6,z527]),(0,[z0,z1,z51,z3,z42,z5,z6]),(0,[z91,z0,z1,z3,z8,z5,z105])],[(0,[z0,z0,z1,z3,z8,z5,z6]),(0,[z86,z166,z0,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z358]),(0,[z26,z0,z3,z8,z5,z6,z169]),(0,[z75,z0,z1,z3,z8,z5,z112]),(0,[z0,z1,z3,z528,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z529,z6]),(0,[z158,z0,z1,z3,z8,z5,z6]),(0,[z530,z0,z1,z3,z8,z5,z6])],[(0,[z46,z0,z1,z3,z8,z5,z157]),(0,[z0,z531,z1,z3,z8,z5,z6]),(0,[z0,z1,z200,z3,z8,z5,z6]),(0,[z116,z0,z1,z3,z42,z5,z6])],[(0,[z0,z1,z3,z8,z532,z5,z6]),(0,[z0,z1,z533,z3,z8,z5,z6]),(0,[z238,z0,z1,z3,z5,z6,z169]),(0,[z0,z534,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z535]),(0,[z17,z0,z1,z3,z8,z5,z102])],[(0,[z0,z1,z3,z192,z8,z5,z6]),(0,[z0,z1,z3,z8,z536,z5,z6]),(0,[z0,z1,z3,z8,z5,z230,z6])],[(0,[z0,z1,z3,z537,z8,z5,z6]),(0,[z88,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z120,z3,z42,z5,z6]),(0,[z158,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z538,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z539])],[(0,[z63,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z540])]],
   [[(0,[z541,z0,z1,z40,z3,z5,z6]),(0,[z11,z0,z1,z3,z111,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z101]),(0,[z0,z1,z3,z542,z8,z5,z6])],[(0,[z11,z88,z0,z1,z3,z5,z6]),(0,[z543,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z544,z3,z8,z5,z6]),(0,[z35,z158,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z378,z5,z6]),(1,[z63,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z6,z545]),(0,[z546,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z57,z184,z5,z6]),(0,[z0,z1,z28,z3,z8,z5,z6]),(0,[z22,z0,z1,z3,z474,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z382]),(0,[z547,z0,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z5,z6]),(0,[z0,z548,z1,z3,z8,z5,z6]),(1,[z0,z1,z3,z271,z5,z6]),(1,[z0,z435,z3,z8,z5,z6]),(0,[z0,z1,z200,z8,z341,z5,z6]),(1,[z0,z1,z3,z18,z5,z6])],[(0,[z24,z1,z3,z8,z184,z5,z6]),(0,[z9,z0,z1,z3,z454,z5,z6]),(0,[z9,z0,z47,z1,z3,z5,z6])],[(1,[z0,z1,z3,z5,z6,z332]),(0,[z0,z1,z3,z8,z5,z269,z6]),(0,[z0,z549,z1,z3,z8,z5,z6])],[(0,[z62,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z550,z3,z8,z5,z6]),(0,[z0,z1,z3,z329,z8,z5,z6]),(0,[z0,z1,z3,z8,z551,z5,z6])],[(0,[z0,z1,z3,z8,z298,z5,z6]),(0,[z0,z1,z3,z3,z8,z5,z6]),(0,[z11,z0,z1,z3,z29,z5,z6]),(0,[z0,z1,z3,z8,z552,z5,z6]),(0,[z459,z0,z1,z3,z8,z5,z6]),(0,[z35,z0,z1,z3,z111,z5,z6]),(0,[z553,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z554,z5,z6])]],
   [[(0,[z0,z1,z3,z8,z5,z6,z555]),(0,[z9,z0,z1,z3,z5,z269,z6]),(0,[z390,z11,z0,z1,z3,z5,z6]),(0,[z50,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z556]),(0,[z0,z1,z3,z8,z557,z5,z6])],[(0,[z11,z0,z1,z28,z3,z5,z6]),(0,[z11,z0,z1,z3,z5,z6,z169]),(0,[z22,z0,z1,z3,z42,z5,z6])],[(0,[z0,z1,z3,z8,z558,z5,z6]),(0,[z11,z0,z1,z3,z341,z5,z6]),(1,[z11,z1,z3,z82,z5,z6]),(0,[z559,z0,z1,z3,z8,z5,z6]),(0,[z104,z0,z1,z200,z8,z5,z6]),(0,[z560,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z477,z42,z5,z6])],[(0,[z0,z1,z561,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z562,z5,z6]),(0,[z0,z1,z3,z8,z563,z5,z6]),(0,[z0,z564,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z412,z5,z6])],[(0,[z0,z1,z3,z8,z565,z5,z6]),(0,[z0,z1,z3,z8,z5,z566,z6]),(0,[z177,z35,z0,z1,z3,z5,z6])],[(0,[z24,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z8,z567,z5,z6]),(0,[z0,z1,z3,z8,z568,z5,z6]),(0,[z569,z0,z1,z3,z8,z5,z6]),(0,[z570,z0,z1,z3,z8,z5,z6]),(0,[z571,z35,z0,z1,z3,z5,z6])],[(0,[z572,z0,z1,z3,z8,z5,z6]),(0,[z472,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z169]),(0,[z0,z1,z3,z8,z5,z6,z573])],[(0,[z574,z0,z1,z3,z8,z5,z6]),(0,[z53,z11,z0,z1,z3,z5,z6]),(0,[z575,z0,z1,z3,z8,z5,z6]),(0,[z576,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z341,z5,z6]),(0,[z188,z0,z1,z3,z42,z5,z6]),(0,[z91,z0,z1,z3,z42,z5,z6])]],
   [[(0,[z166,z23,z0,z3,z8,z5,z6]),(0,[z11,z314,z0,z1,z3,z5,z6]),(0,[z11,z0,z1,z3,z5,z77,z6]),(0,[z577,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z157]),(0,[z35,z0,z1,z28,z3,z5,z6]),(0,[z35,z0,z1,z3,z5,z6,z169]),(0,[z0,z1,z3,z8,z5,z6,z578]),(0,[z0,z1,z3,z8,z5,z6,z456]),(0,[z0,z1,z3,z579,z8,z5,z6]),(0,[z0,z191,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z580])],[(0,[z9,z0,z1,z3,z5,z6,z169]),(0,[z0,z1,z3,z8,z581,z5,z6]),(0,[z75,z314,z0,z3,z8,z5,z6]),(0,[z35,z50,z0,z1,z3,z5,z6]),(0,[z35,z0,z1,z3,z341,z5,z6])],[(0,[z9,z0,z1,z3,z341,z5,z6]),(0,[z582,z0,z1,z3,z8,z5,z6])],[(0,[z9,z0,z1,z49,z3,z5,z6]),(0,[z22,z0,z3,z8,z111,z5,z6]),(0,[z583,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z12,z5,z6]),(0,[z0,z1,z3,z8,z78,z5,z21])],[(0,[z577,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z584,z8,z5,z6]),(0,[z585,z0,z1,z3,z8,z5,z6]),(0,[z35,z0,z1,z281,z3,z5,z6]),(0,[z586,z0,z1,z3,z8,z5,z6])],[(0,[z24,z88,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z82,z42,z5,z6]),(0,[z35,z0,z1,z3,z12,z5,z6]),(0,[z0,z1,z8,z5,z6,z587,z112]),(0,[z0,z1,z3,z8,z5,z77,z6]),(0,[z588,z0,z1,z3,z8,z5,z6])],[(0,[z24,z0,z1,z8,z89,z5,z6]),(0,[z589,z0,z1,z3,z8,z5,z6]),(1,[z330,z0,z1,z3,z5,z6]),(0,[z9,z11,z1,z3,z8,z5,z6]),(0,[z9,z0,z1,z3,z12,z5,z6]),(0,[z590,z0,z1,z3,z8,z5,z6]),(0,[z591,z0,z1,z3,z8,z5,z6]),(0,[z26,z0,z1,z3,z8,z6,z169]),(0,[z592,z0,z1,z3,z8,z5,z6]),(0,[z0,z593,z1,z3,z8,z5,z6]),(0,[z37,z0,z3,z8,z5,z6,z102]),(0,[z594,z35,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z595])],[(0,[z99,z0,z1,z3,z8,z5,z6]),(0,[z0,z47,z1,z8,z29,z5,z6]),(0,[z35,z0,z1,z3,z5,z77,z6])]],
   [[(0,[z56,z0,z1,z3,z8,z5,z6]),(0,[z86,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z596,z3,z8,z5,z6]),(0,[z597,z0,z1,z3,z8,z5,z6]),(0,[z598,z0,z1,z3,z8,z5,z6]),(1,[z0,z1,z3,z329,z5,z6])],[(0,[z599,z0,z1,z3,z8,z5,z6]),(1,[z466,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z600,z6]),(1,[z174,z0,z1,z3,z5,z6]),(0,[z167,z0,z1,z3,z8,z5,z269]),(0,[z0,z1,z3,z8,z601,z5,z6]),(0,[z0,z1,z602,z3,z8,z5,z6]),(0,[z0,z1,z3,z206,z42,z5,z6]),(0,[z603,z0,z1,z3,z8,z5,z6])],[(0,[z604,z0,z1,z3,z8,z5,z6]),(1,[z9,z1,z3,z203,z5,z6]),(0,[z0,z1,z605,z3,z8,z5,z6]),(0,[z22,z0,z3,z8,z29,z5,z6]),(0,[z606,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z65,z5,z6]),(0,[z35,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z8,z607,z5,z6]),(0,[z35,z308,z0,z1,z3,z5,z6])],[(0,[z9,z0,z1,z2,z3,z5,z6]),(0,[z314,z0,z1,z3,z8,z65,z5]),(0,[z54,z0,z1,z3,z209,z5,z6])],[(0,[z0,z1,z3,z8,z608,z5,z6]),(0,[z609,z0,z1,z3,z8,z5,z6]),(0,[z35,z0,z1,z3,z65,z5,z6]),(0,[z50,z0,z1,z3,z8,z383,z5]),(0,[z0,z1,z3,z8,z5,z610,z6])],[(0,[z611,z0,z1,z3,z8,z5,z6]),(0,[z9,z0,z1,z3,z65,z5,z6]),(0,[z0,z612,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z348,z5,z269,z6]),(0,[z0,z1,z3,z8,z613,z5,z6])],[(0,[z0,z1,z3,z8,z614,z5,z6]),(0,[z0,z1,z3,z8,z5,z615,z6]),(0,[z11,z11,z0,z1,z3,z5,z6]),(0,[z13,z11,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z8,z5,z6,z616]),(0,[z617,z0,z1,z3,z8,z5,z6]),(0,[z11,z0,z83,z1,z3,z5,z6]),(0,[z11,z0,z1,z200,z3,z5,z6]),(0,[z618,z0,z1,z3,z8,z5,z6]),(0,[z619,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z620,z5,z6])]],
   [[(0,[z0,z1,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z621,z6]),(0,[z25,z0,z1,z200,z3,z8,z6]),(0,[z0,z1,z3,z8,z622,z5,z6]),(0,[z75,z0,z1,z3,z42,z5,z6]),(0,[z50,z0,z435,z3,z8,z5,z6]),(0,[z0,z1,z3,z623,z8,z5,z6]),(0,[z624,z0,z1,z3,z8,z5,z6])],[(0,[z625,z0,z1,z3,z8,z5,z6]),(0,[z9,z0,z1,z3,z5,z615,z6]),(0,[z11,z0,z1,z3,z5,z6,z102]),(0,[z0,z1,z3,z8,z626,z5,z6]),(0,[z50,z0,z1,z8,z4,z5,z6]),(0,[z104,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z627,z3,z8,z5,z6]),(0,[z53,z0,z1,z85,z3,z8,z5])],[(0,[z167,z11,z0,z1,z3,z5,z6]),(0,[z25,z0,z1,z3,z8,z184,z6]),(0,[z0,z628,z1,z3,z8,z5,z6]),(0,[z629,z0,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z68,z5,z6]),(0,[z618,z11,z0,z1,z3,z5,z6]),(0,[z630,z0,z1,z3,z8,z5,z6]),(0,[z50,z0,z1,z3,z5,z6,z105]),(1,[z1,z3,z8,z5,z6,z337]),(1,[z35,z0,z1,z3,z42,z6])],[(0,[z24,z1,z3,z8,z89,z5,z6]),(0,[z25,z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z206,z8,z6,z225]),(0,[z198,z0,z1,z3,z8,z5,z6])],[(0,[z0,z631,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z632,z8,z5,z6])],[(0,[z11,z0,z1,z120,z3,z5,z6]),(0,[z9,z0,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z633,z5,z6]),(0,[z634,z0,z1,z3,z8,z5,z6]),(0,[z635,z0,z1,z3,z8,z5,z6]),(0,[z35,z0,z83,z1,z3,z5,z6]),(0,[z35,z0,z1,z200,z3,z5,z6]),(0,[z0,z1,z85,z8,z5,z77,z6])],[(0,[z9,z0,z83,z1,z3,z5,z6]),(0,[z11,z0,z1,z3,z5,z6,z225]),(0,[z0,z1,z3,z42,z184,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z144]),(0,[z0,z636,z1,z3,z8,z5,z6])]],
   [[(0,[z88,z1,z120,z3,z8,z5,z6]),(0,[z0,z1,z244,z3,z8,z5,z6]),(0,[z637,z0,z1,z3,z8,z5,z6]),(0,[z0,z47,z1,z28,z8,z5,z6]),(0,[z0,z1,z3,z638,z8,z5,z6]),(0,[z35,z0,z1,z3,z5,z6,z102]),(1,[z35,z0,z1,z3,z5,z6])],[(0,[z0,z639,z1,z3,z8,z5,z6]),(0,[z22,z0,z47,z3,z8,z5,z6]),(0,[z75,z0,z1,z3,z211,z5,z6]),(1,[z629,z0,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z640])],[(0,[z166,z9,z0,z1,z3,z5,z6]),(0,[z167,z1,z3,z8,z5,z269,z6]),(0,[z50,z0,z1,z49,z3,z5,z6]),(0,[z91,z0,z1,z3,z5,z6,z105])],[(0,[z0,z1,z3,z8,z641,z5,z6]),(0,[z0,z1,z3,z8,z5,z642,z6]),(0,[z643,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z644])],[(0,[z35,z23,z0,z1,z3,z5,z6]),(0,[z645,z0,z1,z3,z8,z5,z6]),(0,[z0,z361,z1,z3,z8,z5,z6]),(0,[z11,z0,z1,z3,z5,z6,z502]),(0,[z0,z1,z3,z8,z5,z6,z646]),(0,[z647,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z42,z5,z6,z648])],[(0,[z23,z0,z40,z3,z8,z5,z6]),(0,[z9,z23,z0,z1,z3,z5,z6]),(0,[z35,z0,z1,z120,z3,z5,z6]),(0,[z11,z0,z1,z3,z203,z5,z6]),(0,[z25,z0,z1,z3,z8,z6,z235]),(0,[z0,z1,z3,z649,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z426]),(1,[z0,z1,z3,z171,z5,z6])],[(0,[z9,z0,z1,z120,z3,z5,z6]),(0,[z282,z0,z1,z3,z42,z5,z6])],[(0,[z166,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z650,z5,z6]),(0,[z0,z1,z3,z8,z651,z5,z6]),(0,[z35,z0,z564,z1,z3,z5,z6])]],
   [[(0,[z54,z0,z1,z3,z8,z6,z21])],[(0,[z218,z0,z1,z3,z8,z89,z5]),(0,[z0,z1,z3,z5,z6,z352,z235]),(0,[z0,z1,z3,z5,z269,z6,z358]),(0,[z0,z1,z3,z8,z42,z5,z6]),(0,[z652,z0,z1,z3,z8,z5,z6])],[(0,[z141,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z653,z6])],[(0,[z166,z11,z0,z1,z3,z5,z6]),(0,[z22,z0,z1,z8,z29,z5,z6]),(1,[z0,z3,z8,z5,z6,z101]),(0,[z35,z0,z1,z3,z42,z5,z6])],[(0,[z654,z0,z1,z3,z8,z5,z6]),(0,[z9,z0,z1,z3,z42,z5,z6]),(0,[z35,z0,z1,z3,z203,z5,z6]),(0,[z11,z0,z1,z85,z3,z5,z6]),(0,[z0,z1,z3,z8,z655,z5,z6])],[(0,[z0,z1,z3,z8,z5,z6,z656]),(0,[z62,z50,z0,z1,z3,z5,z6]),(1,[z0,z1,z3,z263,z5,z6]),(0,[z0,z280,z1,z3,z8,z5,z6])],[(0,[z657,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z658,z5,z6]),(0,[z659,z9,z0,z1,z3,z5,z6]),(0,[z141,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z4,z12,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z660])],[(0,[z25,z1,z3,z8,z5,z6,z235]),(0,[z0,z47,z28,z3,z8,z5,z6]),(0,[z0,z1,z661,z3,z8,z5,z6]),(1,[z0,z1,z3,z211,z5,z6]),(0,[z0,z1,z3,z8,z290,z5,z6])]],
   [[(0,[z662,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z663]),(0,[z0,z83,z1,z3,z378,z5,z6]),(0,[z75,z0,z1,z3,z271,z5,z6]),(0,[z0,z664,z1,z3,z8,z5,z6]),(0,[z665,z0,z1,z3,z8,z5,z6]),(0,[z571,z0,z1,z3,z8,z5,z6])],[(0,[z54,z11,z0,z1,z3,z5,z6]),(0,[z666,z0,z1,z3,z8,z5,z6]),(0,[z667,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z668,z5,z6])],[(0,[z23,z0,z1,z3,z42,z5,z6]),(0,[z669,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z670,z8,z5,z6]),(1,[z34,z1,z3,z8,z184,z6]),(0,[z671,z0,z1,z3,z8,z5,z6])],[(0,[z541,z0,z1,z3,z8,z5,z6]),(0,[z659,z0,z1,z3,z8,z5,z6]),(0,[z330,z25,z0,z1,z3,z5,z6]),(0,[z672,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z587]),(0,[z0,z673,z1,z3,z8,z5,z6]),(0,[z35,z0,z1,z85,z3,z5,z6]),(1,[z0,z1,z51,z3,z103,z5])],[(1,[z0,z361,z3,z8,z5,z6]),(0,[z9,z0,z1,z85,z3,z5,z6]),(0,[z22,z0,z1,z8,z5,z77,z6]),(0,[z0,z1,z3,z8,z5,z6,z112]),(0,[z0,z1,z51,z3,z4,z5,z6]),(0,[z0,z1,z3,z42,z78,z5,z6])],[(0,[z674,z9,z0,z1,z3,z5,z6]),(0,[z675,z0,z1,z3,z8,z5,z6])],[(0,[z523,z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z676,z5,z6]),(0,[z35,z0,z1,z3,z5,z6,z112]),(0,[z137,z35,z0,z1,z3,z5,z6]),(0,[z53,z0,z1,z3,z8,z5,z21])],[(0,[z0,z1,z3,z677,z8,z5,z6]),(1,[z24,z1,z8,z89,z5,z6]),(0,[z9,z0,z1,z3,z5,z6,z112]),(0,[z11,z0,z47,z1,z3,z5,z6]),(0,[z678,z0,z1,z3,z8,z5,z6])]],
   [[(0,[z0,z1,z3,z679,z8,z5,z6]),(0,[z680,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z681]),(0,[z0,z1,z3,z474,z8,z5,z6]),(0,[z0,z1,z3,z620,z42,z5,z6])],[(0,[z594,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z682,z5,z6]),(0,[z207,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z21])],[(0,[z674,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z683]),(0,[z684,z0,z1,z3,z8,z5,z6]),(0,[z685,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z686,z8,z5,z6])],[(1,[z541,z0,z1,z3,z5,z6]),(0,[z0,z1,z40,z3,z42,z5,z6]),(0,[z11,z0,z1,z3,z5,z269,z6]),(0,[z314,z0,z3,z8,z65,z5,z6]),(0,[z35,z0,z1,z3,z5,z6,z21])],[(0,[z9,z0,z1,z3,z5,z6,z21]),(0,[z22,z0,z1,z28,z8,z5,z6]),(0,[z0,z1,z687,z3,z8,z5,z6]),(0,[z0,z1,z49,z3,z42,z5,z6]),(1,[z75,z0,z3,z8,z5,z112]),(1,[z0,z1,z8,z5,z6,z587])],[(1,[z218,z0,z1,z3,z8,z5]),(0,[z0,z1,z688,z3,z8,z5,z6]),(0,[z689,z0,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z690,z5,z6]),(0,[z0,z1,z3,z8,z5,z691,z6]),(0,[z0,z1,z3,z8,z5,z692,z6]),(0,[z22,z35,z0,z1,z3,z5,z6]),(0,[z35,z0,z47,z1,z3,z5,z6]),(0,[z0,z1,z3,z693,z8,z5,z6]),(0,[z0,z1,z3,z8,z694,z5,z6]),(0,[z50,z629,z0,z3,z8,z5,z6]),(1,[z0,z1,z3,z133,z5,z6])],[(0,[z695,z0,z1,z3,z8,z5,z6])]],
   [[(0,[z104,z34,z0,z1,z3,z8,z6]),(0,[z0,z1,z696,z3,z8,z5,z6]),(0,[z0,z1,z3,z697,z8,z5,z6]),(0,[z0,z1,z3,z263,z5,z6,z16]),(0,[z35,z0,z1,z3,z5,z5,z6])],[(0,[z698,z0,z1,z3,z8,z5,z6]),(0,[z26,z9,z0,z1,z3,z5,z6]),(0,[z314,z0,z1,z3,z8,z5,z6]),(0,[z699,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z200,z3,z8,z6,z16]),(0,[z0,z1,z3,z8,z18,z5,z6]),(0,[z53,z17,z0,z1,z3,z8,z5])],[(0,[z24,z35,z0,z1,z3,z5,z6]),(0,[z35,z0,z1,z3,z5,z269,z6]),(0,[z0,z1,z3,z700,z8,z5,z6]),(0,[z0,z1,z3,z444,z42,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z648])],[(0,[z1,z3,z8,z184,z5,z6,z235]),(0,[z0,z1,z3,z8,z5,z6,z332]),(0,[z0,z28,z3,z8,z111,z5,z6]),(0,[z701,z0,z1,z3,z8,z5,z6])],[(0,[z702,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z703,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z105])],[(0,[z273,z0,z1,z3,z8,z5,z6]),(0,[z158,z13,z0,z3,z8,z5,z6])],[(0,[z704,z0,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z705,z5,z6]),(1,[z9,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z10]),(0,[z11,z0,z1,z49,z3,z5,z6]),(0,[z26,z0,z1,z3,z8,z5,z6]),(1,[z124,z0,z3,z8,z5,z6]),(0,[z35,z0,z1,z3,z5,z6,z105]),(0,[z0,z1,z3,z103,z42,z5,z6])],[(0,[z9,z0,z1,z3,z5,z6,z105]),(1,[z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z3,z8,z5,z6,z706])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z707,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z708]),(0,[z0,z1,z3,z5,z709,z6]),(0,[z629,z0,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z710,z6]),(0,[z0,z8,z711,z29,z5,z6]),(0,[z0,z3,z8,z711,z5,z6]),(0,[z712,z0,z1,z3,z5,z6]),(0,[z26,z0,z3,z8,z6,z713]),(0,[z714,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z715,z5,z6]),(0,[z0,z3,z8,z5,z716,z112]),(0,[z17,z0,z1,z42,z5,z102])],[(0,[z121,z1,z120,z3,z8,z6]),(0,[z717,z121,z0,z1,z3,z6]),(0,[z0,z1,z3,z5,z6,z718]),(0,[z17,z0,z1,z693,z8,z5]),(0,[z314,z0,z3,z8,z197,z5]),(0,[z0,z719,z3,z8,z5,z6])],[(0,[z0,z28,z679,z8,z5,z6]),(0,[z0,z1,z3,z5,z6,z720]),(0,[z0,z1,z3,z156,z341,z6]),(0,[z721,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z722,z5]),(0,[z0,z1,z3,z723,z5,z6]),(0,[z0,z1,z3,z724,z5,z6]),(0,[z0,z1,z3,z8,z725,z5])],[(0,[z726,z0,z1,z3,z5,z6]),(0,[z727,z1,z3,z8,z5,z6])],[(0,[z9,z308,z1,z3,z5,z6]),(0,[z13,z0,z98,z3,z5,z6]),(0,[z22,z0,z8,z14,z5,z6]),(0,[z0,z1,z3,z728,z5,z6]),(0,[z0,z1,z3,z171,z5,z6])],[(0,[z35,z0,z1,z3,z68,z5])],[(0,[z86,z729,z3,z8,z5,z6]),(0,[z121,z0,z1,z3,z8,z68]),(0,[z1,z120,z8,z730,z5,z6]),(0,[z731,z0,z1,z3,z5,z6]),(0,[z732,z0,z1,z3,z5,z6])],[(0,[z24,z1,z8,z199,z89,z6]),(0,[z0,z1,z3,z199,z733,z6]),(0,[z0,z1,z3,z8,z5,z734]),(0,[z0,z1,z3,z42,z5,z456]),(0,[z0,z3,z8,z5,z6,z735])]],
   [[(0,[z24,z9,z1,z89,z5,z6]),(0,[z0,z736,z3,z8,z5,z6]),(0,[z0,z737,z3,z8,z5,z6]),(0,[z9,z159,z1,z3,z5,z6]),(0,[z0,z738,z1,z3,z5,z6]),(0,[z0,z1,z3,z42,z253,z6]),(0,[z0,z739,z3,z8,z5,z6]),(0,[z0,z1,z3,z740,z5,z6]),(0,[z37,z0,z85,z3,z8,z5])],[(0,[z741,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z742]),(0,[z743,z0,z1,z3,z5,z6]),(0,[z744,z0,z3,z8,z5,z6])],[(0,[z745,z0,z1,z3,z5,z6]),(0,[z0,z3,z8,z5,z6,z101]),(0,[z35,z0,z746,z3,z5,z6]),(0,[z0,z1,z3,z42,z6,z747]),(0,[z141,z1,z3,z5,z6,z426]),(0,[z748,z0,z1,z3,z5,z6])],[(0,[z0,z3,z8,z5,z6,z749]),(0,[z1,z3,z8,z5,z6,z750]),(0,[z0,z1,z3,z751,z5,z6]),(0,[z0,z1,z3,z42,z5,z230]),(0,[z571,z0,z1,z297,z5,z6])],[(0,[z0,z1,z3,z8,z752,z6]),(0,[z330,z0,z1,z753,z5,z6]),(0,[z754,z0,z1,z3,z5,z6]),(0,[z0,z755,z3,z8,z5,z6]),(0,[z11,z1,z3,z48,z5,z6]),(0,[z0,z1,z756,z3,z5,z6]),(0,[z757,z0,z1,z3,z5,z6]),(0,[z0,z1,z85,z8,z170,z5]),(0,[z758,z0,z1,z3,z5,z6])],[(0,[z0,z759,z3,z8,z5,z6]),(0,[z0,z760,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z6,z761]),(0,[z0,z1,z3,z762,z5,z6]),(0,[z22,z0,z74,z8,z5,z6]),(0,[z763,z0,z1,z3,z5,z6]),(0,[z764,z0,z1,z3,z5,z6])],[(0,[z35,z0,z1,z3,z45,z6]),(0,[z0,z1,z3,z765,z5,z6]),(0,[z121,z35,z0,z1,z3,z6]),(0,[z121,z218,z0,z1,z3,z8]),(0,[z0,z1,z3,z766,z5,z6]),(0,[z13,z0,z3,z474,z5,z6]),(0,[z767,z0,z1,z3,z5,z6]),(1,[z768,z0,z1,z3,z8])],[(0,[z11,z0,z1,z3,z769,z6]),(0,[z770,z1,z3,z8,z5,z6]),(0,[z35,z0,z1,z3,z6,z58])]],
   [[(0,[z207,z0,z1,z3,z5,z6]),(0,[z771,z0,z1,z3,z5,z6]),(0,[z472,z0,z281,z3,z5,z6]),(0,[z0,z1,z3,z206,z42,z6]),(0,[z0,z1,z51,z3,z5,z424])],[(0,[z23,z40,z3,z42,z5,z6]),(0,[z313,z11,z0,z1,z5,z6]),(0,[z330,z25,z1,z3,z6,z235]),(0,[z1,z3,z133,z5,z6,z337])],[(0,[z124,z9,z0,z3,z5,z6]),(0,[z0,z1,z3,z263,z5,z230]),(0,[z0,z1,z51,z3,z103,z5])],[(0,[z0,z361,z3,z8,z5,z6]),(0,[z86,z166,z3,z42,z5,z6]),(0,[z24,z121,z1,z8,z89,z6]),(0,[z360,z0,z1,z307,z5,z6]),(0,[z772,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z5,z773,z105])],[(0,[z0,z1,z3,z219,z5,z6]),(0,[z330,z0,z774,z3,z5,z6]),(0,[z9,z293,z1,z3,z5,z6]),(0,[z775,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z776]),(0,[z0,z1,z3,z777,z5,z6])],[(1,[z729,z3,z8,z5,z6]),(0,[z0,z1,z3,z5,z6,z778]),(0,[z9,z586,z1,z3,z5,z6]),(0,[z779,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z223,z5]),(0,[z3,z8,z5,z6,z143,z337])],[(0,[z24,z1,z8,z89,z5,z6]),(0,[z46,z135,z1,z3,z5,z157]),(0,[z591,z35,z0,z1,z3,z6]),(0,[z158,z0,z281,z3,z5,z6]),(0,[z35,z0,z1,z3,z6,z97])],[(0,[z0,z1,z3,z5,z6,z780]),(0,[z9,z43,z1,z3,z5,z6]),(0,[z11,z781,z0,z3,z5,z6]),(0,[z158,z0,z3,z12,z5,z6]),(0,[z0,z1,z3,z782,z5,z6]),(0,[z72,z50,z0,z1,z5,z6]),(0,[z35,z0,z3,z5,z6,z143])]],
   [[(0,[z466,z0,z1,z3,z199,z6]),(0,[z783,z0,z1,z3,z5,z6]),(0,[z0,z1,z8,z5,z6,z784]),(0,[z313,z75,z0,z3,z8,z5]),(0,[z124,z0,z3,z133,z5,z6]),(0,[z0,z1,z3,z5,z6,z785]),(0,[z17,z0,z1,z18,z5,z102])],[(0,[z0,z361,z3,z8,z68,z5]),(0,[z121,z0,z1,z3,z369,z6]),(0,[z0,z1,z3,z786,z5,z6]),(0,[z25,z0,z1,z3,z156,z6]),(0,[z0,z1,z8,z711,z5,z6]),(0,[z787,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z788]),(0,[z63,z3,z8,z5,z6,z143]),(0,[z0,z1,z3,z789,z5,z6]),(0,[z0,z1,z3,z42,z78,z21])],[(0,[z541,z0,z1,z3,z5,z6]),(0,[z790,z0,z1,z3,z8,z5]),(0,[z9,z34,z1,z3,z184,z6]),(0,[z1,z3,z8,z791,z5,z6]),(0,[z0,z1,z3,z437,z42,z6]),(0,[z35,z124,z0,z3,z5,z6]),(0,[z530,z0,z1,z3,z42,z6])],[(0,[z0,z1,z3,z8,z792,z6]),(0,[z0,z1,z793,z8,z5,z6]),(0,[z34,z1,z3,z93,z184,z6]),(0,[z0,z1,z8,z5,z6,z587]),(0,[z104,z0,z1,z263,z6,z16]),(0,[z794,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z42,z795,z5])],[(0,[z0,z1,z8,z5,z6,z796]),(0,[z0,z1,z3,z797,z5,z6]),(0,[z218,z0,z1,z3,z8,z5]),(0,[z0,z1,z3,z68,z42,z5]),(0,[z9,z0,z1,z3,z5,z798]),(0,[z799,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z800]),(0,[z167,z1,z3,z8,z333,z5]),(0,[z0,z1,z3,z5,z6,z801])],[(0,[z9,z371,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z802]),(0,[z803,z0,z1,z3,z8,z5]),(0,[z314,z0,z3,z42,z65,z5]),(0,[z0,z1,z3,z133,z5,z6])],[(0,[z0,z1,z3,z804,z5,z6]),(0,[z805,z0,z1,z3,z5,z6]),(0,[z35,z0,z1,z753,z5,z6])],[(0,[z806,z0,z1,z3,z5,z6]),(0,[z807,z0,z1,z3,z5,z6]),(0,[z46,z471,z1,z3,z8,z5]),(0,[z0,z1,z3,z808,z5,z6]),(0,[z0,z435,z3,z8,z5,z456])]],
   [[(0,[z0,z1,z3,z809,z5,z6]),(0,[z0,z1,z3,z5,z6,z810])],[(0,[z0,z1,z3,z8,z5,z798]),(0,[z811,z0,z1,z3,z8,z5]),(0,[z0,z1,z3,z812,z5,z6]),(0,[z11,z1,z3,z5,z6,z595]),(0,[z813,z0,z1,z3,z5,z6]),(0,[z63,z1,z3,z8,z5,z230]),(0,[z0,z1,z3,z814,z5,z6])],[(0,[z0,z815,z1,z3,z5,z6]),(0,[z35,z0,z1,z3,z257,z6]),(0,[z46,z11,z1,z3,z5,z157]),(0,[z22,z11,z0,z29,z5,z6]),(0,[z413,z0,z28,z3,z8,z5]),(0,[z0,z1,z3,z8,z5,z816]),(0,[z0,z1,z3,z817,z5,z6]),(0,[z818,z1,z3,z8,z5,z6]),(0,[z0,z1,z36,z3,z42,z5]),(0,[z0,z1,z200,z42,z341,z6])],[(0,[z0,z1,z3,z5,z6,z819]),(0,[z0,z1,z3,z8,z820,z6]),(0,[z0,z1,z3,z206,z256,z6]),(0,[z22,z0,z474,z29,z5,z6]),(0,[z821,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z822,z5,z6]),(0,[z823,z1,z3,z8,z5,z6]),(1,[z0,z1,z3,z5,z773])],[(0,[z0,z1,z3,z5,z6,z824]),(0,[z0,z1,z3,z8,z825,z6]),(0,[z1,z8,z730,z89,z5,z6]),(0,[z0,z1,z3,z199,z42,z6]),(0,[z17,z11,z0,z1,z5,z102]),(0,[z0,z1,z3,z8,z826,z6]),(0,[z827,z1,z3,z42,z5,z6])],[(0,[z9,z0,z1,z3,z5,z6]),(0,[z9,z828,z0,z3,z5,z6]),(0,[z9,z0,z1,z5,z6,z587]),(0,[z0,z1,z3,z829,z5,z6]),(0,[z124,z0,z3,z8,z5,z6]),(0,[z104,z0,z1,z36,z8,z16]),(0,[z53,z35,z54,z0,z1,z3])],[(0,[z9,z218,z0,z1,z3,z5]),(0,[z25,z1,z3,z8,z6,z830]),(0,[z35,z0,z1,z3,z442,z6]),(0,[z831,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z4,z5,z6]),(0,[z62,z832,z0,z1,z5,z6]),(0,[z35,z0,z774,z3,z5,z6])],[(0,[z0,z1,z3,z833,z5,z6]),(0,[z0,z1,z3,z834,z5,z6]),(0,[z24,z1,z8,z730,z5,z6]),(0,[z835,z0,z1,z3,z5,z6])]],
   [[(0,[z35,z0,z1,z3,z614,z6]),(0,[z11,z0,z3,z5,z6,z101]),(0,[z35,z0,z1,z3,z6,z646]),(0,[z0,z1,z836,z8,z5,z6]),(0,[z837,z1,z3,z8,z5,z6]),(0,[z0,z1,z200,z290,z341,z6]),(0,[z838,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z156,z78,z6]),(0,[z0,z1,z49,z3,z5,z456])],[(0,[z0,z1,z3,z8,z5,z6]),(0,[z330,z0,z1,z3,z5,z839]),(0,[z0,z1,z3,z8,z840,z6]),(0,[z0,z1,z3,z841,z5,z6]),(0,[z17,z37,z0,z3,z8,z5])],[(0,[z9,z0,z1,z3,z68,z5]),(0,[z34,z1,z3,z57,z184,z6]),(0,[z0,z1,z3,z42,z383,z5]),(0,[z35,z0,z1,z3,z5,z842]),(0,[z137,z0,z1,z3,z5,z144])],[(0,[z0,z1,z3,z5,z843,z6]),(0,[z63,z35,z1,z3,z5,z6]),(0,[z63,z124,z3,z8,z5,z6]),(0,[z1,z3,z8,z5,z230,z337]),(0,[z844,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z845,z5,z6]),(0,[z166,z729,z3,z8,z5,z6]),(0,[z0,z1,z3,z846,z5,z6]),(0,[z25,z308,z1,z3,z5,z6]),(0,[z448,z25,z1,z3,z8,z6]),(0,[z167,z1,z3,z5,z269,z358]),(0,[z63,z1,z3,z42,z5,z6]),(0,[z17,z0,z1,z329,z5,z102])],[(0,[z11,z0,z1,z3,z5,z6]),(0,[z729,z1,z3,z8,z5,z6]),(0,[z11,z0,z1,z5,z6,z587]),(0,[z0,z1,z3,z8,z847,z5]),(0,[z313,z75,z0,z8,z5,z112]),(0,[z0,z1,z8,z341,z6,z848])],[(0,[z0,z1,z3,z8,z849,z6]),(0,[z0,z1,z3,z850,z5,z6]),(0,[z851,z0,z1,z3,z5,z6]),(0,[z0,z435,z3,z42,z5,z6]),(0,[z0,z1,z3,z852,z5,z6])]],
   [[(0,[z0,z1,z3,z8,z68,z5]),(0,[z0,z1,z3,z853,z5,z6]),(0,[z0,z1,z36,z3,z8,z5])],[(0,[z0,z1,z3,z192,z5,z6]),(0,[z854,z0,z1,z3,z8,z6]),(0,[z22,z413,z0,z8,z5,z6]),(0,[z35,z0,z855,z3,z5,z6])],[(0,[z35,z0,z1,z3,z195,z6]),(0,[z624,z0,z3,z12,z5,z6]),(0,[z0,z856,z3,z8,z5,z6]),(0,[z35,z0,z1,z3,z5,z857]),(1,[z0,z1,z3,z6,z747])],[(0,[z0,z1,z3,z858,z5,z6]),(0,[z0,z1,z3,z5,z859,z6])],[(0,[z0,z1,z3,z860,z5,z6]),(0,[z0,z1,z3,z861,z5,z6]),(0,[z0,z1,z3,z93,z5,z6]),(0,[z167,z1,z3,z8,z5,z862]),(0,[z863,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z42,z372,z6])],[(0,[z24,z1,z369,z89,z5,z6]),(0,[z22,z9,z0,z29,z5,z6]),(0,[z25,z11,z1,z3,z6,z235])],[(0,[z0,z3,z8,z864,z5,z6]),(0,[z0,z1,z3,z5,z6,z865]),(0,[z0,z1,z85,z42,z5,z77])],[(0,[z26,z9,z0,z3,z6,z169]),(0,[z0,z1,z3,z5,z6,z866]),(0,[z0,z1,z3,z8,z5,z867]),(0,[z0,z1,z3,z868,z5,z6]),(0,[z0,z3,z42,z5,z6,z869])]],
   [[(0,[z870,z0,z1,z3,z5,z6]),(0,[z446,z11,z1,z3,z5,z6]),(0,[z104,z11,z0,z1,z6,z16]),(0,[z11,z1,z3,z5,z6,z426]),(0,[z0,z871,z3,z8,z5,z6])],[(0,[z88,z1,z8,z730,z5,z6]),(0,[z11,z629,z0,z3,z5,z6]),(0,[z1,z3,z8,z5,z862,z157]),(0,[z104,z0,z1,z8,z6,z16]),(0,[z91,z0,z1,z3,z5,z773])],[(0,[z0,z1,z3,z5,z6,z872]),(0,[z0,z1,z3,z873,z5,z6]),(0,[z11,z0,z1,z3,z874,z6]),(0,[z34,z1,z3,z27,z184,z6]),(0,[z0,z1,z3,z875,z5,z6])],[(0,[z0,z361,z3,z8,z199,z6]),(0,[z717,z0,z1,z3,z5,z6]),(0,[z659,z0,z1,z454,z5,z6]),(0,[z9,z73,z1,z3,z5,z6]),(0,[z9,z1,z3,z668,z5,z6]),(0,[z876,z11,z0,z1,z3,z5]),(0,[z877,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z878,z5,z6]),(0,[z0,z1,z3,z879,z5,z6]),(0,[z0,z1,z3,z8,z5,z880]),(0,[z35,z0,z1,z3,z5,z839]),(0,[z357,z0,z1,z52,z5,z6]),(0,[z0,z1,z3,z444,z5,z231])],[(0,[z0,z881,z3,z8,z5,z6]),(0,[z11,z0,z1,z3,z882,z6]),(0,[z0,z83,z1,z3,z156,z6]),(0,[z883,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z884,z5,z6]),(0,[z0,z1,z149,z4,z5,z6]),(0,[z0,z1,z200,z8,z430,z6]),(0,[z0,z1,z3,z885,z5,z6]),(0,[z0,z1,z886,z3,z5,z6])],[(0,[z0,z1,z3,z887,z5,z6]),(0,[z0,z1,z3,z8,z5,z888]),(0,[z166,z207,z1,z3,z5,z6]),(0,[z0,z889,z3,z8,z5,z6]),(0,[z890,z0,z1,z3,z5,z6]),(0,[z891,z0,z1,z3,z5,z6]),(0,[z0,z3,z8,z5,z6,z892])]],
   [[(0,[z135,z0,z1,z3,z5,z6]),(0,[z9,z406,z1,z3,z5,z6]),(0,[z0,z191,z3,z620,z5,z6])],[(0,[z0,z1,z3,z893,z5,z6]),(0,[z894,z1,z3,z8,z5,z6])],[(0,[z24,z1,z8,z68,z89,z5]),(0,[z577,z0,z3,z12,z5,z6]),(0,[z313,z0,z1,z782,z5,z6])],[(0,[z141,z0,z1,z3,z5,z6]),(0,[z9,z380,z1,z3,z5,z6]),(0,[z0,z435,z3,z8,z383,z5])],[(0,[z0,z895,z3,z8,z5,z6]),(0,[z9,z0,z1,z753,z5,z6]),(0,[z896,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z57,z5,z6]),(0,[z35,z0,z1,z3,z5,z456]),(0,[z0,z1,z3,z5,z6,z897])],[(0,[z898,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z899,z5,z6]),(0,[z17,z0,z1,z584,z8,z5]),(0,[z35,z413,z0,z1,z3,z5]),(0,[z629,z0,z3,z8,z5,z456]),(0,[z900,z0,z1,z3,z5,z6]),(0,[z901,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z8,z902,z5]),(0,[z35,z23,z40,z3,z5,z6]),(0,[z0,z1,z3,z903,z5,z6]),(0,[z0,z1,z753,z8,z5,z6]),(0,[z904,z0,z1,z3,z5,z6]),(0,[z37,z11,z0,z3,z5,z6]),(0,[z35,z0,z1,z3,z277,z6])],[(0,[z0,z1,z3,z5,z6,z905]),(0,[z806,z0,z1,z3,z199,z6]),(0,[z0,z1,z3,z5,z6,z358]),(0,[z523,z0,z1,z3,z5,z510]),(0,[z906,z0,z1,z3,z5,z6]),(0,[z907,z0,z1,z3,z5,z6]),(0,[z37,z0,z3,z42,z5,z6]),(0,[z35,z0,z1,z3,z6,z747]),(0,[z908,z0,z1,z3,z5,z6])]],
   [[(0,[z0,z1,z3,z156,z5,z6]),(0,[z909,z0,z1,z3,z5,z6]),(0,[z22,z0,z627,z8,z5,z6]),(0,[z35,z0,z1,z3,z5,z230]),(1,[z17,z37,z0,z8,z5]),(0,[z910,z0,z1,z3,z5,z6]),(0,[z0,z1,z51,z3,z5,z773])],[(0,[z11,z0,z1,z3,z722,z5]),(0,[z0,z1,z3,z8,z6,z830]),(0,[z0,z1,z3,z911,z5,z6])],[(0,[z912,z0,z1,z3,z5,z6]),(0,[z913,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z42,z156,z6]),(0,[z26,z0,z3,z8,z6,z169]),(0,[z0,z3,z8,z111,z6,z713]),(0,[z914,z0,z1,z3,z5,z6]),(0,[z832,z0,z1,z8,z5,z6]),(0,[z915,z1,z3,z8,z5,z6])],[(0,[z729,z0,z3,z8,z5,z6]),(0,[z9,z0,z1,z3,z5,z916]),(0,[z104,z9,z0,z1,z6,z16]),(0,[z0,z1,z3,z175,z5,z6]),(0,[z313,z75,z0,z1,z8,z5]),(0,[z37,z0,z917,z3,z5,z6]),(0,[z0,z1,z3,z918,z5,z6]),(0,[z919,z0,z3,z8,z5,z6])],[(0,[z0,z1,z3,z920,z5,z6]),(0,[z25,z1,z3,z8,z429,z6]),(0,[z9,z0,z774,z3,z5,z6])],[(0,[z24,z60,z8,z89,z5,z6]),(0,[z9,z0,z1,z3,z199,z6]),(0,[z9,z588,z1,z3,z5,z6]),(0,[z46,z1,z3,z8,z5,z862]),(0,[z0,z3,z42,z5,z6,z143]),(0,[z35,z0,z1,z793,z5,z6]),(0,[z921,z0,z1,z3,z5,z6])],[(0,[z922,z0,z1,z3,z5,z6]),(0,[z24,z218,z1,z8,z89,z5]),(0,[z0,z1,z3,z8,z923,z5]),(0,[z330,z0,z1,z3,z323,z6]),(0,[z9,z1,z3,z703,z5,z6]),(0,[z0,z1,z3,z924,z5,z6])],[(0,[z0,z1,z3,z925,z5,z6]),(0,[z1,z3,z791,z203,z5,z6]),(0,[z413,z0,z1,z3,z42,z5])]],
   [[(0,[z0,z1,z3,z8,z5,z916]),(0,[z0,z1,z3,z926,z5,z6]),(0,[z24,z466,z1,z89,z5,z6]),(0,[z0,z1,z3,z5,z6,z927]),(0,[z141,z0,z1,z3,z6,z33]),(0,[z928,z0,z1,z3,z5,z6]),(0,[z22,z0,z175,z29,z5,z6]),(0,[z75,z0,z627,z3,z8,z5]),(0,[z35,z0,z435,z3,z5,z6])],[(0,[z929,z0,z1,z3,z5,z6]),(0,[z35,z0,z1,z3,z6,z286]),(0,[z35,z0,z930,z3,z5,z6]),(0,[z931,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z8,z199,z6]),(0,[z9,z414,z1,z3,z5,z6]),(0,[z25,z108,z1,z3,z6,z235]),(0,[z46,z1,z3,z8,z5,z157]),(0,[z0,z83,z3,z8,z111,z6]),(0,[z35,z0,z1,z3,z289,z6]),(0,[z0,z1,z200,z8,z6,z848])],[(0,[z86,z35,z166,z3,z5,z6]),(0,[z9,z0,z1,z3,z223,z5]),(0,[z932,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z27,z5,z6]),(0,[z0,z1,z3,z156,z6,z16]),(0,[z13,z0,z3,z864,z5,z6]),(0,[z0,z1,z3,z209,z5,z6])],[(0,[z0,z1,z3,z8,z5,z933]),(0,[z934,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z935,z5,z6]),(0,[z0,z930,z3,z8,z5,z6]),(0,[z11,z0,z1,z3,z6,z761])],[(0,[z936,z0,z1,z3,z8,z6]),(0,[z0,z1,z3,z937,z5,z6]),(0,[z618,z0,z1,z3,z156,z6]),(0,[z313,z0,z1,z8,z5,z6]),(0,[z50,z832,z0,z1,z5,z6]),(0,[z0,z855,z3,z8,z5,z6])],[(0,[z11,z0,z1,z3,z199,z6]),(0,[z99,z0,z1,z3,z5,z502]),(0,[z0,z1,z3,z8,z5,z842]),(0,[z17,z0,z1,z8,z5,z439]),(0,[z35,z0,z1,z3,z78,z21]),(0,[z53,z768,z0,z1,z3,z8])],[(0,[z938,z0,z1,z3,z5,z6]),(0,[z939,z0,z1,z3,z5,z6])]],
   [[(0,[z940,z0,z1,z3,z8,z5]),(0,[z0,z1,z3,z8,z941,z6]),(0,[z0,z1,z3,z942,z5,z6]),(0,[z75,z0,z544,z3,z8,z5]),(0,[z0,z1,z3,z329,z383,z5]),(0,[z35,z0,z1,z3,z5,z943])],[(0,[z35,z0,z1,z3,z400,z6]),(0,[z944,z0,z1,z3,z5,z6]),(0,[z282,z198,z0,z1,z3,z5]),(0,[z0,z1,z3,z103,z5,z231])],[(0,[z1,z3,z8,z5,z6,z862]),(0,[z313,z0,z8,z65,z5,z6])],[(0,[z32,z0,z1,z3,z42,z6]),(0,[z0,z1,z3,z945,z5,z6]),(0,[z0,z1,z3,z946,z5,z6]),(0,[z0,z1,z3,z947,z5,z6]),(0,[z948,z1,z3,z8,z5,z6])],[(0,[z949,z0,z1,z3,z5,z6]),(0,[z25,z0,z1,z3,z256,z6]),(0,[z11,z0,z1,z3,z223,z5]),(0,[z0,z1,z3,z950,z5,z6]),(0,[z91,z0,z1,z3,z5,z144])],[(0,[z0,z1,z51,z3,z5,z615]),(0,[z951,z0,z1,z3,z5,z6]),(0,[z11,z128,z1,z3,z5,z6]),(0,[z22,z413,z0,z8,z29,z5]),(0,[z413,z0,z1,z3,z8,z5]),(0,[z0,z1,z3,z8,z5,z857]),(0,[z17,z37,z0,z1,z8,z5]),(0,[z0,z1,z3,z206,z6,z747])],[(0,[z0,z1,z3,z952,z5,z6]),(0,[z953,z0,z1,z3,z5,z6]),(0,[z167,z11,z1,z3,z5,z269]),(0,[z413,z0,z1,z954,z3,z5]),(0,[z0,z1,z955,z3,z42,z5])],[(0,[z0,z1,z3,z956,z5,z6]),(0,[z321,z0,z3,z12,z5,z6]),(0,[z455,z0,z1,z3,z42,z6])]],
   [[(0,[z174,z88,z1,z120,z5,z6]),(0,[z50,z0,z1,z465,z5,z6]),(0,[z35,z0,z1,z3,z323,z6]),(0,[z22,z17,z75,z0,z8,z5]),(0,[z0,z1,z3,z8,z957,z5]),(0,[z0,z1,z3,z958,z5,z6]),(0,[z35,z0,z664,z1,z3,z6]),(0,[z0,z959,z3,z8,z5,z6])],[(0,[z541,z23,z40,z3,z5,z6]),(0,[z0,z60,z3,z8,z5,z6]),(0,[z960,z0,z1,z3,z5,z6]),(0,[z961,z1,z3,z8,z5,z6])],[(0,[z9,z0,z1,z3,z5,z839]),(0,[z0,z1,z3,z103,z5,z502]),(0,[z0,z1,z3,z962,z5,z6]),(0,[z963,z1,z3,z8,z5,z6]),(0,[z35,z1,z3,z5,z6,z337]),(0,[z560,z0,z1,z3,z5,z105])],[(0,[z0,z1,z964,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z773])],[(0,[z24,z1,z89,z42,z5,z6]),(0,[z0,z1,z3,z965,z5,z6]),(0,[z1,z3,z8,z6,z830,z235]),(0,[z1,z3,z8,z5,z6,z966]),(0,[z0,z1,z3,z967,z5,z6])],[(0,[z968,z0,z1,z3,z5,z6]),(0,[z969,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z256,z5,z6]),(0,[z25,z1,z3,z8,z6,z235]),(0,[z26,z35,z0,z3,z6,z169]),(0,[z0,z1,z970,z3,z8,z5]),(0,[z0,z1,z8,z5,z6,z848])],[(0,[z308,z0,z1,z3,z5,z6]),(0,[z0,z971,z3,z8,z5,z6]),(0,[z17,z215,z0,z1,z8,z5]),(0,[z104,z1,z8,z6,z337,z16]),(0,[z0,z1,z3,z133,z5,z230])],[(0,[z972,z0,z1,z3,z5,z6]),(0,[z0,z60,z3,z8,z68,z5]),(0,[z313,z9,z0,z1,z5,z6]),(0,[z0,z1,z3,z8,z5,z839]),(0,[z141,z25,z1,z3,z6,z235]),(0,[z0,z1,z3,z973,z5,z6]),(0,[z22,z0,z8,z223,z29,z5]),(0,[z974,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z975,z5,z6]),(0,[z0,z976,z3,z8,z5,z6])]],
   [[(0,[z178,z0,z1,z3,z5,z10]),(0,[z35,z0,z1,z3,z383,z5]),(0,[z0,z1,z36,z3,z133,z5]),(0,[z0,z1,z3,z977,z5,z6]),(0,[z978,z0,z1,z3,z5,z6]),(0,[z17,z0,z1,z8,z5,z102]),(0,[z0,z1,z8,z5,z979,z102])],[(0,[z218,z0,z1,z3,z8,z199]),(0,[z0,z1,z3,z8,z980,z5]),(0,[z832,z0,z1,z4,z5,z6]),(0,[z629,z0,z3,z8,z383,z5]),(0,[z981,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z6,z848])],[(0,[z218,z11,z0,z1,z3,z5]),(0,[z9,z0,z1,z3,z5,z456]),(0,[z160,z0,z1,z3,z5,z6]),(0,[z17,z0,z8,z5,z101,z102]),(0,[z0,z1,z3,z5,z6,z982]),(0,[z53,z54,z0,z1,z3,z171])],[(0,[z0,z1,z3,z5,z6,z983]),(0,[z9,z11,z1,z3,z5,z6]),(0,[z0,z1,z3,z984,z5,z6]),(0,[z11,z0,z985,z3,z5,z6]),(0,[z0,z3,z8,z5,z6,z143])],[(0,[z9,z23,z40,z3,z5,z6]),(0,[z0,z1,z3,z5,z986,z6]),(0,[z75,z0,z3,z8,z5,z716]),(0,[z63,z1,z200,z3,z8,z6]),(0,[z0,z1,z955,z3,z8,z5])],[(0,[z0,z1,z3,z987,z5,z6]),(0,[z35,z0,z83,z3,z111,z6]),(0,[z104,z0,z1,z8,z6,z848])],[(0,[z9,z0,z1,z3,z5,z230]),(0,[z124,z0,z3,z8,z5,z230]),(0,[z124,z0,z36,z3,z8,z5]),(0,[z0,z3,z8,z5,z6,z988])],[(0,[z0,z1,z3,z989,z5,z6]),(0,[z0,z1,z3,z990,z5,z6]),(0,[z207,z88,z1,z3,z5,z6]),(0,[z0,z1,z2,z454,z5,z6]),(0,[z299,z0,z1,z149,z5,z6]),(0,[z75,z11,z0,z3,z5,z112]),(0,[z991,z0,z1,z3,z5,z6]),(0,[z34,z1,z3,z184,z6,z332]),(0,[z0,z1,z3,z8,z5,z456]),(0,[z104,z0,z1,z133,z6,z16]),(0,[z35,z0,z1,z36,z3,z5]),(0,[z53,z0,z1,z3,z8,z540]),(0,[z992,z0,z3,z8,z5,z6])]],
   [[(0,[z69,z0,z1,z3,z5,z615]),(0,[z0,z1,z3,z5,z6,z993]),(0,[z75,z0,z3,z42,z5,z112]),(0,[z994,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z329,z5,z105])],[(0,[z995,z0,z1,z3,z5,z6]),(0,[z835,z63,z1,z3,z5,z6])],[(0,[z0,z1,z3,z996,z5,z6]),(0,[z0,z1,z3,z8,z6,z747])],[(0,[z0,z1,z3,z8,z5,z997]),(0,[z0,z1,z3,z8,z998,z6]),(0,[z0,z1,z3,z369,z5,z6]),(0,[z9,z597,z1,z3,z5,z6]),(0,[z0,z999,z1,z3,z5,z6]),(0,[z158,z0,z3,z864,z5,z6]),(0,[z0,z1,z3,z8,z5,z230])],[(0,[z0,z3,z8,z5,z6,z1000]),(0,[z0,z3,z8,z111,z6,z503]),(0,[z768,z0,z1,z3,z8,z5])],[(0,[z0,z1,z3,z1001,z5,z6]),(0,[z207,z1,z3,z184,z5,z6]),(0,[z0,z1,z3,z1002,z5,z6]),(0,[z0,z1,z3,z1003,z5,z6]),(0,[z314,z0,z3,z8,z5,z716]),(0,[z53,z54,z0,z1,z3,z42])],[(0,[z9,z0,z435,z3,z5,z6]),(1,[z22,z413,z0,z8,z5]),(0,[z1004,z0,z3,z8,z5,z6])],[(0,[z88,z1,z120,z8,z5,z6]),(0,[z11,z0,z1,z3,z68,z5]),(0,[z9,z0,z1,z3,z5,z1005]),(0,[z629,z0,z49,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1006]),(0,[z63,z1,z3,z263,z5,z6])]],
   [[(0,[z0,z1,z51,z3,z383,z5]),(0,[z0,z1,z3,z103,z5,z773])],[(0,[z23,z40,z3,z8,z5,z6]),(0,[z24,z35,z1,z89,z5,z6]),(0,[z9,z0,z755,z3,z5,z6]),(0,[z1007,z0,z1,z3,z5,z6]),(0,[z1008,z0,z1,z3,z5,z6])],[(0,[z1009,z0,z1,z3,z8,z5]),(0,[z17,z9,z0,z1,z5,z102]),(0,[z0,z1,z3,z791,z5,z6]),(0,[z1010,z0,z1,z3,z8,z6]),(0,[z629,z0,z3,z12,z5,z6]),(0,[z0,z1,z3,z1011,z5,z6]),(0,[z37,z0,z8,z5,z77,z6])],[(0,[z86,z166,z3,z8,z5,z6]),(0,[z1,z3,z8,z184,z6,z555]),(0,[z0,z1,z3,z1012,z5,z6]),(0,[z772,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z8,z5,z1005]),(0,[z9,z0,z1,z3,z78,z21]),(0,[z22,z0,z8,z29,z5,z6]),(0,[z0,z1,z3,z1013,z5,z6]),(0,[z0,z1,z8,z5,z6,z979])],[(0,[z0,z1,z3,z8,z68,z199]),(0,[z9,z1,z3,z201,z5,z6]),(0,[z0,z1,z3,z1014,z5,z6]),(0,[z22,z0,z8,z567,z5,z6]),(0,[z0,z1,z3,z42,z228,z6]),(0,[z0,z1,z3,z1015,z5,z6]),(0,[z35,z0,z1,z3,z6,z407]),(0,[z768,z0,z1,z3,z8,z21])],[(0,[z0,z1016,z3,z8,z5,z6]),(0,[z0,z1017,z3,z8,z5,z6]),(0,[z330,z0,z1,z793,z5,z6]),(0,[z0,z1,z3,z8,z1018,z6]),(0,[z35,z37,z0,z3,z5,z6])],[(0,[z0,z1,z3,z42,z5,z6]),(0,[z0,z1,z3,z8,z1019,z6]),(0,[z0,z1,z3,z1020,z5,z6]),(1,[z1,z3,z8,z6,z830])]],
   [[(0,[z0,z3,z8,z5,z6,z1021]),(0,[z9,z0,z3,z5,z6,z143]),(0,[z141,z207,z1,z3,z5,z6]),(0,[z62,z0,z1,z5,z6,z648])],[(0,[z0,z1,z3,z1022,z5,z6]),(0,[z86,z166,z9,z3,z5,z6]),(0,[z367,z183,z0,z3,z5,z6]),(0,[z0,z1,z1023,z3,z8,z5]),(0,[z35,z0,z1,z3,z130,z6]),(0,[z0,z1,z3,z1024,z5,z6]),(0,[z91,z0,z1,z3,z5,z105]),(0,[z0,z1,z3,z8,z78,z21])],[(0,[z0,z1,z3,z1025,z5,z6]),(0,[z330,z0,z930,z3,z5,z6]),(0,[z0,z1026,z1,z3,z5,z6]),(0,[z1027,z0,z1,z3,z5,z6]),(0,[z0,z3,z133,z5,z6,z143]),(0,[z35,z0,z1,z200,z341,z6]),(0,[z459,z0,z280,z3,z5,z6])],[(0,[z0,z1,z3,z8,z5,z1028]),(0,[z0,z1,z3,z8,z5,z943]),(0,[z91,z0,z1,z3,z5,z10]),(0,[z11,z0,z1,z3,z1019,z6]),(0,[z0,z1,z3,z5,z6,z1029]),(0,[z1030,z0,z1,z3,z5,z6]),(0,[z0,z83,z3,z8,z6,z713]),(0,[z1031,z0,z1,z3,z5,z6]),(0,[z104,z63,z1,z8,z6,z16]),(0,[z0,z1,z8,z5,z77,z979]),(0,[z0,z1,z3,z8,z795,z5])],[(0,[z0,z1,z3,z8,z5,z1032]),(0,[z35,z0,z361,z3,z5,z6]),(0,[z0,z3,z8,z5,z6,z1033]),(0,[z0,z1,z3,z1034,z5,z6]),(0,[z0,z1,z3,z1035,z5,z6]),(0,[z0,z1,z1036,z3,z5,z6])],[(0,[z1037,z0,z1,z3,z5,z6]),(0,[z314,z0,z3,z8,z65,z5]),(0,[z0,z1,z3,z290,z5,z6]),(0,[z1038,z0,z3,z8,z5,z6]),(0,[z1039,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z1040,z5,z6]),(0,[z0,z1,z3,z8,z1041,z6])],[(0,[z1042,z0,z1,z3,z5,z6]),(0,[z1043,z0,z1,z3,z5,z6]),(0,[z35,z0,z1,z3,z429,z6]),(0,[z1044,z0,z1,z3,z8,z5]),(0,[z0,z1,z3,z1045,z5,z6]),(0,[z1,z3,z8,z5,z6,z1046]),(1,[z0,z1,z8,z6,z848]),(0,[z20,z0,z1,z3,z78,z21])]],
   [[(0,[z9,z1,z3,z5,z6,z337]),(0,[z9,z1,z204,z3,z5,z6]),(0,[z1047,z0,z1,z3,z5,z6]),(0,[z1048,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z1049]),(0,[z0,z60,z3,z8,z199,z6]),(0,[z25,z1,z186,z3,z8,z6]),(0,[z330,z0,z1,z3,z5,z943]),(0,[z0,z1,z3,z348,z5,z6]),(0,[z0,z1,z3,z5,z6,z352]),(0,[z0,z1,z3,z5,z6,z1050]),(0,[z11,z0,z3,z5,z6,z143]),(0,[z11,z379,z1,z3,z5,z6]),(0,[z25,z293,z1,z3,z8,z6]),(0,[z35,z167,z1,z3,z5,z269]),(0,[z13,z0,z3,z5,z6,z239])],[(0,[z121,z11,z0,z1,z3,z6]),(0,[z0,z1,z3,z5,z1051,z6]),(0,[z0,z1052,z3,z8,z5,z6]),(0,[z35,z0,z1,z85,z5,z77])],[(0,[z0,z1,z3,z5,z6,z1053]),(0,[z25,z9,z1,z3,z6,z235]),(0,[z158,z0,z244,z3,z5,z6]),(0,[z0,z3,z8,z5,z6,z713]),(0,[z0,z1,z3,z1054,z5,z6])],[(0,[z0,z1,z3,z8,z1055,z6]),(0,[z9,z652,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z1056,z6]),(0,[z22,z413,z0,z3,z8,z5]),(0,[z0,z1,z954,z3,z5,z6]),(0,[z827,z1,z3,z8,z5,z6]),(0,[z0,z49,z3,z864,z5,z6]),(0,[z1057,z0,z1,z3,z5,z6]),(0,[z1,z3,z5,z6,z337,z801])],[(0,[z0,z1,z3,z8,z1058,z5]),(0,[z9,z252,z1,z3,z5,z6]),(0,[z34,z0,z1,z3,z156,z6]),(0,[z0,z1,z1059,z3,z5,z6]),(0,[z0,z435,z3,z5,z6,z105]),(0,[z0,z1,z3,z6,z747,z225])],[(0,[z1060,z0,z1,z3,z5,z6]),(0,[z9,z0,z1,z3,z383,z5]),(0,[z0,z1,z3,z1061,z5,z6]),(0,[z167,z1,z3,z8,z5,z269]),(0,[z0,z1,z3,z8,z5,z1062])],[(0,[z0,z1,z3,z1063,z5,z6]),(0,[z54,z768,z0,z1,z3,z8])]],
   [[(0,[z1064,z0,z1,z8,z5,z6]),(0,[z0,z1,z3,z1065,z5,z6]),(0,[z35,z0,z1,z3,z110,z6]),(0,[z1066,z0,z1,z3,z5,z6]),(0,[z594,z308,z1,z3,z5,z6]),(0,[z35,z0,z739,z3,z5,z6])],[(0,[z9,z287,z1,z3,z5,z6]),(0,[z629,z0,z3,z474,z5,z6]),(0,[z0,z1,z3,z1067,z5,z6])],[(0,[z0,z1,z3,z1068,z5,z6]),(0,[z62,z0,z1,z307,z5,z6]),(0,[z0,z1,z3,z378,z5,z6])],[(0,[z9,z1,z3,z266,z5,z6]),(0,[z0,z1,z3,z5,z6,z382]),(0,[z62,z50,z0,z1,z5,z6]),(0,[z0,z1,z3,z8,z383,z5]),(0,[z0,z1,z3,z1069,z5,z6])],[(0,[z1070,z0,z1,z3,z5,z6]),(0,[z0,z985,z3,z8,z5,z6]),(0,[z1071,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z1072,z6]),(0,[z1073,z0,z1,z3,z5,z6])],[(0,[z0,z1,z8,z5,z6,z1074]),(0,[z63,z1,z3,z8,z5,z6]),(0,[z207,z1,z3,z89,z5,z6]),(0,[z285,z0,z1,z465,z5,z6]),(0,[z1075,z0,z1,z3,z5,z6]),(0,[z1076,z1,z3,z8,z5,z6]),(0,[z0,z1,z85,z3,z211,z5]),(0,[z35,z75,z0,z3,z5,z112]),(0,[z313,z35,z0,z1,z5,z6]),(0,[z0,z1,z342,z4,z5,z6]),(0,[z0,z1,z3,z5,z6,z773]),(0,[z0,z1,z3,z1077,z5,z6])],[(0,[z56,z0,z244,z3,z5,z6]),(0,[z390,z0,z98,z3,z5,z6]),(0,[z1,z3,z8,z5,z6,z830]),(0,[z0,z1,z242,z134,z5,z6])],[(0,[z0,z1,z3,z8,z5,z1078]),(0,[z1079,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1080,z5,z6]),(0,[z0,z3,z8,z5,z6,z716]),(0,[z0,z1,z3,z18,z5,z6]),(0,[z104,z124,z0,z8,z6,z16])]],
   [[(0,[z0,z1,z3,z298,z5,z6]),(0,[z0,z1,z3,z8,z1081,z6]),(0,[z1082,z0,z1,z3,z5,z6]),(0,[z1083,z0,z1,z3,z5,z6]),(0,[z62,z50,z0,z435,z5,z6]),(0,[z629,z0,z3,z42,z5,z6]),(0,[z0,z3,z8,z5,z6,z869])],[(0,[z0,z1,z3,z5,z6,z1084]),(0,[z1,z3,z42,z5,z6,z337])],[(0,[z53,z54,z11,z0,z1,z3]),(0,[z0,z1,z1085,z3,z5,z6]),(0,[z34,z1,z3,z8,z6,z830]),(0,[z1086,z0,z3,z8,z5,z6]),(0,[z0,z1,z36,z3,z263,z5])],[(0,[z0,z1,z3,z1087,z5,z6]),(0,[z0,z1,z3,z369,z199,z6]),(0,[z1088,z0,z1,z3,z5,z6])],[(0,[z351,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1089,z5,z6]),(0,[z0,z1090,z3,z8,z5,z6]),(0,[z302,z0,z1,z3,z5,z105]),(0,[z0,z1,z3,z5,z6,z1091]),(0,[z1092,z1,z3,z8,z5,z6]),(0,[z0,z746,z3,z8,z5,z6]),(0,[z0,z1,z3,z412,z5,z6])],[(0,[z121,z9,z0,z1,z3,z6]),(0,[z1093,z1,z3,z8,z5,z6]),(0,[z1094,z0,z1,z3,z5,z6])],[(0,[z1095,z0,z3,z8,z5,z6]),(0,[z11,z1,z3,z82,z5,z6]),(0,[z1096,z0,z3,z8,z5,z6]),(0,[z22,z0,z3,z211,z5,z6]),(0,[z0,z1,z242,z4,z5,z6]),(0,[z0,z1,z3,z1097,z5,z6]),(0,[z0,z1,z85,z8,z5,z77])],[(0,[z0,z361,z3,z369,z5,z6]),(0,[z11,z603,z1,z3,z5,z6]),(0,[z1098,z0,z1,z3,z5,z6])]],
   [[(0,[z0,z1,z3,z1099,z5,z6]),(0,[z1100,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1101,z5,z6])],[(0,[z0,z1102,z3,z8,z5,z6]),(0,[z104,z0,z8,z6,z143,z16])],[(0,[z1103,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1104,z5,z6]),(0,[z0,z1,z3,z1105,z5,z6]),(0,[z35,z0,z1,z3,z6,z225])],[(0,[z11,z1,z3,z5,z6,z458]),(0,[z26,z0,z3,z8,z127,z6]),(0,[z188,z0,z3,z5,z6,z239])],[(0,[z0,z1,z3,z8,z5,z1106]),(0,[z1107,z0,z1,z3,z8,z6]),(0,[z88,z1,z120,z219,z5,z6]),(0,[z9,z37,z0,z3,z5,z6]),(0,[z1108,z0,z1,z3,z5,z6]),(0,[z0,z3,z8,z5,z6,z1109]),(0,[z53,z54,z0,z1,z3,z209])],[(0,[z23,z631,z3,z8,z5,z6]),(0,[z25,z1,z3,z6,z352,z235]),(0,[z313,z0,z1,z868,z5,z6]),(0,[z0,z3,z263,z5,z6,z143])],[(0,[z0,z1,z3,z1110,z5,z6]),(0,[z0,z1,z3,z1111,z5,z6]),(0,[z22,z35,z0,z29,z5,z6]),(0,[z413,z0,z47,z1,z8,z5]),(0,[z0,z1,z3,z1112,z5,z6])],[(0,[z0,z1,z3,z1113,z5,z6]),(0,[z1,z3,z8,z5,z1114,z6]),(0,[z50,z0,z1,z52,z5,z6])]],
   [[(0,[z9,z0,z1,z200,z341,z6]),(0,[z63,z11,z1,z3,z5,z6]),(0,[z22,z0,z29,z42,z5,z6]),(0,[z0,z1,z3,z1115,z5,z6]),(0,[z0,z1,z3,z8,z6,z713]),(0,[z17,z35,z0,z1,z5,z102]),(0,[z0,z1,z3,z42,z322,z6])],[(0,[z1116,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1117,z5,z6]),(0,[z0,z1,z3,z8,z5,z1118]),(0,[z0,z3,z42,z5,z6,z101]),(0,[z0,z1,z3,z5,z6,z1119])],[(0,[z1120,z0,z3,z8,z5,z6]),(0,[z377,z0,z3,z12,z5,z6]),(0,[z1121,z1,z3,z8,z5,z6]),(0,[z1,z3,z42,z5,z6,z750])],[(0,[z0,z361,z3,z42,z5,z6]),(0,[z466,z0,z60,z3,z5,z6]),(0,[z11,z635,z1,z3,z5,z6]),(0,[z0,z1,z1122,z8,z5,z6])],[(0,[z9,z0,z1,z3,z5,z1123]),(0,[z0,z1,z8,z5,z6,z1124]),(0,[z0,z3,z864,z12,z5,z6])],[(0,[z0,z1,z1125,z8,z5,z6]),(0,[z0,z1,z3,z1126,z5,z6]),(0,[z0,z28,z3,z211,z5,z6]),(0,[z0,z1,z3,z1127,z5,z6]),(0,[z1128,z1,z3,z8,z5,z6])],[(0,[z9,z413,z0,z1,z3,z5]),(0,[z9,z31,z1,z3,z5,z6]),(0,[z11,z207,z1,z3,z5,z6]),(0,[z0,z1,z3,z528,z42,z6]),(0,[z104,z0,z1,z8,z230,z16])],[(0,[z0,z1129,z3,z8,z5,z6]),(0,[z9,z167,z1,z3,z5,z269]),(0,[z0,z1,z1130,z3,z5,z6]),(0,[z37,z0,z3,z8,z5,z6]),(0,[z0,z1,z1131,z3,z8,z5])]],
   [[(0,[z0,z1,z3,z8,z5,z1132]),(0,[z9,z0,z1,z85,z5,z77]),(1,[z1,z3,z791,z5,z6]),(0,[z0,z36,z3,z8,z5,z143]),(0,[z0,z1,z3,z1133,z5,z6]),(0,[z948,z1,z3,z42,z5,z6])],[(0,[z0,z1,z3,z8,z5,z1123]),(0,[z273,z577,z0,z3,z5,z6]),(0,[z11,z0,z1,z200,z341,z6]),(0,[z35,z34,z1,z3,z184,z6]),(0,[z0,z1,z3,z1134,z5,z6]),(0,[z0,z1,z3,z8,z5,z1135]),(0,[z124,z3,z8,z5,z6,z337]),(0,[z17,z0,z1,z8,z5,z153])],[(0,[z104,z0,z1,z317,z8,z6]),(0,[z1136,z0,z1,z8,z5,z6]),(0,[z1137,z0,z1,z3,z5,z6])],[(0,[z0,z1,z1138,z8,z5,z6]),(0,[z11,z386,z1,z3,z5,z6]),(0,[z35,z314,z0,z3,z65,z5])],[(0,[z0,z1139,z3,z8,z5,z6]),(0,[z53,z9,z54,z0,z1,z3]),(0,[z0,z1,z3,z5,z6,z1140]),(0,[z330,z564,z1,z3,z5,z6])],[(0,[z9,z1,z3,z5,z520,z6]),(0,[z35,z46,z1,z3,z5,z157]),(0,[z0,z1,z3,z84,z5,z6]),(0,[z1141,z0,z1,z3,z5,z6])],[(0,[z22,z0,z8,z690,z5,z6]),(0,[z0,z1,z3,z5,z6,z1142]),(0,[z9,z0,z1,z793,z5,z6]),(0,[z11,z0,z1,z3,z5,z456]),(0,[z0,z1,z3,z1143,z5,z6]),(0,[z46,z207,z1,z3,z5,z6]),(0,[z22,z0,z693,z8,z5,z6]),(0,[z35,z0,z3,z5,z6,z101]),(0,[z1144,z0,z1,z3,z5,z6]),(0,[z0,z1,z85,z8,z5,z979])],[(0,[z1,z3,z8,z5,z6,z337]),(0,[z1145,z0,z1,z3,z8,z5]),(0,[z1146,z0,z1,z3,z8,z5])]],
   [[(0,[z11,z23,z40,z3,z5,z6]),(0,[z1147,z0,z1,z8,z5,z6]),(0,[z466,z0,z361,z3,z5,z6]),(0,[z0,z1,z3,z8,z1148,z6]),(0,[z330,z0,z1,z3,z256,z6]),(0,[z0,z774,z3,z8,z5,z6]),(1,[z0,z3,z8,z6,z713]),(0,[z0,z1,z3,z1149,z8,z6]),(0,[z1150,z1,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z5,z979])],[(0,[z1151,z0,z1,z3,z5,z6]),(0,[z1152,z0,z1,z3,z5,z6]),(0,[z1153,z0,z1,z8,z5,z6]),(0,[z0,z1154,z3,z8,z5,z6]),(0,[z0,z1,z3,z1155,z5,z6])],[(0,[z35,z0,z60,z3,z5,z6]),(0,[z9,z0,z930,z3,z5,z6]),(0,[z26,z0,z1,z3,z156,z6]),(0,[z11,z0,z1,z3,z5,z230]),(0,[z0,z1,z42,z5,z6,z587]),(0,[z818,z1,z3,z42,z5,z6])],[(0,[z9,z75,z0,z3,z5,z112]),(0,[z63,z9,z1,z3,z5,z6]),(0,[z0,z1,z3,z474,z5,z6]),(0,[z0,z1,z3,z650,z42,z6]),(0,[z0,z1,z1156,z8,z5,z6]),(0,[z1157,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1158,z5,z6]),(0,[z35,z0,z1,z3,z262,z6])],[(0,[z35,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z369,z68,z5]),(0,[z9,z665,z1,z3,z5,z6]),(0,[z1159,z0,z1,z3,z5,z6]),(0,[z124,z11,z0,z3,z5,z6]),(0,[z0,z1,z3,z1160,z5,z6]),(0,[z1161,z1,z3,z8,z5,z6]),(0,[z75,z0,z3,z211,z5,z112]),(0,[z104,z35,z0,z1,z6,z16]),(0,[z35,z0,z1,z3,z213,z6])],[(0,[z0,z1,z3,z1162,z5,z6]),(0,[z0,z1,z3,z1163,z5,z6]),(0,[z24,z121,z1,z3,z8,z6]),(0,[z35,z218,z0,z1,z3,z5]),(0,[z1164,z0,z3,z8,z5,z6]),(0,[z0,z1,z3,z1165,z5,z6]),(0,[z0,z1,z3,z864,z5,z6]),(0,[z1166,z0,z1,z3,z5,z6]),(0,[z17,z0,z1,z3,z211,z5]),(0,[z313,z75,z0,z8,z5,z6]),(0,[z124,z0,z3,z42,z5,z6])],[(1,[z1,z3,z8,z5,z862])],[(0,[z1167,z0,z1,z3,z5,z6]),(0,[z22,z413,z0,z1,z8,z5]),(0,[z0,z1,z3,z1168,z5,z6]),(0,[z0,z435,z51,z3,z5,z6])]],
   [[(0,[z729,z23,z3,z8,z5,z6]),(0,[z0,z1,z3,z8,z1169,z6]),(0,[z0,z1,z3,z5,z1170,z6]),(0,[z0,z28,z8,z5,z6,z539]),(0,[z0,z1171,z3,z8,z5,z6])],[(0,[z121,z0,z361,z3,z8,z6]),(0,[z9,z0,z1,z3,z5,z943])],[(0,[z0,z1,z3,z1172,z5,z6]),(0,[z11,z0,z435,z3,z5,z6]),(0,[z1173,z1,z3,z8,z5,z6]),(0,[z238,z0,z1,z3,z5,z6]),(0,[z1174,z0,z1,z3,z5,z6])],[(0,[z0,z3,z8,z1175,z5,z6])],[(0,[z0,z1,z3,z5,z1176,z6]),(0,[z0,z1,z3,z5,z510,z105]),(0,[z0,z3,z474,z12,z5,z6]),(0,[z0,z1,z3,z8,z5,z1177]),(0,[z0,z1,z3,z223,z42,z5]),(0,[z0,z1,z3,z1178,z5,z6]),(0,[z124,z0,z3,z263,z5,z6]),(0,[z1179,z1,z3,z8,z5,z6]),(0,[z768,z0,z1,z3,z8,z6])],[(0,[z86,z166,z3,z192,z5,z6]),(0,[z218,z466,z0,z1,z3,z5]),(0,[z1180,z1,z3,z8,z5,z6]),(0,[z0,z3,z8,z65,z5,z142]),(0,[z313,z314,z0,z1,z8,z5]),(0,[z0,z1,z2,z297,z5,z6])],[(0,[z0,z1,z3,z1181,z5,z6]),(0,[z46,z1,z3,z5,z109,z157]),(0,[z0,z1,z3,z5,z1182,z6]),(0,[z0,z1,z917,z3,z5,z6])],[(0,[z0,z1,z3,z1183,z5,z6]),(0,[z17,z0,z1,z8,z5,z683]),(0,[z35,z629,z0,z3,z5,z6])]],
   [[(0,[z11,z0,z1,z3,z78,z21]),(0,[z0,z1,z3,z8,z769,z6])],[(0,[z0,z1,z3,z5,z6,z1184]),(0,[z1185,z0,z3,z8,z5,z6]),(0,[z0,z1,z3,z5,z1186,z6]),(0,[z0,z1,z3,z263,z5,z6])],[(0,[z35,z0,z1,z3,z256,z6]),(0,[z34,z1,z3,z8,z59,z6]),(0,[z0,z1187,z3,z8,z5,z6]),(0,[z695,z0,z1,z3,z5,z105]),(0,[z0,z1,z3,z8,z78,z610])],[(0,[z0,z1,z3,z1188,z5,z6]),(0,[z218,z0,z1,z3,z42,z5]),(0,[z141,z0,z1,z3,z156,z6]),(0,[z11,z1,z3,z451,z5,z6]),(0,[z308,z1,z3,z184,z5,z6]),(0,[z0,z1,z3,z8,z5,z862]),(0,[z0,z1,z3,z1189,z5,z6]),(0,[z0,z1,z3,z211,z5,z6]),(0,[z75,z0,z3,z271,z5,z112]),(0,[z63,z1,z3,z133,z5,z6]),(0,[z1190,z0,z3,z8,z5,z6])],[(0,[z330,z308,z1,z3,z5,z6]),(0,[z44,z11,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z1191]),(0,[z0,z431,z49,z3,z5,z6]),(0,[z26,z0,z3,z6,z382,z169]),(0,[z0,z1,z3,z1192,z5,z6]),(0,[z62,z50,z629,z0,z5,z6])],[(0,[z0,z1193,z1,z3,z8,z6]),(0,[z0,z1,z3,z5,z6,z1194]),(0,[z0,z1,z3,z1195,z5,z6]),(1,[z0,z3,z864,z5,z6]),(0,[z832,z0,z1,z2,z5,z6]),(0,[z0,z1,z200,z8,z341,z6])],[(0,[z0,z1,z3,z1196,z5,z6]),(0,[z34,z1,z3,z8,z184,z6]),(0,[z25,z207,z1,z3,z5,z6])],[(1,[z1,z8,z730,z5,z6]),(0,[z24,z1,z317,z8,z5,z6]),(0,[z0,z1,z3,z42,z6,z33]),(0,[z11,z1,z3,z5,z6,z408]),(0,[z1197,z0,z1,z3,z5,z6]),(0,[z17,z37,z0,z8,z5,z6])]],
   [[(0,[z0,z1,z3,z1198,z5,z6]),(0,[z34,z0,z1,z3,z256,z6]),(0,[z1199,z0,z1,z3,z5,z6]),(0,[z0,z1,z1200,z3,z5,z6]),(0,[z1201,z0,z1,z3,z5,z6]),(0,[z37,z0,z3,z918,z5,z6]),(0,[z224,z0,z1,z3,z5,z424])],[(0,[z9,z1,z3,z163,z5,z6]),(0,[z104,z0,z1,z42,z6,z16])],[(0,[z0,z1,z3,z1202,z5,z6]),(0,[z0,z1,z1203,z8,z5,z6]),(0,[z0,z1204,z3,z8,z5,z6]),(0,[z0,z1,z3,z1205,z5,z6]),(0,[z207,z1,z3,z477,z5,z6]),(0,[z116,z0,z1,z5,z6,z648])],[(0,[z0,z1,z3,z8,z5,z1206]),(0,[z1207,z0,z1,z3,z5,z6]),(0,[z559,z50,z0,z1,z5,z6])],[(0,[z9,z1,z457,z3,z5,z6]),(0,[z11,z1,z3,z5,z6,z337]),(0,[z1208,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1209,z5,z6])],[(0,[z0,z1,z3,z1210,z5,z6]),(0,[z1211,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z1212]),(0,[z1,z3,z8,z5,z6,z1213]),(0,[z1214,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z8,z5,z1215]),(0,[z0,z1,z3,z1216,z5,z6]),(0,[z9,z0,z83,z3,z111,z6]),(0,[z308,z1,z3,z82,z5,z6]),(1,[z0,z1,z8,z5,z979])],[(0,[z218,z0,z60,z3,z8,z5]),(0,[z934,z121,z0,z1,z3,z6]),(0,[z0,z1217,z3,z8,z5,z6]),(0,[z1,z3,z8,z5,z269,z862])]],
   [[(0,[z1,z120,z8,z5,z6,z247]),(0,[z9,z0,z1,z36,z3,z5]),(0,[z1,z3,z8,z184,z6,z830]),(0,[z0,z1,z3,z8,z1218,z6]),(0,[z75,z0,z3,z8,z5,z112]),(0,[z62,z50,z0,z1,z5,z456])],[(0,[z9,z314,z0,z3,z65,z5]),(0,[z0,z1,z3,z42,z6,z95]),(0,[z894,z1,z3,z42,z5,z6]),(0,[z198,z0,z1,z3,z5,z105])],[(0,[z0,z1,z3,z1219,z5,z6]),(0,[z0,z1,z3,z1220,z5,z6]),(0,[z1221,z0,z1,z3,z5,z6]),(0,[z353,z11,z1,z3,z5,z6]),(0,[z11,z0,z1,z3,z383,z5]),(0,[z0,z1,z3,z5,z6,z1222]),(0,[z0,z435,z3,z8,z5,z6]),(0,[z0,z1,z3,z5,z6,z1223]),(0,[z0,z1,z3,z271,z5,z6]),(0,[z1224,z0,z1,z3,z5,z6]),(0,[z1225,z0,z3,z8,z5,z6])],[(0,[z0,z1,z3,z1226,z5,z6]),(0,[z0,z1,z3,z8,z1227,z6]),(0,[z828,z0,z3,z8,z5,z6]),(0,[z9,z46,z1,z3,z5,z157]),(0,[z413,z0,z1,z3,z1080,z5]),(0,[z416,z0,z1,z3,z42,z6]),(0,[z0,z1,z3,z1228,z5,z6])],[(0,[z0,z1,z8,z730,z5,z6]),(0,[z9,z0,z3,z5,z6,z101]),(0,[z207,z1,z3,z203,z5,z6]),(0,[z0,z1,z3,z5,z6,z332]),(0,[z0,z1229,z3,z8,z5,z6]),(0,[z0,z1,z3,z1230,z5,z6]),(0,[z1231,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1232,z5,z6]),(0,[z0,z1,z3,z5,z6,z747])],[(0,[z0,z1,z3,z1233,z5,z6]),(0,[z0,z83,z3,z84,z111,z6]),(0,[z75,z0,z8,z5,z587,z112])],[(0,[z75,z0,z3,z8,z5,z683]),(0,[z63,z1,z36,z3,z8,z5]),(0,[z17,z0,z1,z8,z5,z979]),(0,[z1234,z0,z1,z3,z5,z6])],[(0,[z11,z0,z83,z3,z111,z6]),(0,[z0,z1,z3,z5,z6,z1235])]],
   [[(0,[z9,z0,z60,z3,z5,z6]),(0,[z104,z63,z1,z3,z8,z6]),(0,[z0,z3,z8,z5,z230,z143])],[(0,[z26,z11,z0,z3,z6,z169]),(0,[z11,z0,z1,z36,z3,z5]),(0,[z1236,z0,z1,z3,z5,z6]),(0,[z1221,z63,z1,z3,z5,z6])],[(0,[z11,z314,z0,z3,z65,z5]),(0,[z0,z1,z3,z1237,z5,z6]),(0,[z1,z3,z8,z5,z6,z1238]),(0,[z26,z0,z3,z42,z6,z169]),(1,[z832,z0,z1,z5,z6])],[(0,[z0,z1,z3,z1239,z5,z6]),(0,[z351,z23,z40,z3,z5,z6]),(0,[z0,z1,z3,z1240,z5,z6]),(0,[z0,z1,z3,z1241,z5,z6]),(0,[z0,z1,z1242,z3,z5,z6]),(0,[z167,z1,z3,z42,z5,z269]),(0,[z0,z1,z51,z3,z5,z326]),(0,[z0,z1,z3,z1243,z5,z6]),(0,[z0,z1,z85,z8,z5,z312]),(0,[z919,z0,z3,z42,z5,z6])],[(0,[z218,z0,z361,z3,z8,z5]),(0,[z35,z0,z1,z3,z199,z6]),(0,[z0,z1,z3,z733,z5,z6]),(0,[z0,z1,z85,z8,z421,z5]),(0,[z0,z1,z3,z8,z5,z1244]),(0,[z1245,z0,z1,z3,z8,z5]),(0,[z26,z238,z0,z3,z6,z169]),(0,[z35,z0,z1204,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1246]),(0,[z1247,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z1248,z5,z6]),(0,[z121,z466,z0,z1,z3,z6]),(0,[z674,z0,z1,z3,z256,z6]),(0,[z1249,z1,z3,z8,z5,z6]),(0,[z35,z0,z1,z3,z489,z6])],[(0,[z9,z0,z1139,z3,z5,z6]),(0,[z0,z3,z8,z65,z5,z716]),(0,[z0,z1,z3,z1250,z5,z6])],[(0,[z781,z0,z3,z8,z5,z6]),(0,[z0,z1,z3,z5,z6,z1251]),(0,[z17,z37,z0,z8,z5,z102])]],
   [[(0,[z0,z1,z3,z8,z5,z1252]),(0,[z9,z1,z3,z5,z6,z640]),(0,[z0,z1,z3,z42,z655,z6])],[(0,[z86,z166,z3,z298,z5,z6]),(0,[z11,z0,z60,z3,z5,z6]),(0,[z183,z0,z49,z3,z5,z6]),(0,[z1253,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z12,z5,z456]),(0,[z35,z0,z1,z3,z5,z776])],[(0,[z1,z3,z8,z730,z5,z6]),(0,[z9,z1,z3,z5,z6,z644]),(0,[z46,z1,z3,z42,z5,z157]),(0,[z35,z0,z1,z3,z223,z5]),(0,[z0,z1,z3,z1254,z5,z6]),(0,[z0,z83,z3,z42,z111,z6]),(0,[z0,z1,z3,z686,z42,z6])],[(0,[z0,z1,z3,z8,z1255,z6]),(0,[z121,z0,z1,z3,z42,z6]),(0,[z9,z1,z3,z791,z5,z6]),(0,[z0,z1,z3,z156,z6,z225]),(0,[z0,z1,z3,z8,z5,z1256]),(0,[z1257,z0,z3,z8,z5,z6]),(0,[z900,z1,z3,z5,z6,z337])],[(0,[z0,z1,z3,z1258,z5,z6]),(0,[z9,z1096,z0,z3,z5,z6]),(0,[z9,z564,z1,z3,z5,z6]),(0,[z35,z0,z1,z3,z107,z6]),(0,[z0,z1,z3,z1259,z5,z6]),(0,[z0,z1,z3,z1260,z5,z6]),(0,[z0,z1,z3,z1261,z5,z6]),(0,[z22,z0,z8,z711,z5,z6]),(0,[z0,z280,z49,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z716]),(0,[z832,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z1262])],[(0,[z9,z0,z361,z3,z5,z6]),(0,[z0,z60,z3,z369,z5,z6]),(0,[z0,z1,z3,z8,z5,z1263]),(0,[z330,z0,z1,z3,z5,z6]),(0,[z9,z629,z0,z3,z5,z6]),(0,[z876,z0,z1,z3,z8,z5]),(0,[z1264,z0,z1,z3,z8,z5]),(0,[z167,z1,z3,z348,z5,z269]),(0,[z313,z0,z1,z42,z5,z6]),(0,[z160,z0,z1,z200,z341,z6]),(0,[z20,z0,z1,z3,z5,z6]),(0,[z53,z54,z0,z1,z3,z8])],[(0,[z413,z11,z0,z1,z3,z5]),(0,[z1265,z0,z1,z3,z5,z6]),(0,[z1266,z1,z3,z8,z5,z6])],[(0,[z0,z1,z3,z1267,z5,z6]),(0,[z1268,z0,z3,z8,z5,z6]),(0,[z0,z1,z3,z1269,z5,z6]),(0,[z0,z1,z8,z5,z77,z410]),(0,[z0,z1,z3,z329,z5,z6])]],
   [[(0,[z0,z1,z3,z8,z5,z1270]),(0,[z174,z0,z1,z3,z5,z6]),(0,[z466,z0,z1,z3,z5,z6]),(0,[z1271,z0,z1,z3,z5,z6]),(0,[z1,z3,z1272,z8,z5,z6]),(0,[z0,z1,z3,z1273,z5,z6])],[(0,[z9,z1,z3,z203,z5,z6]),(0,[z0,z191,z3,z12,z5,z6]),(0,[z35,z0,z1,z3,z6,z663]),(0,[z1,z3,z263,z5,z6,z337]),(0,[z0,z1,z85,z526,z8,z5]),(0,[z1274,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z8,z5,z1275]),(0,[z0,z1,z3,z8,z1276,z6]),(0,[z0,z1277,z3,z8,z5,z6]),(0,[z0,z1,z3,z1278,z5,z6]),(0,[z0,z1279,z3,z8,z5,z6]),(0,[z207,z1,z3,z5,z269,z6]),(0,[z0,z1,z3,z329,z103,z5])],[(0,[z86,z166,z11,z3,z5,z6]),(0,[z0,z1,z3,z8,z5,z1280]),(0,[z0,z1,z3,z8,z874,z6]),(0,[z54,z0,z1,z3,z156,z6]),(0,[z0,z1,z3,z412,z78,z21])],[(0,[z108,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z109]),(0,[z11,z1,z3,z791,z5,z6]),(0,[z13,z0,z49,z3,z5,z6]),(0,[z1,z3,z8,z5,z6,z1281])],[(0,[z86,z3,z8,z552,z5,z6]),(0,[z24,z11,z1,z89,z5,z6]),(0,[z1282,z0,z1,z8,z5,z6]),(0,[z0,z1283,z3,z8,z5,z6]),(0,[z1284,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z8,z882,z6]),(0,[z11,z0,z361,z3,z5,z6]),(0,[z466,z0,z1,z3,z68,z5]),(0,[z11,z0,z1,z3,z1276,z6]),(0,[z0,z1,z3,z1285,z5,z6]),(0,[z1286,z0,z1,z3,z5,z6]),(0,[z0,z1,z8,z6,z848,z16])],[(0,[z121,z0,z60,z3,z8,z6]),(0,[z1287,z0,z1,z3,z5,z6]),(1,[z313,z75,z0,z8,z5]),(0,[z35,z0,z1,z3,z5,z816])]],
   [[(0,[z23,z207,z1,z3,z5,z6]),(0,[z0,z1,z8,z5,z6,z1288]),(0,[z0,z3,z8,z6,z713,z169]),(0,[z35,z0,z1,z3,z76,z6])],[(0,[z121,z0,z1,z3,z8,z6]),(0,[z0,z60,z3,z42,z5,z6]),(0,[z218,z0,z1,z3,z369,z5]),(0,[z0,z3,z8,z5,z6,z1289])],[(0,[z0,z1,z687,z4,z5,z6]),(0,[z1290,z0,z1,z3,z5,z6]),(0,[z35,z0,z1,z3,z42,z6]),(0,[z35,z0,z1,z3,z368,z6])],[(0,[z0,z1,z3,z8,z5,z1291]),(0,[z0,z1,z3,z8,z1292,z6]),(0,[z0,z1293,z1,z3,z5,z6]),(0,[z1294,z0,z1,z3,z5,z6]),(0,[z35,z0,z1,z3,z483,z6]),(0,[z0,z1,z3,z383,z5,z105]),(0,[z1295,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z1296,z5,z6])],[(0,[z729,z40,z3,z8,z5,z6]),(0,[z0,z1,z3,z5,z6,z1297]),(0,[z11,z0,z1,z85,z5,z77]),(0,[z25,z35,z1,z3,z6,z235]),(0,[z0,z1,z3,z8,z5,z1298]),(1,[z0,z3,z8,z5,z716]),(0,[z62,z50,z0,z1,z383,z5]),(0,[z1,z36,z3,z8,z5,z337]),(0,[z0,z1,z3,z1299,z5,z6])],[(0,[z0,z1,z3,z8,z1300,z6]),(0,[z0,z1,z3,z1301,z5,z6]),(0,[z25,z1,z3,z42,z6,z235]),(0,[z0,z83,z3,z378,z111,z6]),(0,[z0,z3,z8,z5,z6,z1302])],[(0,[z1,z3,z82,z791,z5,z6]),(0,[z768,z0,z1,z3,z8,z78])],[(0,[z0,z1,z3,z8,z1303,z5]),(0,[z24,z361,z8,z89,z5,z6]),(0,[z208,z11,z1,z3,z5,z6]),(0,[z35,z0,z1,z5,z6,z587])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 520) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 520).take 520) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1040).take 301) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1341)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [520, 520, 301] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 93).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 93).take 95).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 188).take 68).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [93, 95, 68] = true :=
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

end PEqualNP.Outside.L_meta_87555

theorem PEqualNP.Outside.L_meta_87555 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3936921600) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3936921600) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87555.solve