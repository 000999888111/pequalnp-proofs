import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81237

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
  Nat.testBit (3936938152 * 2 ^ 32 + 3903373440) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0207286cd86cde1a#64 ++ 0x0040e50d9b0d9bc3#64 ++ 0xde3ff8fff8fffe3f#64 ++ 0xfbc7ff1fff1fffc7#64 : BitVec 256),
   (0x04d093162b162ae9#64 ++ 0x009a1262c562c55d#64 ++ 0xbfd09f1e3f1e3ffe#64 ++ 0xd7fa13e3c7e3c7ff#64 : BitVec 256),
   (0x0160c5a345a34570#64 ++ 0x802c18b468b468ae#64 ++ 0xffe0e7e3c7e3c7fb#64 ++ 0x7ffc1cfc78fc78ff#64 : BitVec 256),
   (0xafbb06fc06fc0780#64 ++ 0x55f760df80df80f0#64 ++ 0x2fff07fc07fc07c4#64 ++ 0x65ffe0ff80ff80f8#64 : BitVec 256),
   (0x99fdf80007dbb000#64 ++ 0x333fbf0000fb7600#64 ++ 0xcbfff80007fff800#64 ++ 0x797fff0000ffff00#64 : BitVec 256),
   (0x79feffdbb0000000#64 ++ 0x0f3fdffb76000000#64 ++ 0x0dfffffff8000007#64 ++ 0x81bfffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 12]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0000002040204410 0x0000000408040882 0xde20e0e3c0e3c63b 0x7bc41c1c781c78c7

def z1 : W := mkw 0x0006284890000000 0x0000c50912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z2 : W := mkw 0x0160c5a345a34570 0x802c18b468b468ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z3 : W := mkw 0x0207286cd86cde1a 0x0040e50d9b0d9bc3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z4 : W := mkw 0x04d093162b162ae9 0x009a1262c562c55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z5 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0xcbfff80007fff800 0x797fff0000ffff00

def z6 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z7 : W := mkw 0x0165e80005cb9000 0x002cbd0000b97200 0xcbfff80007fff800 0x797fff0000ffff00

def z8 : W := mkw 0x0367edefddefdf7a 0x806cfdbdfbbdfbef 0xffffffffffffffff 0xffffffffffffffff

def z9 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x0dfffffff8000007 0x81bfffffff000000

def z10 : W := mkw 0x0000000001020060 0x000000000020400c 0xb2000000070207f8 0x5640000000e040ff

def z11 : W := mkw 0x0005280000489000 0x0000a50000091200 0xca3ff80000fff800 0x7947ff00001fff00

def z12 : W := mkw 0x0040810201020060 0x000810204020400c 0xbfc08702070207fa 0x57f810e040e040ff

def z13 : W := mkw 0x02072868d068d412 0x0040e50d1a0d1a82 0xde2fe0e3c0e3c63b 0x7bc5fc1c781c78c7

def z14 : W := mkw 0x02010024486cde1a 0x00402004890d9bc3 0xd200000000fffe38 0x7a400000001fffc7

def z15 : W := mkw 0x79f8d79320000000 0x0f3f1af264000000 0x01c0070000000000 0x003800e000000000

def z16 : W := mkw 0x0202006cd8244e1a 0x0040400d9b0489c3 0x140000fff800063f 0x8280001fff0000c7

def z17 : W := mkw 0xaffbd7ff6fff6ff9 0xd5ff7affedffedff 0xffffffffffffffff 0xffffffffffffffff

def z18 : W := mkw 0x0000002045a34570 0x8000000408b468ae 0xf200000007e3c7f8 0x7e40000000fc78ff

def z19 : W := mkw 0x789e3a58b0000000 0x0f13c74b16000000 0x001f181c38000004 0x8003e30387000000

def z20 : W := mkw 0x0040c00001030000 0x0008180000206000 0xc000e0000003c000 0x18001c0000007800

def z21 : W := mkw 0x06d193366b7efefb 0x00da3266cd6fdfdf 0xffd09f1e3ffffffe 0xfffa13e3c7ffffff

def z22 : W := mkw 0xae9f2a5c9a5c9a8a 0x55d3e54b934b9351 0x001f181c381c3804 0x8003e30387038700

def z23 : W := mkw 0x01f0d7b365a34570 0x803e1af66cb468ae 0xfff0ffffffe3c7ff 0xfffe1ffffffc78ff

def z24 : W := mkw 0xf9ffffdbb4c99000 0x3f3ffffb76993200 0x4dfffffff8e1c007 0xa9bfffffff1c3800

def z25 : W := mkw 0x8001000007dbb000 0x3000200000fb7600 0xc200000007fff800 0x7840000000ffff00

def z26 : W := mkw 0x99fdfda347fbf570 0xb33fbfb468ff7eae 0xffffffe3c7fffffb 0x7ffffffc78ffffff

def z27 : W := mkw 0x0207286c986c9e0a 0x0040e50d930d93c1 0x0e3f18fc38fc3e04 0xe1c7e31f871f87c0

def z28 : W := mkw 0x02072868d068d412 0x0040e50d1a0d1a82 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z29 : W := mkw 0xab2b04e804e80500 0x5565609d009d00a0 0x002f00e000e00000 0x2005e01c001c0000

def z30 : W := mkw 0x0004280000009000 0x0000850000001200 0xc000f8000003f800 0x18001f0000007f00

def z31 : W := mkw 0x19fcf80000000000 0x033f9f0000000000 0x09fff80000000000 0x013fff0000000000

def z32 : W := mkw 0x89bd280006d89000 0x1137a50000db1200 0xcbfff80007fff800 0x797fff0000ffff00

def z33 : W := mkw 0x0160c58305830160 0x802c18b060b0602c 0x21c00700070001c0 0x043800e000e00038

def z34 : W := mkw 0x79feffdbb5830000 0x0f3fdffb76b06000 0xcfffffffffe3c007 0xf9fffffffffc7800

def z35 : W := mkw 0x000005a340204570 0x800000b4680408ae 0xfe20e7e3c0e3c7fb 0x7fc41cfc781c78ff

def z36 : W := mkw 0x06d3937e2b7e2ee9 0x00da726fc56fc5dd 0xbfff9ffe3ffe3ffe 0xf7fff3ffc7ffc7ff

def z37 : W := mkw 0x0000000003122000 0x0000000000624400 0x82000000071e3800 0x5040000000e3c700

def z38 : W := mkw 0x260206fc00240780 0x44c040df800480f0 0x240007fc000007c4 0x048000ff800000f8

def z39 : W := mkw 0xbffffefc07ffb780 0x77ffffdf80fff6f0 0xeffffffc07ffffc4 0x7dffffff80fffff8

def z40 : W := mkw 0x1044f8000103b000 0x22089f0000207600 0xc000f8000003f800 0x18001f0000007f00

def z41 : W := mkw 0x0160c58300000000 0x002c18b060000000 0x0de0e7e3c0000003 0x01bc1cfc78000000

def z42 : W := mkw 0x989d38000258b000 0x3313a700004b1600 0x001f1800001c3800 0x0003e30000038700

def z43 : W := mkw 0x012004a004a00500 0x00240094009400a0 0x2fe007e007e007c0 0x65fc00fc00fc00f8

def z44 : W := mkw 0x0203006c006c0600 0x0040600d800d80c0 0x0e3f00fc00fc0604 0x61c7e01f801f80c0

def z45 : W := mkw 0x0160c5a305a30560 0x802c18b460b460ac 0x2fe007e007e007c0 0x65fc00fc00fc00f8

def z46 : W := mkw 0x99fdf9022fdbb869 0x333fbf2045fb770d 0xdbfff8023ffff83a 0xfb7fff0047ffff07

def z47 : W := mkw 0x8601002406fc0780 0x50c0200480df80f0 0x2200000007fc07c0 0x6440000000ff80f8

def z48 : W := mkw 0xffffffffb6fc0780 0x5ffffffff6df80f0 0x2ffffffffffc07c7 0xe5ffffffffff80f8

def z49 : W := mkw 0x0000000408040a08 0x0000000081008141 0x9e10981e381e3e3e 0xd3c21303c703c7c7

def z50 : W := mkw 0x06d7bb7efb7efefb 0x00daf76fdf6fdfdf 0xffffffffffffffff 0xffffffffffffffff

def z51 : W := mkw 0xf9fdff9327dbb000 0x3f3fbff264fb7600 0xcbffff0007fff800 0x797fffe000ffff00

def z52 : W := mkw 0x60062fdbb0000000 0x0c00c5fb76000000 0x0c3ffffff8000007 0x8187ffffff000000

def z53 : W := mkw 0x99f8d00007932000 0x333f1a0000f26400 0x01c0000007000000 0x0038000000e00000

def z54 : W := mkw 0x260206fcd8244f9a 0x44c040df9b0489f3 0x340007fff80007ff 0x868000ffff0000ff

def z55 : W := mkw 0xaffb96fc07fe2780 0x55ff72df80ffc4f0 0xafff9ffc07fe3fc4 0x75fff3ff80ffc7f8

def z56 : W := mkw 0x9ffdf82407ffb780 0x73ffbf0480fff6f0 0xebfff80007ffffc0 0x7d7fff0000fffff8

def z57 : W := mkw 0xac98021002100080 0x5593004200420010 0x0000000000000000 0x0000000000000000

def z58 : W := mkw 0x99fdfd8307dbb160 0xb33fbfb060fb762c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z59 : W := mkw 0x012044a144a14510 0x80240894289428a2 0x402060e1c0e1c001 0x28040c1c381c3800

def z60 : W := mkw 0x049012142a142a89 0x0092024285428551 0x0010181c381c3804 0x8002030387038700

def z61 : W := mkw 0xadb8069006900180 0x55b700d200d20030 0x21c00700070001c0 0x043800e000e00038

def z62 : W := mkw 0xf9ffffdbb7dbb000 0x3f3ffffb76fb7600 0xcffffffffffff807 0xf9ffffffffffff00

def z63 : W := mkw 0x9dfdfb162fdfbae9 0x33bfbf62c5fbf75d 0xffffff1e3ffffffe 0xffffffe3c7ffffff

def z64 : W := mkw 0x992d680004c99000 0x3325ad0000993200 0x402f600000e1c000 0x2805ec00001c3800

def z65 : W := mkw 0xafbb06f806f80580 0x55f760df00df00b0 0x21ef07e007e001c0 0x243de0fc00fc0038

def z66 : W := mkw 0x04000000031220e1 0x008000000062441c 0x20000000070001c0 0x0400000000e00038

def z67 : W := mkw 0x5247f96ff86cde1a 0x0a48ff2dff0d9bc3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z68 : W := mkw 0x06d7bb5ebb5ebaeb 0x00daf76bd76bd75d 0xbfdf9f1e3f1e3ffe 0xd7fbf3e3c7e3c7ff

def z69 : W := mkw 0x792e6cc990000000 0x0f25cd9932000000 0x002f60e1c0000001 0x0005ec1c38000000

def z70 : W := mkw 0x79fefffbf5a34570 0x8f3fdfff7eb468ae 0xffffffffffe3c7ff 0xfffffffffffc78ff

def z71 : W := mkw 0x7bfefffff8244e1a 0x0f7fdfffff0489c3 0x1dfffffff800063f 0x83bfffffff0000c7

def z72 : W := mkw 0x0160c58301020060 0x002c18b06020400c 0xbfe0e7e3c70207fb 0x57fc1cfc78e040ff

def z73 : W := mkw 0x5004680190000000 0x0a008d0032000000 0x00006001c0000001 0x00000c0038000000

def z74 : W := mkw 0x79fefffbf4a14510 0x8f3fdfff7e9428a2 0x4dfffffff8e1c007 0xa9bfffffff1c3800

def z75 : W := mkw 0x1164f8000583b000 0x222c9f0000b07600 0xcbe0f80007e3f800 0x797c1f0000fc7f00

def z76 : W := mkw 0x00d0900003122000 0x001a120000624400 0x01c0000007000000 0x0038000000e00000

def z77 : W := mkw 0x7bfffffff86cde1a 0x0f7fffffff0d9bc3 0xdffffffff8fffe3f 0xfbffffffff1fffc7

def z78 : W := mkw 0xafbb06fc4efcdf9a 0x55f760df89df9bf3 0xffff07fc07fffffc 0x7fffe0ff80ffffff

def z79 : W := mkw 0x0490021402140280 0x0092004280428050 0x2fd0071c071c07c4 0x45fa00e380e380f8

def z80 : W := mkw 0x05f0d7b76fb76ff9 0x80be1af6edf6edff 0xfff0ffffffffffff 0xfffe1fffffffffff

def z81 : W := mkw 0x0200002448244e1a 0x00400004890489c3 0x1000000000000638 0x02000000000000c7

def z82 : W := mkw 0x0363c5ef45ef4770 0x806c78bde8bde8ee 0xffffe7ffc7ffc7ff 0x7ffffcfff8fff8ff

def z83 : W := mkw 0x192c680000000000 0x03258d0000000000 0x002f600000000000 0x0005ec0000000000

def z84 : W := mkw 0x8691023406fc0780 0x50d2204680df80f0 0x2fd0071c07fc07c4 0x65fa00e380ff80f8

def z85 : W := mkw 0x1044f9022903b869 0x22089f204520770d 0xd000f8023803f83a 0x9a001f0047007f07

def z86 : W := mkw 0x0040910229022869 0x000812204520450d 0x900098023802383a 0x9200130047004707

def z87 : W := mkw 0x29ba06d800000000 0x053740db00000000 0x0dff07fc00000004 0x01bfe0ff80000000

def z88 : W := mkw 0x7dfeffdfba142a89 0x0fbfdffbf7428551 0x0dfffffff81c3807 0x81bfffffff038700

def z89 : W := mkw 0x989d380007dbb000 0x3313a70000fb7600 0xc21f180007fff800 0x7843e30000ffff00

def z90 : W := mkw 0x0207284c984c9a0a 0x0040e50993099341 0x0c3ff8fff81c3807 0x8187ff1fff038700

def z91 : W := mkw 0x0040c10341034070 0x800818206820680e 0xd000e003c003c03b 0x1a001c0078007807

def z92 : W := mkw 0x0160c5a345a34570 0x802c18b468b468ae 0x35c007e3c70007fb 0x06b800fc78e000ff

def z93 : W := mkw 0x00000000d800481a 0x000000001b000903 0x10000003f800003b 0x820000007f000007

def z94 : W := mkw 0x860100240ffe2fe9 0x50c0200481ffc5fd 0xb200000007fe3ff8 0x7640000000ffc7ff

def z95 : W := mkw 0x99f8d00007932000 0x333f1a0000f26400 0xcbe0e00007e3c000 0x797c1c0000fc7800

def z96 : W := mkw 0xadba06d806900180 0x55b740db00d20030 0x2dff07fc070001c4 0x05bfe0ff80e00038

def z97 : W := mkw 0x79f8d7b365a34570 0x8f3f1af66cb468ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z98 : W := mkw 0x6000079320000000 0x0c0000f264000000 0x0000070000000000 0x000000e000000000

def z99 : W := mkw 0x012044a145a34570 0x8024089428b468ae 0xf22060e1c7e3c7f9 0x7e440c1c38fc78ff

def z100 : W := mkw 0xae9b027c027c0680 0x55d3604f804f80d0 0x0e3f00fc00fc0604 0x61c7e01f801f80c0

def z101 : W := mkw 0x012004a004a00500 0x00240094009400a0 0x002000e000e00000 0x2004001c001c0000

def z102 : W := mkw 0xadb8069406940380 0x55b700d280d28070 0x2fd0071c071c07c4 0x45fa00e380e380f8

def z103 : W := mkw 0x860100244efcdf9a 0x50c0200489df9bf3 0xf200000007fffff8 0x7e40000000ffffff

def z104 : W := mkw 0x02072868d868dc1a 0x0040e50d1b0d1b83 0xd02ff8e3f8e3f83b 0xba05ff1c7f1c7f07

def z105 : W := mkw 0x0040c10300000000 0x0008182060000000 0x0000e003c0000003 0x00001c0078000000

def z106 : W := mkw 0xae9b025c025c0280 0x55d3604b804b8050 0x001f001c001c0004 0x0003e00380038000

def z107 : W := mkw 0x060100244b7efefb 0x00c02004896fdfdf 0xf200000007fffff8 0x7e40000000ffffff

def z108 : W := mkw 0x1040d00001032000 0x22081a0000206400 0x0000000000000000 0x0000000000000000

def z109 : W := mkw 0x99bd780006d9b000 0x3337af0000db3600 0x403f780000fdf800 0x2807ef00001fbf00

def z110 : W := mkw 0x0203006800680400 0x0040600d000d0080 0x002f00e000e00000 0x2005e01c001c0000

def z111 : W := mkw 0x000000004800d81a 0x0000000009001b03 0xd00000000003f838 0x1a00000000007f07

def z112 : W := mkw 0x00d0900003122000 0x001a120000624400 0x8bd09800071e3800 0x517a130000e3c700

def z113 : W := mkw 0x04d093122b1228e9 0x009a12624562451d 0xb1c09f023f0239fa 0x963813e047e0473f

def z114 : W := mkw 0x0000000000000000 0x0000000000000000 0xca20e00000e3c000 0x79441c00001c7800

def z115 : W := mkw 0x7bffffdfb84c9a0a 0x0f7ffffbf7099341 0x0dfffffff81c3807 0x81bfffffff038700

def z116 : W := mkw 0x03276ceddceddf1a 0x8064ed9dbb9dbbe3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z117 : W := mkw 0xf9ffffdbb258b000 0x3f3ffffb764b1600 0x0dfffffff81c3807 0x81bfffffff038700

def z118 : W := mkw 0xaffbc7ff47ff47f0 0xd5ff78ffe8ffe8fe 0xffffe7ffc7ffc7ff 0x7ffffcfff8fff8ff

def z119 : W := mkw 0x7df8d7972b162ae9 0x0fbf1af2e562c55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z120 : W := mkw 0x02d7b86cdb7efe1a 0x005af70d9b6fdfc3 0xdffff8fffffffe3f 0xfbffff1fffffffc7

def z121 : W := mkw 0xab6bc5eb45eb4570 0xd56d78bd68bd68ae 0xffefe7e3c7e3c7fb 0x7ffdfcfc78fc78ff

def z122 : W := mkw 0x99fdf90207dbb060 0x333fbf2040fb760c 0xffffff0207fffffa 0x7fffffe040ffffff

def z123 : W := mkw 0x020100204068d412 0x00402004080d1a82 0x4000000000e1c000 0x28000000001c3800

def z124 : W := mkw 0x9a9f384c9a5cba0a 0x3353e709934b9741 0x001f181c381c3804 0x8003e30387038700

def z125 : W := mkw 0x06d2937efb366efb 0x00da526fdf66cddf 0xbfd09fffff1e3fff 0xd7fa13ffffe3c7ff

def z126 : W := mkw 0x1045f800014bb000 0x2208bf0000297600 0xca3ff80000fff800 0x7947ff00001fff00

def z127 : W := mkw 0x00d0931220000000 0x001a126244000000 0x0dd09f1e38000006 0x81ba13e3c7000000

def z128 : W := mkw 0x7dfeffdfbb162ae9 0x0fbfdffbf762c55d 0xbfffffffff1e3fff 0xd7ffffffffe3c7ff

def z129 : W := mkw 0x000005a340204570 0x800000b4680408ae 0x340007e3c00007fb 0x068000fc780000ff

def z130 : W := mkw 0x04d093162b162ae9 0x009a1262c562c55d 0x9010981e381e383e 0x92021303c703c707

def z131 : W := mkw 0x99bd380006d8b000 0x3337a70000db1600 0x0bff180007fc3800 0x617fe30000ff8700

def z132 : W := mkw 0x0006284890000000 0x0000c50912000000 0x001f181c38000004 0x8003e30387000000

def z133 : W := mkw 0xafbb06fcdefc4f9a 0x55f760df9bdf89f3 0x3fff07fffffc07ff 0xe7ffe0ffffff80ff

def z134 : W := mkw 0x0000000005830160 0x8000000000b0602c 0x20000000070001c0 0x0400000000e00038

def z135 : W := mkw 0x06973a7cfa7cfe9b 0x00d2e74f9f4f9fd3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z136 : W := mkw 0xafbb07ff46fc47f0 0xd5f760ffe8df88fe 0x3fff07ffc7fc07ff 0x67ffe0fff8ff80ff

def z137 : W := mkw 0x0164eda3dda3dd7a 0x802c9db47bb47baf 0xffe0ffe3ffe3fffb 0xfffc1ffc7ffc7fff

def z138 : W := mkw 0x64d297dfbb162ae9 0x0c9a52fbf762c55d 0xbfd09fffff1e3fff 0xd7fa13ffffe3c7ff

def z139 : W := mkw 0x600207dbb0000000 0x0c0040fb76000000 0x040007fff8000007 0x808000ffff000000

def z140 : W := mkw 0x8000000007932000 0x3000000000f26400 0x0000000007000000 0x0000000000e00000

def z141 : W := mkw 0x0000058300000000 0x000000b060000000 0x040007e3c0000003 0x008000fc78000000

def z142 : W := mkw 0x05f097b62fb62fe9 0x00be12f6c5f6c5fd 0xbff09ffe3ffe3ffe 0xf7fe13ffc7ffc7ff

def z143 : W := mkw 0xafbf2efcdefcdf9a 0x55f7e5df9bdf9bf3 0xffffffffffffffff 0xffffffffffffffff

def z144 : W := mkw 0x0006284890000000 0x0000c50912000000 0x002f60e1c0000001 0x0005ec1c38000000

def z145 : W := mkw 0x0400031628040ae9 0x00800062c500815d 0x3400071e380007fe 0x868000e3c70000ff

def z146 : W := mkw 0x2dfa97de2b162ae9 0x05bf52fbc562c55d 0xbfff9ffe3f1e3ffe 0xd7fff3ffc7e3c7ff

def z147 : W := mkw 0x0202004c98040a0a 0x0040400993008141 0x0000001c38000004 0x8000000387000000

def z148 : W := mkw 0x040007b768244ff9 0x808000f6ed0489ff 0x340007fff80007ff 0x868000ffff0000ff

def z149 : W := mkw 0xafbb06dc025c0280 0x55f760db804b8050 0x0dff07fc001c0004 0x01bfe0ff80038000

def z150 : W := mkw 0x0160c5a345a34570 0x802c18b468b468ae 0xf3c0070007e3c7f8 0x7e7800e000fc78ff

def z151 : W := mkw 0x0247b96ef96efe7b 0x0048f72ddf2ddfcf 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z152 : W := mkw 0x0203006cd86c4e1a 0x0040600d9b0d89c3 0x1e3f00fff8fc063f 0xe3c7e01fff1f80c7

def z153 : W := mkw 0x00d091022b122869 0x001a12204562450d 0x9bd098023f1e383a 0xd37a130047e3c707

def z154 : W := mkw 0x0040c10301030060 0x800818206020600c 0x0000000000000000 0x0000000000000000

def z155 : W := mkw 0x0120448100000000 0x0024089020000000 0x002060e1c0000001 0x00040c1c38000000

def z156 : W := mkw 0x9b2f6868d4e9d412 0x3365ed0d1a9d3a82 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z157 : W := mkw 0x2400069000000180 0x448000d200000030 0x20000700000001c0 0x040000e000000038

def z158 : W := mkw 0x5044f903b9022869 0x0a089f207720450d 0x9000f803f802383b 0x92001f007f004707

def z159 : W := mkw 0x272206fc04a40780 0x44e440df809480f0 0x2fe007fc07e007c4 0x65fc00ff80fc00f8

def z160 : W := mkw 0x5044f903b0000000 0x0a089f2076000000 0x0000f803f8000003 0x80001f007f000000

def z161 : W := mkw 0x020205efd8244f7a 0x804040bdfb0489ef 0x340007fff80007ff 0x868000ffff0000ff

def z162 : W := mkw 0x0202006cd8244e1a 0x0040400d9b0489c3 0x9e1098fff81e3e3f 0xd3c2131fff03c7c7

def z163 : W := mkw 0xaffb97fe2ffe2fe9 0x55ff72ffc5ffc5fd 0xbfff9ffe3ffe3ffe 0xf7fff3ffc7ffc7ff

def z164 : W := mkw 0x26d297fe2b362fe9 0x44da52ffc566c5fd 0xbfd09ffe3f1e3ffe 0xd7fa13ffc7e3c7ff

def z165 : W := mkw 0x99fdf8000258b000 0x333fbf00004b1600 0x09fff800001c3800 0x013fff0000038700

def z166 : W := mkw 0x04d09312231220e1 0x009a12624462441c 0x21c00700070001c0 0x043800e000e00038

def z167 : W := mkw 0x04d5bb162b5ebae9 0x009ab762c56bd75d 0xffffff1e3ffffffe 0xffffffe3c7ffffff

def z168 : W := mkw 0x89b8000006900000 0x1137000000d20000 0x01c0000007000000 0x0038000000e00000

def z169 : W := mkw 0x0207284c984c9a0a 0x0040e50993099341 0x001f181c381c3804 0x8003e30387038700

def z170 : W := mkw 0x06973a5cba5cba8b 0x00d2e74b974b9751 0x001f181c381c3804 0x8003e30387038700

def z171 : W := mkw 0x04d093162b162ae9 0x009a1262c562c55d 0xb3c00700071e3ff8 0x567800e000e3c7ff

def z172 : W := mkw 0x820100244ffffe1a 0x3040200489ffffc3 0xd200000007fffe38 0x7a40000000ffffc7

def z173 : W := mkw 0x9bfff86cdffffe1a 0x337fff0d9bffffc3 0xdffff8fffffffe3f 0xfbffff1fffffffc7

def z174 : W := mkw 0x992d680007dbb000 0x3325ad0000fb7600 0xc22f600007fff800 0x7845ec0000ffff00

def z175 : W := mkw 0x0160c00005830000 0x002c180000b06000 0xcbe0e00007e3c000 0x797c1c0000fc7800

def z176 : W := mkw 0x5164fd83b0000000 0x0a2c9fb076000000 0x0de0ffe3f8000003 0x81bc1ffc7f000000

def z177 : W := mkw 0x0002004800000000 0x0000400900000000 0x0c3f00fc00000004 0x0187e01f80000000

def z178 : W := mkw 0x0160c58305830000 0x002c18b060b06000 0xcfe0e7e3c7e3c003 0x79fc1cfc78fc7800

def z179 : W := mkw 0x7bfffffbf068d412 0x0f7fffff7e0d1a82 0x4dfffffff8e1c007 0xa9bfffffff1c3800

def z180 : W := mkw 0x99fff84897dbb000 0x333fff0912fb7600 0xcffff8fffffff807 0xf9ffff1fffffff00

def z181 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z182 : W := mkw 0x0000002000200400 0x0000000400040080 0x0e2000e000e00600 0x61c4001c001c00c0

def z183 : W := mkw 0x0040810609060a68 0x00081020c120c14d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z184 : W := mkw 0xae9b025c025c0280 0x55d3604b804b8050 0x2fdf071c071c07c4 0x45fbe0e380e380f8

def z185 : W := mkw 0x89b9000006d80000 0x1137200000db0000 0x0bff000007fc0000 0x617fe00000ff8000

def z186 : W := mkw 0x00d6bb5ab0000000 0x001ad76b56000000 0x0dfffffff8000007 0x81bfffffff000000

def z187 : W := mkw 0x99fcf8000793b000 0x333f9f0000f27600 0xc1c0f8000703f800 0x18381f0000e07f00

def z188 : W := mkw 0x04d093366b366ef9 0x009a1266cd66cddf 0xfff0ffffffffffff 0xfffe1fffffffffff

def z189 : W := mkw 0x04d093162b162ae9 0x009a1262c562c55d 0x35c0071e3f0007fe 0x86b800e3c7e000ff

def z190 : W := mkw 0x8161c5a347fbf570 0xb02c38b468ff7eae 0xffe0e7e3c7fffffb 0x7ffc1cfc78ffffff

def z191 : W := mkw 0x00d0931220000000 0x001a126244000000 0x01c0070000000000 0x003800e000000000

def z192 : W := mkw 0x0000002040204410 0x0000000408040882 0x140000e3c000063b 0x0280001c780000c7

def z193 : W := mkw 0x040000040b162ae9 0x008000008162c55d 0xb2000000071e3ff8 0x5640000000e3c7ff

def z194 : W := mkw 0xaf2b06fc04ec0780 0x55e560df809d80f0 0x242f07fc00e007c4 0x2485e0ff801c00f8

def z195 : W := mkw 0x0207286cddefdf7a 0x8040e50d9bbdfbef 0xfe3ff8ffffffffff 0xffc7ff1fffffffff

def z196 : W := mkw 0xfbfffffffffffe1a 0x3f7fffffffffffc3 0xdffffffffffffe3f 0xfbffffffffffffc7

def z197 : W := mkw 0x9bfff86c07ffb600 0x337fff0d80fff6c0 0xcffff8fc07fffe04 0x79ffff1f80ffffc0

def z198 : W := mkw 0x0207286cd86cde1a 0x0040e50d9b0d9bc3 0x141f18fff81c3e3f 0x8283e31fff0387c7

def z199 : W := mkw 0x7b2f6ce9d068d412 0x0f65ed9d3a0d1a82 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z200 : W := mkw 0x0202006c00240600 0x0040400d800480c0 0x040000fc00000604 0x0080001f800000c0

def z201 : W := mkw 0xf9feffdbb7932000 0x3f3fdffb76f26400 0x0dffffffff000007 0x81bfffffffe00000

def z202 : W := mkw 0x0207286c006c9600 0x0040e50d800d92c0 0xce3ff8fc00fffe04 0x79c7ff1f801fffc0

def z203 : W := mkw 0x0203006cd86cde1a 0x0040600d9b0d9bc3 0xd60000fff8fffe3f 0xfac0001fff1fffc7

def z204 : W := mkw 0x989d38000258b000 0x3313a700004b1600 0xca3ff80000fff800 0x7947ff00001fff00

def z205 : W := mkw 0x04d4bb16fb16fafb 0x009a9762df62df5f 0xffd0ff1fff1fffff 0xdffa1fe3ffe3ffff

def z206 : W := mkw 0x09b8000000000000 0x0137000000000000 0x09ff000000000000 0x013fe00000000000

def z207 : W := mkw 0x0362c5efdda74f7a 0x806c58bdfbb4e9ef 0xffe0e7ffffe3c7ff 0xfffc1cfffffc78ff

def z208 : W := mkw 0xb9fffed807dbb000 0x373fffdb00fb7600 0xcffffffc07fff804 0x79ffffff80ffff00

def z209 : W := mkw 0x99fdfd8307dbb000 0x333fbfb060fb7600 0xcfffffe3c7fff803 0x79fffffc78ffff00

def z210 : W := mkw 0x04d6bb5ebb162ae9 0x009ad76bd762c55d 0xbfffffffff1e3fff 0xd7ffffffffe3c7ff

def z211 : W := mkw 0x99f9d00007dbb000 0x333f3a0000fb7600 0xc3c0000007fff800 0x7878000000ffff00

def z212 : W := mkw 0x0560c7b76da74ff9 0x80ac18f6edb4e9ff 0xffe0e7ffffe3c7ff 0xfffc1cfffffc78ff

def z213 : W := mkw 0x19fdf80000489000 0x033fbf0000091200 0xcbfff80000fff800 0x797fff00001fff00

def z214 : W := mkw 0x796eedebd5a34570 0x8f2dddbd7ab468ae 0xffefe7e3c7e3c7fb 0x7ffdfcfc78fc78ff

def z215 : W := mkw 0x012004a044a04510 0x00240094089408a2 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z216 : W := mkw 0x292a04c800000000 0x0525409900000000 0x002f00e000000000 0x0005e01c00000000

def z217 : W := mkw 0x1bfff86cd86cde1a 0x037fff0d9b0d9bc3 0xdffff8fff8fffe3f 0xfbffff1fff1fffc7

def z218 : W := mkw 0x59fcf903b0000000 0x0b3f9f2076000000 0x09fff803f8000003 0x813fff007f000000

def z219 : W := mkw 0x29fac7db00000000 0x053f58fb60000000 0x0dffe7ffc0000007 0x01bffcfff8000000

def z220 : W := mkw 0x0207284890489002 0x0040e50912091200 0x000f000000000000 0x0001e00000000000

def z221 : W := mkw 0xbdfdfe9007dbb180 0x77bfbfd200fb7630 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z222 : W := mkw 0x8207286cdffffe1a 0x3040e50d9bffffc3 0xde3ff8fffffffe3f 0xfbc7ff1fffffffc7

def z223 : W := mkw 0x0160c58305830160 0x802c18b060b0602c 0xbfc08702070207fa 0x57f810e040e040ff

def z224 : W := mkw 0x0004280000000000 0x0000850000000000 0x083ff80000000000 0x0107ff0000000000

def z225 : W := mkw 0x19fcf80005830000 0x033f9f0000b06000 0xcbfff80007e3c000 0x797fff0000fc7800

def z226 : W := mkw 0x796efdcbb0000000 0x0f2ddfb976000000 0x002ff8e3f8000003 0x8005ff1c7f000000

def z227 : W := mkw 0x049012142a142a89 0x0092024285428551 0x2fd01f1c3f1c3fc4 0xc5fa03e387e387f8

def z228 : W := mkw 0x29b8069000000000 0x053700d200000000 0x01c0070000000000 0x003800e000000000

def z229 : W := mkw 0x00042800d800d81a 0x000085001b001b03 0xd000f803f803f83b 0x9a001f007f007f07

def z230 : W := mkw 0x0000010228000869 0x000000204500010d 0x100000023800003a 0x8200000047000007

def z231 : W := mkw 0x049012142a142a89 0x0092024285428551 0x9e10981e381e3e3e 0xd3c21303c703c7c7

def z232 : W := mkw 0x99f8d5a347b36570 0xb33f1ab468f66cae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z233 : W := mkw 0x99fdfca147fbf510 0xb33fbf9428ff7ea2 0xcbfff8e1c7fff801 0x797fff1c38ffff00

def z234 : W := mkw 0xfdfeffdbb6900180 0x5fbfdffb76d20030 0x2dffffffff0001c7 0x85bfffffffe00038

def z235 : W := mkw 0x0000002004a00500 0x00000004009400a0 0x2200000007e007c0 0x6440000000fc00f8

def z236 : W := mkw 0x00d0910203122060 0x001a12204062440c 0xbfd09f02071e3ffa 0x57fa13e040e3c7ff

def z237 : W := mkw 0xbffffffe2fffbfe9 0x77ffffffc5fff7fd 0xfffffffe3ffffffe 0xffffffffc7ffffff

def z238 : W := mkw 0xafbb06fc07ffb780 0x75f760df80fff6f0 0xefff07fc07ffffc4 0x7dffe0ff80fffff8

def z239 : W := mkw 0x39fefed800000000 0x073fdfdb00000000 0x0dfffffc00000004 0x01bfffff80000000

def z240 : W := mkw 0xbffbd6fc07ff2780 0x77ff7adf80ffe4f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z241 : W := mkw 0x79fcff93b0000000 0x0f3f9ff276000000 0x01c0ff03f8000003 0x80381fe07f000000

def z242 : W := mkw 0x79feffdbb9022869 0x0f3fdffb7720450d 0x9dfffffff802383f 0x93bfffffff004707

def z243 : W := mkw 0x10d4f8000313b000 0x221a9f0000627600 0xcbd0f800071ff800 0x597a1f0000e3ff00

def z244 : W := mkw 0xd9fdf903b7dbb000 0x3b3fbf2076fb7600 0xcbfff803fffff803 0xf97fff007fffff00

def z245 : W := mkw 0xae9b027c06fc0780 0x55d3604f80df80f0 0x221f001c07fc07c4 0x6443e00380ff80f8

def z246 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0x41ef600007e1c000 0x283dec0000fc3800

def z247 : W := mkw 0x049003162a140ae9 0x00920062c542815d 0x3fd0071e3f1c07fe 0xc7fa00e3c7e380ff

def z248 : W := mkw 0x99f8d00007932000 0x333f1a0000f26400 0x8bd09800071e3800 0x517a130000e3c700

def z249 : W := mkw 0x0602037ef8244efb 0x00c0406fdf0489df 0x340007fff80007ff 0x868000ffff0000ff

def z250 : W := mkw 0x7dfeffdbb31220e1 0x0fbfdffb7662441c 0x2dffffffff0001c7 0x85bfffffffe00038

def z251 : W := mkw 0x06072b7ef86cdefb 0x00c0e56fdf0d9bdf 0xfe3ffffff8ffffff 0xffc7ffffff1fffff

def z252 : W := mkw 0x04d0931628040ae9 0x009a1262c500815d 0x3dd09f1e380007fe 0x87ba13e3c70000ff

def z253 : W := mkw 0x04d0931622140280 0x009a1262c4428050 0x2fd09f1e3f1c07c6 0xc5fa13e3c7e380f8

def z254 : W := mkw 0x0203006c406c4610 0x0040600d880d88c2 0xde3fe0ffc0ffc63f 0x7bc7fc1ff81ff8c7

def z255 : W := mkw 0x79feffdfb8040a08 0x0f3fdffbf7008141 0x9ffffffff81e3e3f 0xd3ffffffff03c7c7

def z256 : W := mkw 0x00042820d820dc1a 0x000085041b041b83 0xde20f8e3f8e3fe3b 0xfbc41f1c7f1c7fc7

def z257 : W := mkw 0xafffbffefffefffb 0x55fff7ffdfffdfff 0xffffffffffffffff 0xffffffffffffffff

def z258 : W := mkw 0x0040910221022061 0x000812204420440c 0x0000000000000000 0x0000000000000000

def z259 : W := mkw 0xadb9069006d80180 0x55b720d200db0030 0x2bff070007fc01c0 0x657fe0e000ff8038

def z260 : W := mkw 0x2dba06dc02140280 0x05b740db80428050 0x2fff07fc071c07c4 0x45ffe0ff80e380f8

def z261 : W := mkw 0x004085a341224570 0x800810b4682448ae 0xbfc087e3c70207fb 0x57f810fc78e040ff

def z262 : W := mkw 0x0000000000000000 0x0000000000000000 0x0c10981e38000006 0x81821303c7000000

def z263 : W := mkw 0x0693027c027c0680 0x00d2604f804f80d0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z264 : W := mkw 0x79feffdbb103b000 0x2f3fdffb76207600 0xcdfffffff803f807 0x99bfffffff007f00

def z265 : W := mkw 0x79fefcc990000000 0x0f3fdf9932000000 0x09fff8e1c0000001 0x013fff1c38000000

def z266 : W := mkw 0x89f9c00007db0000 0x113f380000fb6000 0xcbffe00007ffc000 0x797ffc0000fff800

def z267 : W := mkw 0xab2f2ce8d4e8d512 0x5565e59d1a9d1aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z268 : W := mkw 0xbbfffce807fbb500 0x777fff9d00ff76a0 0xcbfff8e007fff800 0x797fff1c00ffff00

def z269 : W := mkw 0x0120448104810100 0x8024089020902020 0x0000000000000000 0x0000000000000000

def z270 : W := mkw 0x5040d10320000000 0x0a081a2064000000 0x0000000000000000 0x0000000000000000

def z271 : W := mkw 0x840100040fdfbae9 0x3080200081fbf75d 0xf200000007fffff8 0x7e40000000ffffff

def z272 : W := mkw 0x9045f80007dbb000 0x3208bf0000fb7600 0xc200f80007fff800 0x78401f0000ffff00

def z273 : W := mkw 0xfb2f6ce994e80500 0x5f65ed9d329d00a0 0x002f60e1c0e00001 0x2005ec1c381c0000

def z274 : W := mkw 0x2762c7ff45a747f0 0xc4ec58ffe8b4e8fe 0xffe0e7ffc7e3c7ff 0x7ffc1cfff8fc78ff

def z275 : W := mkw 0x189c380000000000 0x0313870000000000 0x001f180000000000 0x0003e30000000000

def z276 : W := mkw 0x992d680004c99000 0x3325ad0000993200 0xca3ff80000fff800 0x7947ff00001fff00

def z277 : W := mkw 0x0166edebd5a34570 0x802cddbd7ab468ae 0xffffffffffe3c7ff 0xfffffffffffc78ff

def z278 : W := mkw 0x0006284c98040a08 0x0000c50993008141 0x9e3ff8fff81e3e3f 0xd3c7ff1fff03c7c7

def z279 : W := mkw 0xf9f8d79327932000 0x3f3f1af264f26400 0x01c0070007000000 0x003800e000e00000

def z280 : W := mkw 0x620207fff8244e1a 0x0c4040ffff0489c3 0x140007fff800063f 0x828000ffff0000c7

def z281 : W := mkw 0x000000000103b000 0x2000000000207600 0xc00000000003f800 0x1800000000007f00

def z282 : W := mkw 0x020100244defdf7a 0x8040200489bdfbef 0xf200000007fffff8 0x7e40000000ffffff

def z283 : W := mkw 0x8601002407ffb780 0x70c0200480fff6f0 0xe200000007ffffc0 0x7c40000000fffff8

def z284 : W := mkw 0xaffbc6fc07ff0780 0x55ff78df80ffe0f0 0xefffe7fc07ffc7c4 0x7dfffcff80fff8f8

def z285 : W := mkw 0x0002004890000000 0x0000400912000000 0x040000fff8000007 0x8080001fff000000

def z286 : W := mkw 0x0207286cd86cde1a 0x0040e50d9b0d9bc3 0xd22f60e1c0fffe39 0x7a45ec1c381fffc7

def z287 : W := mkw 0x0040c12345a34570 0x8008182468b468ae 0xf200e003c7e3c7fb 0x7e401c0078fc78ff

def z288 : W := mkw 0xbe9f3a5c025cb280 0x77d3e74b804b9650 0x001f181c001c3804 0x0003e30380038700

def z289 : W := mkw 0xffbf3efcb6fc0780 0x5ff7e7df96df80f0 0x2fff1ffc3ffc07c4 0xe5ffe3ff87ff80f8

def z290 : W := mkw 0x02020068d0204412 0x0040400d1a040882 0x000000e1c0000001 0x0000001c38000000

def z291 : W := mkw 0x0000002040204570 0x80000004080408ae 0x30000000000007f8 0x06000000000000ff

def z292 : W := mkw 0x8005280007dbb000 0x3000a50000fb7600 0xca3ff80007fff800 0x7947ff0000ffff00

def z293 : W := mkw 0x9df8d3162f972ae9 0x33bf1a62c5f2e55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z294 : W := mkw 0x269206fc02340780 0x44d240df804680f0 0x2fd007fc071c07c4 0x45fa00ff80e380f8

def z295 : W := mkw 0x0040800001020000 0x0008100000204000 0x8bc0800007020000 0x5178100000e04000

def z296 : W := mkw 0xaf2b04ec06fc0780 0x55e5609d80df80f0 0x222f00e007fc07c0 0x6445e01c00ff80f8

def z297 : W := mkw 0xfbfffffbb4e80500 0x5f7fffff769d00a0 0x0dfffffff8e00007 0xa1bfffffff1c0000

def z298 : W := mkw 0x79fefffbf0204410 0x0f3fdfff7e040882 0xdffffffff8e3c63f 0xfbffffffff1c78c7

def z299 : W := mkw 0x0090000002100000 0x0012000000420000 0x0bd00000071c0000 0x417a000000e38000

def z300 : W := mkw 0x79be6ed990000000 0x0f37cddb32000000 0x0dff67fdc0000005 0x01bfecffb8000000

def z301 : W := mkw 0x0044e903d903d87a 0x80089d207b207b0f 0xd000f803f803f83b 0x9a001f007f007f07

def z302 : W := mkw 0x000005a345a34570 0x800000b468b468ae 0xf60007e3c7e3c7fb 0x7ec000fc78fc78ff

def z303 : W := mkw 0x0000000000000000 0x0000000000000000 0x9e0080020002063a 0x53c01000400040c7

def z304 : W := mkw 0x000004a140204510 0x80000094280408a2 0x000000e1c0000001 0x0000001c38000000

def z305 : W := mkw 0xafbb06fc0efc0f88 0x55f760df81df81f1 0xbfff9ffe3ffe3ffe 0xf7fff3ffc7ffc7ff

def z306 : W := mkw 0x0440831629060ae9 0x00881062c520c15d 0xbfc0871e3f0207fe 0xd7f810e3c7e040ff

def z307 : W := mkw 0x0040810201020060 0x000810204020400c 0x21c00700070001c0 0x043800e000e00038

def z308 : W := mkw 0x99f9d00007db2000 0x333f3a0000fb6400 0x0bff000007fc0000 0x617fe00000ff8000

def z309 : W := mkw 0x8db9021406dc0280 0x11b7204280db8050 0x2fff071c07fc07c4 0x65ffe0e380ff80f8

def z310 : W := mkw 0x0600002400240780 0x40c00004800480f0 0x20000000000007c0 0x04000000000000f8

def z311 : W := mkw 0x0160c5a340204570 0x802c18b4680408ae 0x3de0e7e3c00007fb 0x07bc1cfc780000ff

def z312 : W := mkw 0x05f0d7972f972be9 0x80be1af2e5f2e57d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z313 : W := mkw 0xaffb97fe26fc0780 0x55ff72ffc4df80f0 0x2fff9ffe3ffc07c6 0xe5fff3ffc7ff80f8

def z314 : W := mkw 0x0160c02045a34570 0x802c180408b468ae 0xfbe0e00007e3c7f8 0x7f7c1c0000fc78ff

def z315 : W := mkw 0x600207fbf0204570 0x8c0040ff7e0408ae 0x340007fff80007ff 0x868000ffff0000ff

def z316 : W := mkw 0x6162c7dbb0000000 0x0c2c58fb76000000 0x0de0e7fff8000007 0x81bc1cffff000000

def z317 : W := mkw 0x0000010200000060 0x000000204000000c 0x34000702000007fa 0x068000e0400000ff

def z318 : W := mkw 0x0000000408040a08 0x0000000081008141 0x1400001e3800063e 0x82800003c70000c7

def z319 : W := mkw 0x00d0931628040a08 0x001a1262c5008141 0x9fd09f1e381e3e3e 0xd3fa13e3c703c7c7

def z320 : W := mkw 0x79ffffdbb0489000 0x0f3ffffb76091200 0xcffffffff8fff807 0xf9ffffffff1fff00

def z321 : W := mkw 0x29be2ed890000000 0x0537c5db12000000 0x0dfffffff8000007 0x81bfffffff000000

def z322 : W := mkw 0x0040910220000000 0x0008122044000000 0x0000980238000002 0x8000130047000000

def z323 : W := mkw 0x04d093162b162ae9 0x009a1262c562c55d 0x21d01f1c3f1c39c4 0x843a03e387e38738

def z324 : W := mkw 0x1044f9034103f070 0xa2089f2068207e0e 0xd000f803c003f83b 0x1a001f0078007f07

def z325 : W := mkw 0x792e6cc990000000 0x0f25cd9932000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z326 : W := mkw 0x99fdfb1227dbb000 0x333fbf6244fb7600 0xcfffff1e3ffff806 0xf9ffffe3c7ffff00

def z327 : W := mkw 0xffbf6efd96fc0780 0x5ff7eddfb2df80f0 0x2fff67fdc7fc07c5 0x65ffecffb8ff80f8

def z328 : W := mkw 0xafffefffdfffdffa 0xd5fffdfffbfffbff 0xffffffffffffffff 0xffffffffffffffff

def z329 : W := mkw 0x05f0d7972b162ae9 0x00be1af2e562c55d 0xbff0ffffff1e3fff 0xd7fe1fffffe3c7ff

def z330 : W := mkw 0x0160c4a145a34510 0x802c189428b468a2 0xcbe0e0e1c7e3c001 0x797c1c1c38fc7800

def z331 : W := mkw 0x86010004025c0280 0x50c02000804b8050 0x00000000001c0000 0x0000000000038000

def z332 : W := mkw 0x04000312200000e1 0x008000624400001c 0x20000700000001c0 0x040000e000000038

def z333 : W := mkw 0x0004280090000000 0x0000850012000000 0x0000f803f8000003 0x80001f007f000000

def z334 : W := mkw 0x012004a045a34570 0x8024009408b468ae 0xffe007e007e3c7f8 0x7ffc00fc00fc78ff

def z335 : W := mkw 0x0000000005830000 0x0000000000b06000 0xc200000007e3c000 0x7840000000fc7800

def z336 : W := mkw 0x02010024486cde1a 0x00402004890d9bc3 0xde20e0e3c0fffe3b 0x7bc41c1c781fffc7

def z337 : W := mkw 0xafbb025c06dc0280 0x55f7604b80db8050 0x0bff001c07fc0004 0x617fe00380ff8000

def z338 : W := mkw 0x012044a144a14510 0x80240894289428a2 0xde20e0e3c0e3c63b 0x7bc41c1c781c78c7

def z339 : W := mkw 0x0040810200000000 0x0008102040000000 0x0dc0870200000002 0x01b810e040000000

def z340 : W := mkw 0x99fcf80007932000 0x333f9f0000f26400 0x09fff80007000000 0x013fff0000e00000

def z341 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x01df1f1c38000004 0x803be3e387000000

def z342 : W := mkw 0x100438000000b000 0x2200870000001600 0x0000180000003800 0x0000030000000700

def z343 : W := mkw 0x0160c5a345a34570 0x802c18b468b468ae 0x61e067e1c7e1c1c1 0x2c3c0cfc38fc3838

def z344 : W := mkw 0x0000000400040200 0x0000000080008040 0x0e10001c001c0604 0x41c20003800380c0

def z345 : W := mkw 0x9928400004810000 0x3325080000902000 0x0000000000000000 0x0000000000000000

def z346 : W := mkw 0x0160c10205830060 0x002c182040b0600c 0xffe0e70207e3c7fa 0x7ffc1ce040fc78ff

def z347 : W := mkw 0x0160c00000000000 0x002c180000000000 0x09e0e00000000000 0x013c1c0000000000

def z348 : W := mkw 0x000528204068d410 0x0000a504080d1a82 0xde3ff8e3c0fffe3b 0x7bc7ff1c781fffc7

def z349 : W := mkw 0x992d6ca144e9d510 0xb325ad94289d3aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z350 : W := mkw 0xaffbc7ff06fc0780 0x55ff78ffe0df80f0 0x2fffe7ffc7fc07c7 0x65fffcfff8ff80f8

def z351 : W := mkw 0x99fdf80004c99000 0x333fbf0000993200 0x49fff80000e1c000 0x293fff00001c3800

def z352 : W := mkw 0x40000103b0000000 0x0800002076000000 0x00000003f8000003 0x800000007f000000

def z353 : W := mkw 0x79f8d79320000000 0x0f3f1af264000000 0x0de0e7e3c0000003 0x01bc1cfc78000000

def z354 : W := mkw 0x012045a344a14570 0x802408b4689428ae 0x742067e3c0e1c7fb 0x2e840cfc781c38ff

def z355 : W := mkw 0xfffffffff7ff47f0 0xdffffffffeffe8fe 0xffffffffffffc7ff 0xfffffffffffff8ff

def z356 : W := mkw 0x03276ce9d4e9d512 0x8064ed9d3a9d3aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z357 : W := mkw 0x0361c5a74defdf7a 0x806c38b4e9bdfbef 0xffe0e7e3c7fffffb 0x7ffc1cfc78ffffff

def z358 : W := mkw 0x02d7bb7ef86cde1a 0x005af76fdf0d9bc3 0xdffffffff8fffe3f 0xfbffffffff1fffc7

def z359 : W := mkw 0x7dfeffffffb76ff9 0x8fbfdffffff6edff 0xffffffffffffffff 0xffffffffffffffff

def z360 : W := mkw 0x9dfdfb1227dbb0e1 0x33bfbf6244fb761c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z361 : W := mkw 0x07f7fffffffffffb 0x80feffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z362 : W := mkw 0x04d093366fb76ff9 0x809a1266cdf6edff 0xffd09f1e3ffffffe 0xfffa13e3c7ffffff

def z363 : W := mkw 0x8929000004c80000 0x1125200000990000 0x002f000000e00000 0x2005e000001c0000

def z364 : W := mkw 0xafbb46fd46fd4790 0xd5f768dfa8dfa8f2 0x6fff67fdc7fdc7c5 0x6dffecffb8ffb8f8

def z365 : W := mkw 0x0120048000000000 0x0024009000000000 0x0de007e000000000 0x01bc00fc00000000

def z366 : W := mkw 0xaedb935e2b5e2ae9 0x55db726bc56bc55d 0xbfdf9f1e3f1e3ffe 0xd7fbf3e3c7e3c7ff

def z367 : W := mkw 0x7bffffffb06c0600 0x0f7ffffff60d80c0 0x0ffffffff8fc0607 0xe1ffffffff1f80c0

def z368 : W := mkw 0x792e6ce9d4a14510 0x8f25cd9d3a9428a2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z369 : W := mkw 0x50043800b0000000 0x0a00870016000000 0x0000180038000000 0x8000030007000000

def z370 : W := mkw 0xfdffffdfbfdfbae9 0x3fbffffbf7fbf75d 0xffffffffffffffff 0xffffffffffffffff

def z371 : W := mkw 0x012005a344a04570 0x802400b4689408ae 0x3fe007e3c7e007fb 0x67fc00fc78fc00ff

def z372 : W := mkw 0x99f8d58307932160 0xb33f1ab060f2642c 0x21c00700070001c0 0x043800e000e00038

def z373 : W := mkw 0x0400000408040ae9 0x008000008100815d 0x30000000000007f8 0x06000000000000ff

def z374 : W := mkw 0x0400000402140280 0x0080000080428050 0x22000000071c07c0 0x4440000000e380f8

def z375 : W := mkw 0x049002140b162ae9 0x009200428162c55d 0xbfd0071c071e3ffc 0x57fa00e380e3c7ff

def z376 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0x01df1800071c3800 0x003be30000e38700

def z377 : W := mkw 0xafbf2efc06fc9780 0x55f7e5df80df92f0 0xeffffffc07ffffc4 0x7dffffff80fffff8

def z378 : W := mkw 0x8607286cdefcdf9a 0x50c0e50d9bdf9bf3 0xfe3ff8ffffffffff 0xffc7ff1fffffffff

def z379 : W := mkw 0x000428009800980a 0x0000850013001301 0x0000180038003800 0x8000030007000700

def z380 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0x003f00fc00fc0004 0x2007e01f801f8000

def z381 : W := mkw 0x78debb5ab0000000 0x0f1bd76b56000000 0x0ddf9f1e38000006 0x81bbf3e3c7000000

def z382 : W := mkw 0x872104a406fc0780 0x50e4209480df80f0 0x2fe007e007fc07c0 0x65fc00fc00ff80f8

def z383 : W := mkw 0x0040812241224470 0x000810244824488e 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z384 : W := mkw 0x19f8d00000000000 0x033f1a0000000000 0x01c0000000000000 0x0038000000000000

def z385 : W := mkw 0x0000000009022869 0x000000000120450d 0x9000000000023838 0x1200000000004707

def z386 : W := mkw 0x19fcfb1220000000 0x033f9f6244000000 0x0dffff1e38000006 0x81bfffe3c7000000

def z387 : W := mkw 0xbffffefc06fc0780 0x57ffffdf80df80f0 0x2ffffffc07fc07c4 0x65ffffff80ff80f8

def z388 : W := mkw 0x89f9c5a347fb4570 0x913f38b468ff68ae 0xffffe7e3c7ffc7fb 0x7ffffcfc78fff8ff

def z389 : W := mkw 0x04d0921403162280 0x009a12428062c450 0xafd09f1c071e3fc4 0x55fa13e380e3c7f8

def z390 : W := mkw 0x69ba07dbb0000000 0x0d3740fb76000000 0x0dff07fff8000007 0x81bfe0ffff000000

def z391 : W := mkw 0x79fefa58b0000000 0x0f3fdf4b16000000 0x09fff81c38000004 0x813fff0387000000

def z392 : W := mkw 0x05f0c7b747b747f0 0x80be18f6e8f6e8fe 0xfff0e7ffc7ffc7ff 0x7ffe1cfff8fff8ff

def z393 : W := mkw 0x0166edcb90000000 0x002cddb972000000 0x0dfffffff8000007 0x81bfffffff000000

def z394 : W := mkw 0x5044f903f800d81a 0x0a089f207f001b03 0xd000f803f803f83b 0x9a001f007f007f07

def z395 : W := mkw 0x0040910629062a69 0x00081220c520c54d 0x9e10981e381e3e3e 0xd3c21303c703c7c7

def z396 : W := mkw 0x996df80005cbb000 0x332dbf0000b97600 0xc02ff80000e3f800 0x3805ff00001c7f00

def z397 : W := mkw 0x7046ffdbb0000000 0x0e08dffb76000000 0x0400fffff8000007 0x80801fffff000000

def z398 : W := mkw 0x0000000041034070 0x800000000820680e 0xd00000000003c038 0x1a00000000007807

def z399 : W := mkw 0x0203004c004c0200 0x0040600980098040 0x001f001c001c0004 0x0003e00380038000

def z400 : W := mkw 0x79feffdbb1020060 0x0f3fdffb7620400c 0xbfffffffff0207ff 0xd7ffffffffe040ff

def z401 : W := mkw 0x0120400004810000 0x0024080000902000 0x4020600000e1c000 0x28040c00001c3800

def z402 : W := mkw 0x996de80005cb9000 0x332dbd0000b97200 0xcbefe00007e3c000 0x797dfc0000fc7800

def z403 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x01ef67e1c0000001 0x003decfc38000000

def z404 : W := mkw 0x040000040b162ae9 0x008000008162c55d 0xbe10981e3f1e3ffe 0xd7c21303c7e3c7ff

def z405 : W := mkw 0x79feffdbb5830160 0x8f3fdffb76b0602c 0x2dffffffff0001c7 0x85bfffffffe00038

def z406 : W := mkw 0x9dfdffb76ffffff9 0xb3bfbff6edffffff 0xffffffffffffffff 0xffffffffffffffff

def z407 : W := mkw 0x99fdf80006d80000 0x133fbf0000db0000 0x0bfff80007fc0000 0x617fff0000ff8000

def z408 : W := mkw 0x04d08316031602e0 0x009a1062c062c05c 0xbfd0871e071e07fe 0x57fa10e3c0e3c0ff

def z409 : W := mkw 0x14d4fb162b17bae9 0x229a9f62c562f75d 0xffd0ff1e3f1ffffe 0xdffa1fe3c7e3ffff

def z410 : W := mkw 0x9cddbb162b5ebae9 0x339bb762c56bd75d 0xbfdf9f1e3f1e3ffe 0xd7fbf3e3c7e3c7ff

def z411 : W := mkw 0xfffffffffefcdf9a 0x5fffffffffdf9bf3 0xffffffffffffffff 0xffffffffffffffff

def z412 : W := mkw 0x8201002004e80500 0x50402004009d00a0 0x0000000000e00000 0x20000000001c0000

def z413 : W := mkw 0xf9fffcc997dbb000 0x3f3fff9932fb7600 0xcbfff8e1c7fff801 0x797fff1c38ffff00

def z414 : W := mkw 0x600204c990000000 0x0c00409932000000 0x000000e1c0000001 0x0000001c38000000

def z415 : W := mkw 0x9b2f686cdcedde1a 0x3365ed0d9b9dbbc3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z416 : W := mkw 0x8fb9002406fc0780 0x51f7200480df80f0 0x2bff000007fc07c0 0x657fe00000ff80f8

def z417 : W := mkw 0x99fdf8040fdfba08 0x333fbf0081fbf741 0xdffff81e3ffffe3e 0xfbffff03c7ffffc7

def z418 : W := mkw 0xab2b04e804e80500 0x5565609d009d00a0 0x2fef07e007e007c0 0x65fde0fc00fc00f8

def z419 : W := mkw 0x99fdfca007fbb500 0x333fbf9400ff76a0 0xefffffe007ffffc0 0x7dfffffc00fffff8

def z420 : W := mkw 0x02010004084c9a0a 0x0040200081099341 0x00000000001c3800 0x0000000000038700

def z421 : W := mkw 0x02010024006c0600 0x00402004800d80c0 0x0200000000fc0600 0x60400000001f80c0

def z422 : W := mkw 0x0400021400040280 0x0080004280008050 0x2400071c000007c4 0x048000e3800000f8

def z423 : W := mkw 0x0160c58341034070 0x802c18b06820680e 0xdde0e7e3c003c03b 0x1bbc1cfc78007807

def z424 : W := mkw 0x01f0d79320000000 0x003e1af264000000 0x0df0fffff8000007 0x81be1fffff000000

def z425 : W := mkw 0x0367e86cddefde1a 0x006cfd0d9bbdfbc3 0xdffff8fffffffe3f 0xfbffff1fffffffc7

def z426 : W := mkw 0x0044b902f902f87b 0x000897205f205f0f 0xd000f803f803f83b 0x9a001f007f007f07

def z427 : W := mkw 0x289a025800000000 0x0513404b00000000 0x001f001c00000004 0x0003e00380000000

def z428 : W := mkw 0xadf89792279221e1 0x55bf12f244f2443c 0x21c00700070001c0 0x043800e000e00038

def z429 : W := mkw 0x0203006c486cde1a 0x0040600d890d9bc3 0xde3f00fc00fffe3c 0x7bc7e01f801fffc7

def z430 : W := mkw 0x00062868d0204410 0x0000c50d1a040882 0xde3ff8fff8e3c63f 0xfbc7ff1fff1c78c7

def z431 : W := mkw 0x02072defd86cdf7a 0x8040e5bdfb0d9bef 0xfe3ffffff8ffffff 0xffc7ffffff1fffff

def z432 : W := mkw 0x19fcf80003122000 0x033f9f0000624400 0x8bfff800071e3800 0x517fff0000e3c700

def z433 : W := mkw 0x220204e800200500 0x4440409d000400a0 0x000000e000000000 0x0000001c00000000

def z434 : W := mkw 0x0000002040204410 0x0000000408040882 0x402060e1c0e1c001 0x28040c1c381c3800

def z435 : W := mkw 0x0400021428040a89 0x0080004285008151 0x0000001c38000004 0x8000000387000000

def z436 : W := mkw 0x0000010340004070 0x800000206800080e 0x10000003c000003b 0x0200000078000007

def z437 : W := mkw 0x7ffffffffb7efefb 0x0fffffffff6fdfdf 0xffffffffffffffff 0xffffffffffffffff

def z438 : W := mkw 0x00d090040b162a08 0x001a12008162c541 0x9fd0981e3f1e3e3e 0xd3fa1303c7e3c7c7

def z439 : W := mkw 0x0120048004800100 0x0024009000900020 0x21c00700070001c0 0x043800e000e00038

def z440 : W := mkw 0x78defb5bb0000000 0x0f1bdf6b76000000 0x001ff81ff8000007 0x8003ff03ff000000

def z441 : W := mkw 0xffffffdfb25c0280 0x5ffffffbf64b8050 0x0dfffffff81c0007 0x81bfffffff038000

def z442 : W := mkw 0x9bfff868d7fbf412 0x337fff0d1aff7e82 0xcbfff8e1c7fff801 0x797fff1c38ffff00

def z443 : W := mkw 0x0007284890489000 0x0000e50912091200 0xce3ff8fff8fff807 0xf9c7ff1fff1fff00

def z444 : W := mkw 0x0000000008000808 0x0000000001000101 0x900098023802383a 0x9200130047004707

def z445 : W := mkw 0x8603006c06fc0780 0x50c0600d80df80f0 0x2e3f00fc07fc07c4 0x65c7e01f80ff80f8

def z446 : W := mkw 0x79feffdbb3122000 0x0f3fdffb76624400 0x8fffffffff1e3807 0xd1ffffffffe3c700

def z447 : W := mkw 0x796eedcb90000000 0x0f2dddb972000000 0x0defe7e3c0000003 0x01bdfcfc78000000

def z448 : W := mkw 0xafbb16fc2efc2f89 0x55f762df85df85f1 0x2fff1ffc3ffc3fc4 0xe5ffe3ff87ff87f8

def z449 : W := mkw 0x9dfdf8040fdfbae9 0x33bfbf0081fbf75d 0xfbfff80007fffff8 0x7f7fff0000ffffff

def z450 : W := mkw 0x0367edebd5ebd572 0x806cfdbd7abd7aae 0xffefe7e3c7e3c7fb 0x7ffdfcfc78fc78ff

def z451 : W := mkw 0x792e6fdbb0000000 0x0f25cdfb76000000 0x042f67fff8000007 0x8085ecffff000000

def z452 : W := mkw 0x0160c10345834070 0x802c182068b0680e 0xdbe0e003c7e3c03b 0x7b7c1c0078fc7807

def z453 : W := mkw 0x0367edefd86cde1a 0x006cfdbdfb0d9bc3 0xdffffffff8fffe3f 0xfbffffffff1fffc7

def z454 : W := mkw 0x19fcf8000103b000 0x233f9f0000207600 0xc9fff8000003f800 0x193fff0000007f00

def z455 : W := mkw 0x99fdf800dfdbf81a 0x333fbf001bfb7f03 0xdbfff803fffff83b 0xfb7fff007fffff07

def z456 : W := mkw 0x7dfeffdfb2140280 0x0fbfdffbf6428050 0x2fffffffff1c07c7 0xc5ffffffffe380f8

def z457 : W := mkw 0x89f9900007da2000 0x113f320000fb4400 0x8bff980007fe3800 0x717ff30000ffc700

def z458 : W := mkw 0xab2b44e944e94510 0xd565689d289d28a2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z459 : W := mkw 0x0000000408040a08 0x0000000081008141 0x92000000001e3e38 0x524000000003c7c7

def z460 : W := mkw 0xaa0b004800480000 0x5541600900090000 0x000f000000000000 0x0001e00000000000

def z461 : W := mkw 0x0000000000000000 0x0000000000000000 0x8a109800001e3800 0x514213000003c700

def z462 : W := mkw 0xafb906b406fc0780 0x55f720d680df80f0 0x23c0070007fc07c0 0x647800e000ff80f8

def z463 : W := mkw 0x1004680000019000 0x22008d0000003200 0x400060000001c000 0x08000c0000003800

def z464 : W := mkw 0xf89f3a58b258b000 0x3f13e74b164b1600 0x001f181c381c3804 0x8003e30387038700

def z465 : W := mkw 0x02052824d86cde1a 0x0040a5049b0d9bc3 0xd200f803f8fffe3b 0xfa401f007f1fffc7

def z466 : W := mkw 0x89b9000007dbb000 0x3137200000fb7600 0xcbff000007fff800 0x797fe00000ffff00

def z467 : W := mkw 0x032304ec04ec0700 0x0064609d809d80e0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z468 : W := mkw 0x0005280000489000 0x0000a50000091200 0x001f1800001c3800 0x0003e30000038700

def z469 : W := mkw 0x19fef84890000000 0x033fdf0912000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z470 : W := mkw 0x0040900001022000 0x0008120000204400 0x8000980000023800 0x1000130000004700

def z471 : W := mkw 0x0090100002102000 0x0012020000420400 0x00101800001c3800 0x0002030000038700

def z472 : W := mkw 0x99fdf82047fbf570 0xb33fbf0408ff7eae 0xfbfff80007fffff8 0x7f7fff0000ffffff

def z473 : W := mkw 0x0160c58345834170 0x802c18b068b0682e 0xf1c0e703c703c1fb 0x1e381ce078e0783f

def z474 : W := mkw 0xadf897962f962be9 0x55bf12f2c5f2c57d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z475 : W := mkw 0xfdf8d79326900180 0x5fbf1af264d20030 0x21c00700070001c0 0x043800e000e00038

def z476 : W := mkw 0x00d5b800035ab000 0x001ab700006b5600 0xcbfff80007fff800 0x797fff0000ffff00

def z477 : W := mkw 0xafbb06fc0ffe2fe9 0x55f760df81ffc5fd 0xbfff07fc07fe3ffc 0x77ffe0ff80ffc7ff

def z478 : W := mkw 0x5046f94bb0000000 0x0a08df2976000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z479 : W := mkw 0x0000000000000000 0x0000000000000000 0x2fc00700070007c0 0x45f800e000e000f8

def z480 : W := mkw 0x00d0900000000000 0x001a120000000000 0x09d0980000000000 0x013a130000000000

def z481 : W := mkw 0x79be7ed9b0000000 0x0f37cfdb36000000 0x003f78fdf8000005 0x8007ef1fbf000000

def z482 : W := mkw 0x8400000006900180 0x5080000000d20030 0x20000000070001c0 0x0400000000e00038

def z483 : W := mkw 0x00042800d000d012 0x000085001a001a02 0x40006001c001c001 0x08000c0038003800

def z484 : W := mkw 0xadf8c7b347b345f0 0xd5bf18f668f668be 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z485 : W := mkw 0x04d09312231220e1 0x009a12624462441c 0xabd09f00071e39c0 0x557a13e000e3c738

def z486 : W := mkw 0xafbf2efc96fc0780 0x55f7e5df92df80f0 0x2ffffffffffc07c7 0xe5ffffffffff80f8

def z487 : W := mkw 0x0040812245a34570 0x8008102448b468ae 0xffc0870207e3c7fa 0x7ff810e040fc78ff

def z488 : W := mkw 0x1247f86cd96ffe1a 0x2248ff0d9b2dffc3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z489 : W := mkw 0x0160c5a74da74f78 0x802c18b4e9b4e9ef 0xfff0ffffffffffff 0xfffe1fffffffffff

def z490 : W := mkw 0x79f8d79320000000 0x0f3f1af264000000 0x0dd09f1e38000006 0x81ba13e3c7000000

def z491 : W := mkw 0xbffffefcdfffff9a 0x77ffffdf9bfffff3 0xffffffffffffffff 0xffffffffffffffff

def z492 : W := mkw 0xafba06fc06b40780 0x55f740df80d680f0 0x25c007fc070007c4 0x04b800ff80e000f8

def z493 : W := mkw 0x2fba06fc00240780 0x45f740df800480f0 0x2dff07fc000007c4 0x05bfe0ff800000f8

def z494 : W := mkw 0x260207ff402447f0 0xc4c040ffe80488fe 0x340007ffc00007ff 0x068000fff80000ff

def z495 : W := mkw 0xafbb07fe2efc0fe9 0x55f760ffc5df81fd 0x3fff07fe3ffc07fe 0xe7ffe0ffc7ff80ff

def z496 : W := mkw 0x996deda345ebd570 0xb32dbdb468bd7aae 0xffefe7e3c7e3c7fb 0x7ffdfcfc78fc78ff

def z497 : W := mkw 0x049013162a142ae9 0x00920262c542855d 0x34101f1e381c3ffe 0x868203e3c70387ff

def z498 : W := mkw 0x0490021002100080 0x0092004200420010 0x21c00700070001c0 0x043800e000e00038

def z499 : W := mkw 0xabbb06f804e80500 0x557760df009d00a0 0x0dff07fc00e00004 0x21bfe0ff801c0000

def z500 : W := mkw 0x0160c5a340204410 0x002c18b468040882 0xdfe0e7e3c0e3c63b 0x7bfc1cfc781c78c7

def z501 : W := mkw 0x0001000000480000 0x0000200000090000 0x0a3f000000fc0000 0x6147e000001f8000

def z502 : W := mkw 0x01f0d00007932000 0x003e1a0000f26400 0xcbf0f80007fff800 0x797e1f0000ffff00

def z503 : W := mkw 0x0490021402140280 0x0092004280428050 0x0010001c001c0004 0x0002000380038000

def z504 : W := mkw 0x0247a96ed96ede7a 0x0048f52ddb2ddbcf 0xffffffffffffffff 0xffffffffffffffff

def z505 : W := mkw 0x60020258b0000000 0x0c00404b16000000 0x0000001c38000004 0x8000000387000000

def z506 : W := mkw 0x789e3fdbb0000000 0x0f13c7fb76000000 0x041f1ffff8000007 0x8083e3ffff000000

def z507 : W := mkw 0xbfbf6efc06fd9780 0x77f7eddf80dfb2f0 0x6fff67fc07fdc7c4 0x6dffecff80ffb8f8

def z508 : W := mkw 0x9bfffdefdfffff7a 0xb37fffbdfbffffef 0xffffffffffffffff 0xffffffffffffffff

def z509 : W := mkw 0x79fefffbb4a00500 0x0f3fdfff769400a0 0x2fffffffffe007c7 0xe5fffffffffc00f8

def z510 : W := mkw 0x0040910229022869 0x000812204520450d 0xbfc09f023f023ffa 0xd7f813e047e047ff

def z511 : W := mkw 0xbfbf3efc06fcb780 0x77f7e7df80df96f0 0x2fff1ffc07fc3fc4 0x65ffe3ff80ff87f8

def z512 : W := mkw 0x0040c10341034070 0x800818206820680e 0xffc0e703c703c7fb 0x5ff81ce078e078ff

def z513 : W := mkw 0xffffffffb7ffb780 0x7ffffffff6fff6f0 0xefffffffffffffc7 0xfdfffffffffffff8

def z514 : W := mkw 0xbffffa5c07dfb280 0x77ffff4b80fbf650 0xcbfff81c07fff804 0x797fff0380ffff00

def z515 : W := mkw 0x9bfdf8244ffffe1a 0x337fbf0489ffffc3 0xdbfff80007fffe38 0x7b7fff0000ffffc7

def z516 : W := mkw 0x0207286cd06cd612 0x0040e50d9a0d9ac2 0x4e3f60fdc0fdc605 0x69c7ec1fb81fb8c0

def z517 : W := mkw 0xa60306fc06fc0780 0x54c060df80df80f0 0x260007fc07fc07c4 0x64c000ff80ff80f8

def z518 : W := mkw 0x04d090040b162ae9 0x009a12008162c55d 0xbbd09800071e3ff8 0x577a130000e3c7ff

def z519 : W := mkw 0xaffb97fe27fe27e1 0x55ff72ffc4ffc4fc 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z520 : W := mkw 0x7df8d793231220e1 0x0fbf1af26462441c 0x21c00700070001c0 0x043800e000e00038

def z521 : W := mkw 0xafbb06fc46fc4790 0x55f760df88df88f2 0xffffe7ffc7ffc7ff 0x7ffffcfff8fff8ff

def z522 : W := mkw 0xafbf2efcd6fcd792 0x55f7e5df9adf9af2 0x6fff67fdc7fdc7c5 0x6dffecffb8ffb8f8

def z523 : W := mkw 0x0203006c086c0e08 0x0040600d810d81c1 0x9e3f98fe38fe3e3e 0xf3c7f31fc71fc7c7

def z524 : W := mkw 0x0000002044a14510 0x80000004089428a2 0x4000000000e1c000 0x28000000001c3800

def z525 : W := mkw 0x01f0d5a347b36570 0x803e1ab468f66cae 0xfff0ffe3c7fffffb 0x7ffe1ffc78ffffff

def z526 : W := mkw 0x0206286cd8244e1a 0x0040c50d9b0489c3 0x1c3ff8fff800063f 0x8387ff1fff0000c7

def z527 : W := mkw 0x29ba06f804a00500 0x053740df009400a0 0x2fff07fc07e007c4 0x65ffe0ff80fc00f8

def z528 : W := mkw 0x0207286cd86cde1a 0x0040e50d9b0d9bc3 0xd21f181c38fffe3c 0xfa43e303871fffc7

def z529 : W := mkw 0x04d0d3176b176af9 0x809a1a62ed62ed5f 0xffd0ff1fff1fffff 0xdffa1fe3ffe3ffff

def z530 : W := mkw 0x0000000040004010 0x0000000008000802 0xd000e003c003c03b 0x1a001c0078007807

def z531 : W := mkw 0x04d09312231220e1 0x009a12624462441c 0xbfc08702070207fa 0x57f810e040e040ff

def z532 : W := mkw 0x0000002448244e18 0x00000004890489c3 0xde30f8fff8fffe3f 0xfbc61f1fff1fffc7

def z533 : W := mkw 0x7898121020000000 0x0f13024204000000 0x0000000000000000 0x0000000000000000

def z534 : W := mkw 0x0160c00005830000 0x002c180000b06000 0x01c0000007000000 0x0038000000e00000

def z535 : W := mkw 0x800100000258b000 0x30002000004b1600 0x00000000001c3800 0x0000000000038700

def z536 : W := mkw 0x049002140a140a88 0x0092004281428151 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z537 : W := mkw 0x640207dfb8040ae9 0x0c8040fbf700815d 0x340007fff80007ff 0x868000ffff0000ff

def z538 : W := mkw 0x0000000000000000 0x0000000000000000 0x0c20e0e3c0000003 0x01841c1c78000000

def z539 : W := mkw 0xadf8c793079301e0 0xd5bf18f260f2603c 0x21c00700070001c0 0x043800e000e00038

def z540 : W := mkw 0x0160c58305830160 0x802c18b060b0602c 0xebe0e70007e3c1c0 0x7d7c1ce000fc7838

def z541 : W := mkw 0x19fcfda345a34570 0x833f9fb468b468ae 0xffffffe3c7e3c7fb 0x7ffffffc78fc78ff

def z542 : W := mkw 0x040003162b162ae9 0x00800062c562c55d 0xb600071e3f1e3ffe 0xd6c000e3c7e3c7ff

def z543 : W := mkw 0x0160c5a344a14510 0x802c18b4689428a2 0x4de0e7e3c0e1c003 0x29bc1cfc781c3800

def z544 : W := mkw 0x02072868d068d412 0x0040e50d1a0d1a82 0x4c3ff8fff8e1c007 0xa987ff1fff1c3800

def z545 : W := mkw 0x50d4fb13b0000000 0x0a1a9f6276000000 0x0dd0ff1ff8000007 0x81ba1fe3ff000000

def z546 : W := mkw 0x200206d800000000 0x040040db00000000 0x040007fc00000004 0x008000ff80000000

def z547 : W := mkw 0x7bfffffffdefdf7a 0x8f7fffffffbdfbef 0xffffffffffffffff 0xffffffffffffffff

def z548 : W := mkw 0x79fad7dbb0000000 0x0f3f5afb76000000 0x05c007fff8000007 0x80b800ffff000000

def z549 : W := mkw 0x0165eda345ebd570 0x802cbdb468bd7aae 0xffffffe3c7fffffb 0x7ffffffc78ffffff

def z550 : W := mkw 0x0207284cd84cda1a 0x0040e5099b099b43 0xd01ff81ff81ff83f 0x9a03ff03ff03ff07

def z551 : W := mkw 0x260207fe28240fe9 0x44c040ffc50481fd 0x340007fe380007fe 0x868000ffc70000ff

def z552 : W := mkw 0x1dfcfb162b162ae9 0x03bf9f62c562c55d 0xbfffff1e3f1e3ffe 0xd7ffffe3c7e3c7ff

def z553 : W := mkw 0xfe9f3a5cb25c0280 0x5fd3e74b964b8050 0x001f181c381c0004 0x8003e30387038000

def z554 : W := mkw 0x8601002447ff47f0 0xd0c0200488ffe8fe 0xf200000007ffc7f8 0x7e40000000fff8ff

def z555 : W := mkw 0x89b904a006f80500 0x1137209400df00a0 0x2fff07e007fc07c0 0x65ffe0fc00ff80f8

def z556 : W := mkw 0x04d092142b162a89 0x009a12428562c551 0x8bd0981c3f1e3804 0xd17a130387e3c700

def z557 : W := mkw 0x0207286cd86cde1a 0x0040e50d9b0d9bc3 0x542f60fff8e1c63f 0xaa85ec1fff1c38c7

def z558 : W := mkw 0x03272cecdcecdf1a 0x0064e59d9b9d9be3 0xffffffffffffffff 0xffffffffffffffff

def z559 : W := mkw 0xab2f2cecdcecdf1a 0x5565e59d9b9d9be3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z560 : W := mkw 0xae9b06fc027c0780 0x55d360df804f80f0 0x241f07fc001c07c4 0x0483e0ff800380f8

def z561 : W := mkw 0x8df993162fde2ae9 0x11bf3262c5fbc55d 0xbfff9f1e3ffe3ffe 0xf7fff3e3c7ffc7ff

def z562 : W := mkw 0x79fefffbf0204570 0x8f3fdfff7e0408ae 0x3dfffffff80007ff 0x87bfffffff0000ff

def z563 : W := mkw 0x9898100002102000 0x3313020000420400 0x0000000000000000 0x0000000000000000

def z564 : W := mkw 0x0120000004800000 0x0024000000900000 0x0be0000007e00000 0x617c000000fc0000

def z565 : W := mkw 0xbfffffff47fff7f0 0xf7ffffffe8fffefe 0xffffffffc7ffffff 0x7ffffffff8ffffff

def z566 : W := mkw 0x0160d5a36da36d79 0x802c1ab46db46daf 0xffe0ffe3ffe3fffb 0xfffc1ffc7ffc7fff

def z567 : W := mkw 0x0206286cd824de1a 0x0040c50d9b049bc3 0xd400f8fff803fe3f 0x9a801f1fff007fc7

def z568 : W := mkw 0x7a9f3a7cf86cde1a 0x0f53e74f9f0d9bc3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z569 : W := mkw 0x5044f903b103b000 0x2a089f2076207600 0xc000f803f803f803 0x98001f007f007f00

def z570 : W := mkw 0x00d0931221020060 0x001a12624420400c 0xbfd09f1e3f0207fe 0xd7fa13e3c7e040ff

def z571 : W := mkw 0xaffbc7ff07ff07e0 0xd5ff78ffe0ffe0fc 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z572 : W := mkw 0x02010024486cde1a 0x00402004890d9bc3 0xde10981e38fffe3e 0xfbc21303c71fffc7

def z573 : W := mkw 0x016085a205a20560 0x002c10b440b440ac 0xbfe087e207e207fa 0x77fc10fc40fc40ff

def z574 : W := mkw 0x00d0931223122000 0x001a126244624400 0x8fd09f1e3f1e3806 0xd1fa13e3c7e3c700

def z575 : W := mkw 0x789e3a58b0000000 0x0f13c74b16000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z576 : W := mkw 0x0000002040204410 0x0000000408040882 0xd200000000e3c638 0x7a400000001c78c7

def z577 : W := mkw 0x00042804d804da1a 0x000085009b009b43 0xde10f81ff81ffe3f 0xdbc21f03ff03ffc7

def z578 : W := mkw 0x0400031628040ae9 0x00800062c500815d 0xbe109f1e381e3ffe 0xd7c213e3c703c7ff

def z579 : W := mkw 0x0160c02045a34410 0x002c180408b46882 0xdfe0e0e3c7e3c63b 0x7bfc1c1c78fc78c7

def z580 : W := mkw 0x0560c5a74fb76ff9 0x80ac18b4e9f6edff 0xffe0e7e3c7fffffb 0x7ffc1cfc78ffffff

def z581 : W := mkw 0x86d193362ffe2fe9 0x50da3266c5ffc5fd 0xbfd09f1e3ffe3ffe 0xf7fa13e3c7ffc7ff

def z582 : W := mkw 0x0160c58300000000 0x002c18b060000000 0x01c0070000000000 0x003800e000000000

def z583 : W := mkw 0x0207284c984c9a0a 0x0040e50993099341 0x9e1f981e381e3e3e 0xd3c3f303c703c7c7

def z584 : W := mkw 0x0001000000489000 0x0000200000091200 0xc200000000fff800 0x78400000001fff00

def z585 : W := mkw 0x0160c58305830160 0x802c18b060b0602c 0x2de0e7e3c70001c3 0x05bc1cfc78e00038

def z586 : W := mkw 0x1164fda345a3f570 0xa22c9fb468b47eae 0xffe0ffe3c7e3fffb 0x7ffc1ffc78fc7fff

def z587 : W := mkw 0x9dfdfa142fdfba89 0x33bfbf4285fbf751 0xcbfff81c3ffff804 0xf97fff0387ffff00

def z588 : W := mkw 0x0607286cdb7efefb 0x00c0e50d9b6fdfdf 0xfe3ff8ffffffffff 0xffc7ff1fffffffff

def z589 : W := mkw 0x049012142b162ae9 0x009202428562c55d 0xb210181c3f1e3ffc 0xd642030387e3c7ff

def z590 : W := mkw 0x04d093162a142a89 0x009a1262c5428551 0x0dd09f1e381c3806 0x81ba13e3c7038700

def z591 : W := mkw 0x044081060b162ae9 0x00881020c162c55d 0xbfc08702071e3ffa 0x57f810e040e3c7ff

def z592 : W := mkw 0x5044f903f1034070 0x8a089f207e20680e 0xd000f803f803c03b 0x9a001f007f007807

def z593 : W := mkw 0x80d1900007dbb000 0x301a320000fb7600 0xcbd0980007fff800 0x797a130000ffff00

def z594 : W := mkw 0x780e284890000000 0x0f01c50912000000 0x000f000000000000 0x0001e00000000000

def z595 : W := mkw 0x0090121020000000 0x0012024204000000 0x0010181c38000004 0x8002030387000000

def z596 : W := mkw 0x79fad7db20000000 0x0f3f5afb64000000 0x0dff07fc00000004 0x01bfe0ff80000000

def z597 : W := mkw 0xa9bb06d806d80000 0x153760db00db0000 0x0fff07fc07fc0004 0x61ffe0ff80ff8000

def z598 : W := mkw 0x660207ffb0240780 0x4cc040fff60480f0 0x240007fff80007c7 0x848000ffff0000f8

def z599 : W := mkw 0xae9f2a7cda7cde9a 0x55d3e54f9b4f9bd3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z600 : W := mkw 0x0207286c906c0600 0x0040e50d920d80c0 0x0e3ff8fff8fc0607 0xe1c7ff1fff1f80c0

def z601 : W := mkw 0xbb2f6ce804e99500 0x7765ed9d009d32a0 0x402f60e000e1c000 0x2805ec1c001c3800

def z602 : W := mkw 0x0207284c984c9a0a 0x0040e50993099341 0xca3ff81c38fff804 0xf947ff03871fff00

def z603 : W := mkw 0x8bbb006c06fc0600 0x1177600d80df80c0 0x0fff00fc07fc0604 0x61ffe01f80ff80c0

def z604 : W := mkw 0x5164fda3f5a34570 0x8a2c9fb47eb468ae 0xffe0ffe3ffe3c7fb 0xfffc1ffc7ffc78ff

def z605 : W := mkw 0x00062848d800d81a 0x0000c5091b001b03 0xdc3ff8fff803f83f 0x9b87ff1fff007f07

def z606 : W := mkw 0x0040810201020060 0x000810204020400c 0x900080020002003a 0x1200100040004007

def z607 : W := mkw 0x05f0d3162f972ae9 0x00be1a62c5f2e55d 0xfff0ff1e3ffffffe 0xfffe1fe3c7ffffff

def z608 : W := mkw 0x60d297dbb0000000 0x0c1a52fb76000000 0x0dd09ffff8000007 0x81ba13ffff000000

def z609 : W := mkw 0x0005280000489000 0x0000a50000091200 0x402f600000e1c000 0x2805ec00001c3800

def z610 : W := mkw 0x0090021000000000 0x0012004200000000 0x0dd0071c00000004 0x01ba00e380000000

def z611 : W := mkw 0x99bd680006d99000 0x3337ad0000db3200 0x4bff600007fdc000 0x697fec0000ffb800

def z612 : W := mkw 0xafbb06dc06dc0380 0x55f760db80db8070 0x21df071c071c01c4 0x043be0e380e38038

def z613 : W := mkw 0x0490121022102081 0x0092024204420410 0x0000000000000000 0x0000000000000000

def z614 : W := mkw 0x29fa97da20000000 0x053f52fb44000000 0x0dff9ffe38000006 0x81bff3ffc7000000

def z615 : W := mkw 0x0000000408040a08 0x0000000081008141 0x0010181c381c3804 0x8002030387038700

def z616 : W := mkw 0x2bbb06fc006c0600 0x057760df800d80c0 0x0fff07fc00fc0604 0x61ffe0ff801f80c0

def z617 : W := mkw 0x9dfdfa1407dfb280 0x33bfbf4280fbf650 0xefffff1c07ffffc4 0x7dffffe380fffff8

def z618 : W := mkw 0x04d09312231220e1 0x009a12624462441c 0x2dd09f1e3f0001c6 0x85ba13e3c7e00038

def z619 : W := mkw 0xfffbd7ff26fc0780 0x5fff7affe4df80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z620 : W := mkw 0x980d280000489000 0x3301a50000091200 0x000f000000000000 0x0001e00000000000

def z621 : W := mkw 0x62072ffff86cde1a 0x0c40e5ffff0d9bc3 0xde3ffffff8fffe3f 0xfbc7ffffff1fffc7

def z622 : W := mkw 0x99fdf90347dbf070 0xb33fbf2068fb7e0e 0xdbfff803c7fff83b 0x7b7fff0078ffff07

def z623 : W := mkw 0x06972a7cda7cde9a 0x00d2e54f9b4f9bd3 0xffffffffffffffff 0xffffffffffffffff

def z624 : W := mkw 0x02052824486cde1a 0x0040a504890d9bc3 0xda3ff80000fffe38 0x7b47ff00001fffc7

def z625 : W := mkw 0x7cdebb5ebb162ae9 0x0f9bd76bd762c55d 0xbfdf9f1e3f1e3ffe 0xd7fbf3e3c7e3c7ff

def z626 : W := mkw 0x0000031220000000 0x0000006244000000 0x0400071e38000006 0x808000e3c7000000

def z627 : W := mkw 0x8761c5a747ff47f0 0xd0ec38b4e8ffe8fe 0xffe0e7e3c7ffc7fb 0x7ffc1cfc78fff8ff

def z628 : W := mkw 0x0160c5a345a34570 0x802c18b468b468ae 0xd020e0e3c0e3c03b 0x3a041c1c781c7807

def z629 : W := mkw 0xae9b125c2a5c2a89 0x55d3624b854b8551 0x001f181c381c3804 0x8003e30387038700

def z630 : W := mkw 0x2602025c00040280 0x44c0404b80008050 0x0000001c00000004 0x0000000380000000

def z631 : W := mkw 0x79feffdbf1034070 0x8f3fdffb7e20680e 0xddfffffff803c03f 0x9bbfffffff007807

def z632 : W := mkw 0x79fcff9320000000 0x0f3f9ff264000000 0x09ffff0000000000 0x013fffe000000000

def z633 : W := mkw 0x7b2f6cedd86cde1a 0x0f65ed9dbb0d9bc3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z634 : W := mkw 0x012044a144a14510 0x80240894289428a2 0x6fe067e1c7e1c7c1 0x6dfc0cfc38fc38f8

def z635 : W := mkw 0x29fac7fb45a34570 0x853f58ff68b468ae 0xffffe7ffc7e3c7ff 0x7ffffcfff8fc78ff

def z636 : W := mkw 0x00d0931229022869 0x001a12624520450d 0x9dd09f1e3802383e 0x93ba13e3c7004707

def z637 : W := mkw 0xf9fffa58b7dbb000 0x3f3fff4b16fb7600 0xcbfff81c3ffff804 0xf97fff0387ffff00

def z638 : W := mkw 0x26072efcd86cdf9a 0x44c0e5df9b0d9bf3 0xfe3ffffff8ffffff 0xffc7ffffff1fffff

def z639 : W := mkw 0x05f0d793279321e1 0x80be1af264f2643c 0x21c00700070001c0 0x043800e000e00038

def z640 : W := mkw 0x044091062b162ae9 0x00881220c562c55d 0xb20098023f1e3ffa 0xd640130047e3c7ff

def z641 : W := mkw 0x040000244fb76ff9 0x8080000489f6edff 0xf200000007fffff8 0x7e40000000ffffff

def z642 : W := mkw 0x7c9e3a5cba142a89 0x0f93c74b97428551 0x001f181c381c3804 0x8003e30387038700

def z643 : W := mkw 0x9c9d3a142a5cba89 0x3393a742854b9751 0x001f181c381c3804 0x8003e30387038700

def z644 : W := mkw 0x000004a000200500 0x00000094000400a0 0x240007e0000007c0 0x048000fc000000f8

def z645 : W := mkw 0x0202006cd8244e1a 0x0040400d9b0489c3 0xde20e0fff8e3c63f 0xfbc41c1fff1c78c7

def z646 : W := mkw 0x7a9f3a5cb84c9a0a 0x0f53e74b97099341 0x001f181c381c3804 0x8003e30387038700

def z647 : W := mkw 0x0000002045a34570 0x8000000408b468ae 0xfe20e0e3c7e3c7fb 0x7fc41c1c78fc78ff

def z648 : W := mkw 0x8001000004c99000 0x3000200000993200 0x4000000000e1c000 0x28000000001c3800

def z649 : W := mkw 0x8899000002580000 0x11132000004b0000 0x001f0000001c0000 0x0003e00000038000

def z650 : W := mkw 0x04d09316231622e1 0x009a1262c462c45c 0x2fd0071c071c07c4 0x45fa00e380e380f8

def z651 : W := mkw 0x0000058300000160 0x800000b06000002c 0x20000700000001c0 0x040000e000000038

def z652 : W := mkw 0x79be3ed8b0000000 0x0f37c7db16000000 0x0dff1ffc38000004 0x81bfe3ff87000000

def z653 : W := mkw 0x04d097b76b366ff9 0x809a12f6ed66cdff 0xbfd09fffff1e3fff 0xd7fa13ffffe3c7ff

def z654 : W := mkw 0x0040c12341234470 0x800818246824688e 0xde20e0e3c0e3c63b 0x7bc41c1c781c78c7

def z655 : W := mkw 0x0440931629062ae9 0x00881262c520c55d 0xb4009f1e38023ffe 0x968013e3c70047ff

def z656 : W := mkw 0x0207286cd86cde1a 0x0040e50d9b0d9bc3 0x403f78fdf8fdf805 0xa807ef1fbf1fbf00

def z657 : W := mkw 0x0000100028002809 0x0000020005000501 0x0000180038003800 0x8000030007000700

def z658 : W := mkw 0x0160c4a005a30500 0x002c189400b460a0 0xefe0e7e007e3c7c0 0x7dfc1cfc00fc78f8

def z659 : W := mkw 0x0000400140014010 0x8000080028002802 0x40006001c001c001 0x08000c0038003800

def z660 : W := mkw 0x040000040a142a89 0x0080000081428551 0x00000000001c3800 0x0000000000038700

def z661 : W := mkw 0x54d4fb17bb162ae9 0x0a9a9f62f762c55d 0xbfd0ff1fff1e3fff 0xd7fa1fe3ffe3c7ff

def z662 : W := mkw 0xf9ffffdbb6d80000 0x1f3ffffb76db0000 0x0ffffffffffc0007 0xe1ffffffffff8000

def z663 : W := mkw 0x9bfff84c9fdfba0a 0x337fff0993fbf741 0xcbfff81c3ffff804 0xf97fff0387ffff00

def z664 : W := mkw 0x98ddf800035bb000 0x331bbf00006b7600 0xc01ff800001ff800 0x1803ff000003ff00

def z665 : W := mkw 0xa928048004800100 0x5525009000900020 0x0000000000000000 0x0000000000000000

def z666 : W := mkw 0xbdf8d69007932180 0x77bf1ad200f26430 0x21c00700070001c0 0x043800e000e00038

def z667 : W := mkw 0x7928448100000000 0x0f25089020000000 0x0000000000000000 0x0000000000000000

def z668 : W := mkw 0xffffffffbffe2fe9 0x5ffffffff7ffc5fd 0xbffffffffffe3fff 0xf7ffffffffffc7ff

def z669 : W := mkw 0x9df8d312279320e1 0x33bf1a6244f2641c 0x21c00700070001c0 0x043800e000e00038

def z670 : W := mkw 0x98ddb800035ab000 0x331bb700006b5600 0x8bdf9800071e3800 0x517bf30000e3c700

def z671 : W := mkw 0x1044f80000000000 0x02089f0000000000 0x0000f80000000000 0x00001f0000000000

def z672 : W := mkw 0xaffb87fe07fe07e0 0x55ff70ffc0ffc0fc 0xbfff87fe07fe07fe 0x77fff0ffc0ffc0ff

def z673 : W := mkw 0x1044f800d903f81a 0x22089f001b207f03 0xd000f803f803f83b 0x9a001f007f007f07

def z674 : W := mkw 0x0040c5a341234570 0x800818b4682468ae 0xf400e7e3c003c7fb 0x1e801cfc780078ff

def z675 : W := mkw 0x84d193162fdfbae9 0x309a3262c5fbf75d 0xffd09f1e3ffffffe 0xfffa13e3c7ffffff

def z676 : W := mkw 0x8bbf286cdefcde1a 0x1177e50d9bdf9bc3 0xdffff8fffffffe3f 0xfbffff1fffffffc7

def z677 : W := mkw 0xadb806b006b00580 0x55b700d600d600b0 0x2fe007e007e007c0 0x65fc00fc00fc00f8

def z678 : W := mkw 0x79f8d79325830160 0x8f3f1af264b0602c 0x21c00700070001c0 0x043800e000e00038

def z679 : W := mkw 0xf9fffffbf7fbf570 0xbf3fffff7eff7eae 0xffffffffffffffff 0xffffffffffffffff

def z680 : W := mkw 0x9ffffb7efffffefb 0x33ffff6fdfffffdf 0xffffffffffffffff 0xffffffffffffffff

def z681 : W := mkw 0x05f0d7b367b365f1 0x80be1af66cf66cbe 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z682 : W := mkw 0x00052800d848d81a 0x0000a5001b091b03 0xda3ff803f8fff83b 0xfb47ff007f1fff07

def z683 : W := mkw 0xab2b04ec04ec0700 0x5565609d809d80e0 0x0e3f00fc00fc0604 0x61c7e01f801f80c0

def z684 : W := mkw 0x79feffdbf800d81a 0x0f3fdffb7f001b03 0xddfffffff803f83f 0x9bbfffffff007f07

def z685 : W := mkw 0x8001000006d80000 0x1000200000db0000 0x0200000007fc0000 0x6040000000ff8000

def z686 : W := mkw 0x9a9f386cda7cfe1a 0x3353e70d9b4f9fc3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z687 : W := mkw 0x0247e96fd96fde7a 0x8048fd2dfb2dfbcf 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z688 : W := mkw 0x7dfeffdfb8040ae9 0x0fbfdffbf700815d 0x3dfffffff80007ff 0x87bfffffff0000ff

def z689 : W := mkw 0xf92f6cc994c99000 0x3f25ed9932993200 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z690 : W := mkw 0x260306fc006c0780 0x44c060df800d80f0 0x2e3f07fc00fc07c4 0x65c7e0ff801f80f8

def z691 : W := mkw 0x2bbf2efcd86cde1a 0x0577e5df9b0d9bc3 0xdffffffff8fffe3f 0xfbffffffff1fffc7

def z692 : W := mkw 0xafbf2efc9efc9f8a 0x55f7e5df93df93f1 0x2fff1ffc3ffc3fc4 0xe5ffe3ff87ff87f8

def z693 : W := mkw 0xafbb06fc47ff47f0 0xd5f760df88ffe8fe 0xffff07fc07ffc7fc 0x7fffe0ff80fff8ff

def z694 : W := mkw 0xefbb07ffb6fc0780 0x5df760fff6df80f0 0x2fff07fffffc07c7 0xe5ffe0ffffff80f8

def z695 : W := mkw 0x19fcfd8300000000 0x033f9fb060000000 0x0dffffe3c0000003 0x01bffffc78000000

def z696 : W := mkw 0x00052804084c9a08 0x0000a50081099341 0xde3ff81e38fffe3e 0xfbc7ff03c71fffc7

def z697 : W := mkw 0x02072868d068d412 0x0040e50d1a0d1a82 0xca3ff8e1c0fff801 0x7947ff1c381fff00

def z698 : W := mkw 0x0160c5a304a00500 0x002c18b4609400a0 0x2fe0e7e3c7e007c3 0x65fc1cfc78fc00f8

def z699 : W := mkw 0x7ffeffffb0240780 0x4fffdffff60480f0 0x2dfffffff80007c7 0x85bfffffff0000f8

def z700 : W := mkw 0xabbb04e806f80500 0x5577609d00df00a0 0x0bff00e007fc0000 0x617fe01c00ff8000

def z701 : W := mkw 0x99fdf82047fbf410 0x333fbf0408ff7e82 0xdffff8e3c7fffe3b 0x7bffff1c78ffffc7

def z702 : W := mkw 0x0040d10369036879 0x80081a206d206d0f 0xd000f803f803f83b 0x9a001f007f007f07

def z703 : W := mkw 0x8161c00007dbb000 0x302c380000fb7600 0xcbe0e00007fff800 0x797c1c0000ffff00

def z704 : W := mkw 0x8001002047fbf570 0xb000200408ff7eae 0xf200000007fffff8 0x7e40000000ffffff

def z705 : W := mkw 0x05b006b406b40780 0x00b600d680d680f0 0x2ff007fc07fc07c4 0x65fe00ff80ff80f8

def z706 : W := mkw 0x6162c7fbf5a34570 0x8c2c58ff7eb468ae 0xffe0e7ffffe3c7ff 0xfffc1cfffffc78ff

def z707 : W := mkw 0xf9feffdbb7932000 0x3f3fdffb76f26400 0xcfffffffffe3c007 0xf9fffffffffc7800

def z708 : W := mkw 0x99bd780007dbb000 0x3337af0000fb7600 0xc23f780007fff800 0x7847ef0000ffff00

def z709 : W := mkw 0x0160c5a345a34570 0x802c18b468b468ae 0xf3e067e1c7e3c7f9 0x7e7c0cfc38fc78ff

def z710 : W := mkw 0x99bd680006d99000 0x3337ad0000db3200 0xcbfff80007fff800 0x797fff0000ffff00

def z711 : W := mkw 0x89bd280007dbb000 0x3137a50000fb7600 0xcbfff80007fff800 0x797fff0000ffff00

def z712 : W := mkw 0xab6b95ea2dea2d69 0x556d72bd45bd45ad 0x902f98e238e2383a 0xb205f31c471c4707

def z713 : W := mkw 0x1044f9030103b060 0xa2089f206020760c 0xc000f8000003f800 0x18001f0000007f00

def z714 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0xbfff87fe07fe07fe 0x77fff0ffc0ffc0ff

def z715 : W := mkw 0xacd893162b162ae9 0x559b1262c562c55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z716 : W := mkw 0x60062a58b0000000 0x0c00c54b16000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z717 : W := mkw 0x89b9000006d80000 0x1137200000db0000 0x2fff070007fc07c0 0x65ffe0e000ff80f8

def z718 : W := mkw 0x789e3a78f5a34570 0x8f13c74f1eb468ae 0xf21f181c3fe3c7fc 0xfe43e30387fc78ff

def z719 : W := mkw 0xaedbc35f435f42f0 0xd5db786be86be85e 0xd01fe01fc01fc03f 0x1a03fc03f803f807

def z720 : W := mkw 0xafba06fc06b40780 0x55f740df80d680f0 0x2dff07fc070007c4 0x05bfe0ff80e000f8

def z721 : W := mkw 0x0040910629062a69 0x00081220c520c54d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z722 : W := mkw 0x89b9048006d80100 0x1137209000db0020 0x2bff070007fc01c0 0x657fe0e000ff8038

def z723 : W := mkw 0x79feffdbb7932000 0x0f3fdffb76f26400 0xcffffffffffff807 0xf9ffffffffffff00

def z724 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0x2fffe7ffc7fc07c7 0x65fffcfff8ff80f8

def z725 : W := mkw 0x8fb9023406fc0780 0x51f7204680df80f0 0x2fff071c07fc07c4 0x65ffe0e380ff80f8

def z726 : W := mkw 0x989d3da34278f570 0xb313a7b4684f1eae 0x341f1fe3c01c3ffb 0x0683e3fc780387ff

def z727 : W := mkw 0x05b056b56eb56f99 0x80b60ad6add6adf3 0x403078fdf8fdf805 0xa8060f1fbf1fbf00

def z728 : W := mkw 0xbfbb46fc06fd0780 0x77f768df80dfa0f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z729 : W := mkw 0x9dfdff9327dbb1e1 0xb3bfbff264fb763c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z730 : W := mkw 0x860100244fff6ff9 0xd0c0200489ffedff 0xf200000007fffff8 0x7e40000000ffffff

def z731 : W := mkw 0xf9f8d79327932160 0xbf3f1af264f2642c 0x21c00700070001c0 0x043800e000e00038

def z732 : W := mkw 0x7dfeffdbb00000e1 0x0fbfdffb7600001c 0x2dfffffff80001c7 0x85bfffffff000038

def z733 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0xcffff81e3ffff806 0xf9ffff03c7ffff00

def z734 : W := mkw 0xfdfeffdbb7932180 0x7fbfdffb76f26430 0x2dffffffff0001c7 0x85bfffffffe00038

def z735 : W := mkw 0xadba06d806900180 0x55b740db00d20030 0x21df071c070001c4 0x043be0e380e00038

def z736 : W := mkw 0x00072868d068d410 0x0000e50d1a0d1a82 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z737 : W := mkw 0xafbb06fcd6fc4792 0x55f760df9adf88f2 0x2fff07fdc7fc07c5 0x65ffe0ffb8ff80f8

def z738 : W := mkw 0xadbd2e9006d89180 0x55b7a5d200db1230 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z739 : W := mkw 0xbdfdfa1007dbb080 0x77bfbf4200fb7610 0xcbfff80007fff800 0x797fff0000ffff00

def z740 : W := mkw 0x04d093162b162ae9 0x009a1262c562c55d 0xfff0ff1e3ffffffe 0xfffe1fe3c7ffffff

def z741 : W := mkw 0x2bbb06fc04ec0700 0x057760df809d80e0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z742 : W := mkw 0xadbe2ed896900180 0x55b7c5db12d20030 0x2dffffffff0001c7 0x85bfffffffe00038

def z743 : W := mkw 0x9dfdfb1227dbb0e1 0x33bfbf6244fb761c 0xffffff0207fffffa 0x7fffffe040ffffff

def z744 : W := mkw 0x020205efd8244e1a 0x004040bdfb0489c3 0x140007fff800063f 0x828000ffff0000c7

def z745 : W := mkw 0x8fbb027c06fc0680 0x11f7604f80df80d0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z746 : W := mkw 0x99bd780006d9b000 0x3337af0000db3600 0xca3ff80000fff800 0x7947ff00001fff00

def z747 : W := mkw 0x0005280000489000 0x0000a50000091200 0xc21f180000fff800 0x7843e300001fff00

def z748 : W := mkw 0xfdfeffdbb79301e0 0xdfbfdffb76f2603c 0x2dffffffff0001c7 0x85bfffffffe00038

def z749 : W := mkw 0x7968c5a345a34570 0x8f2d18b468b468ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z750 : W := mkw 0xbdfdff9227dbb1e1 0x77bfbff244fb763c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z751 : W := mkw 0x0160c5a345a34570 0x802c18b468b468ae 0x75e067e3c7e1c7fb 0x2ebc0cfc78fc38ff

def z752 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0x25ef07fc07e007c4 0x24bde0ff80fc00f8

def z753 : W := mkw 0x0202016ef8244e7b 0x0040402ddf0489cf 0x140000fff800063f 0x8280001fff0000c7

def z754 : W := mkw 0x98ddf80007dbb000 0x331bbf0000fb7600 0xc21ff80007fff800 0x7843ff0000ffff00

def z755 : W := mkw 0x04d093162b162ae9 0x009a1262c562c55d 0x35d01f1e3f1c3ffe 0x86ba03e3c7e387ff

def z756 : W := mkw 0xadbc2e90de90d99a 0x55b785d21bd21b33 0xf1c0ff03ff03f9fb 0x9e381fe07fe07f3f

def z757 : W := mkw 0x0160c5a341224470 0x002c18b46824488e 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z758 : W := mkw 0x00d6b84893122000 0x001ad70912624400 0x8ffff8ffff1e3807 0xd1ffff1fffe3c700

def z759 : W := mkw 0x012044a145a34570 0x8024089428b468ae 0xffe067e1c7e3c7f9 0x7ffc0cfc38fc78ff

def z760 : W := mkw 0x7d2e6ccd9b162ae9 0x0fa5cd99b362c55d 0xb22f60e1c71e3ff9 0x5645ec1c38e3c7ff

def z761 : W := mkw 0x0202006cd8244e1a 0x0040400d9b0489c3 0x100000e1c0000639 0x0200001c380000c7

def z762 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0x2fff9ffe3ffc07c6 0xe5fff3ffc7ff80f8

def z763 : W := mkw 0xf9fdff93b7dbb000 0x3f3fbff276fb7600 0xcbffff03fffff803 0xf97fffe07fffff00

def z764 : W := mkw 0xe00307dbb7dbb000 0x3c0060fb76fb7600 0xc60007fffffff807 0xf8c000ffffffff00

def z765 : W := mkw 0x5044f903b1020060 0x0a089f207620400c 0x9000f803f802003b 0x92001f007f004007

def z766 : W := mkw 0x996df80007dbb000 0x332dbf0000fb7600 0xc22ff80007fff800 0x7845ff0000ffff00

def z767 : W := mkw 0xb9fdfe9007dbb000 0x373fbfd200fb7600 0xcbffff0007fff800 0x797fffe000ffff00

def z768 : W := mkw 0xfc9f3a5cba5cba89 0x3f93e74b974b9751 0x001f181c381c3804 0x8003e30387038700

def z769 : W := mkw 0x06d7bb7af37af4f3 0x00daf76f5e6f5e9e 0x61ef67e1c7e1c1c1 0x2c3decfc38fc3838

def z770 : W := mkw 0x012104a004e80500 0x00242094009d00a0 0x2fff07e007fc07c0 0x65ffe0fc00ff80f8

def z771 : W := mkw 0x0044b9022902b869 0x000897204520570d 0xd000f8023803f83a 0x9a001f0047007f07

def z772 : W := mkw 0xafbb06fc96fc0780 0x55f760df92df80f0 0x2fff07fffffc07c7 0xe5ffe0ffffff80f8

def z773 : W := mkw 0xafbb16fc06fc2780 0x55f762df80df84f0 0x2fff1ffc07fc3fc4 0x65ffe3ff80ff87f8

def z774 : W := mkw 0x06d2937efb366efb 0x00da526fdf66cddf 0x35c007ffff0007ff 0x86b800ffffe000ff

def z775 : W := mkw 0x860100244fffff9a 0x70c0200489fffff3 0xf200000007fffff8 0x7e40000000ffffff

def z776 : W := mkw 0x80d5b80007dbb000 0x301ab70000fb7600 0xcbfff80007fff800 0x797fff0000ffff00

def z777 : W := mkw 0xafbb06fc2efc0f89 0x55f760df85df81f1 0x2fff07fc3ffc07c4 0xe5ffe0ff87ff80f8

def z778 : W := mkw 0x8005280007dbb000 0x3000a50000fb7600 0xc22f600007fff800 0x7845ec0000ffff00

def z779 : W := mkw 0xafbb06fc06fc9780 0x55f760df80df92f0 0xefff07fc07ffffc4 0x7dffe0ff80fffff8

def z780 : W := mkw 0x02010024486cde1a 0x00402004890d9bc3 0x10000000001c3e38 0x02000000000387c7

def z781 : W := mkw 0xae9f3a5cba5cba8b 0x55d3e74b974b9751 0x001f181c381c3804 0x8003e30387038700

def z782 : W := mkw 0xbb2f6ce8d4e9d512 0x7765ed9d1a9d3aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z783 : W := mkw 0x0203006c006c0600 0x0040600d800d80c0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z784 : W := mkw 0xffbb46fd06fc0780 0x5ff768dfa0df80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z785 : W := mkw 0xd645f927b6fc0780 0x5ac8bf24f6df80f0 0x2200f803fffc07c3 0xe4401f007fff80f8

def z786 : W := mkw 0x0242816ed9264e7a 0x0048502ddb24c9cf 0xbfc087ffff0207ff 0xd7f810ffffe040ff

def z787 : W := mkw 0x7df8d793279321e1 0x8fbf1af264f2643c 0x21c00700070001c0 0x043800e000e00038

def z788 : W := mkw 0x9dfdfb1227dbb0e1 0x33bfbf6244fb761c 0xefffff1e3ffff9c6 0xfdffffe3c7ffff38

def z789 : W := mkw 0x04942a14da14da9a 0x009285429b429b53 0xffd0ff1fff1fffff 0xdffa1fe3ffe3ffff

def z790 : W := mkw 0x1044b9022902b869 0x220897204520570d 0x900098023802383a 0x9200130047004707

def z791 : W := mkw 0x04d093162a140a88 0x009a1262c5428151 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z792 : W := mkw 0xafbb06fcdefcdf9a 0x55f760df9bdf9bf3 0xffff07ffffffffff 0xffffe0ffffffffff

def z793 : W := mkw 0x0207286cd86cde1a 0x0040e50d9b0d9bc3 0xd03ff8fff8fff83f 0xba07ff1fff1fff07

def z794 : W := mkw 0x0202006c48244e1a 0x0040400d890489c3 0x140000fc0000063c 0x0280001f800000c7

def z795 : W := mkw 0x99fdfa1027dbb000 0x333fbf4204fb7600 0xcbfff81c3ffff804 0xf97fff0387ffff00

def z796 : W := mkw 0xafb906b406fc0780 0x55f720d680df80f0 0x2bff070007fc07c0 0x657fe0e000ff80f8

def z797 : W := mkw 0x1005680000499000 0x2200ad0000093200 0xca3ff80000fff800 0x7947ff00001fff00

def z798 : W := mkw 0xafbb06d806d80180 0x55f760db00db0030 0x21cf0700070001c0 0x0439e0e000e00038

def z799 : W := mkw 0x79feffdbb1022061 0x0f3fdffb7620440c 0x0dfffffff8000007 0x81bfffffff000000

def z800 : W := mkw 0x99fef84897932000 0x333fdf0912f26400 0x0dfff8ffff000007 0x81bfff1fffe00000

def z801 : W := mkw 0x792e6cc990000000 0x0f25cd9932000000 0x003f78fdf8000005 0x8007ef1fbf000000

def z802 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0x23ef07e007fc07c0 0x647de0fc00ff80f8

def z803 : W := mkw 0x19fefdcb90000000 0x033fdfb972000000 0x0dfffffff8000007 0x81bfffffff000000

def z804 : W := mkw 0x5044e903d1034070 0x8a089d207a20680e 0xd000e003c003c03b 0x1a001c0078007807

def z805 : W := mkw 0x0044b902b902b86b 0x000897205720570d 0x900098023802383a 0x9200130047004707

def z806 : W := mkw 0x789e3fdbb0000000 0x0f13c7fb76000000 0x0c3ffffff8000007 0x8187ffffff000000

def z807 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0xcffffffff8e3c007 0xf9ffffffff1c7800

def z808 : W := mkw 0xafbb06fc9efc0f8a 0x55f760df93df81f1 0x2fff07fc3ffc07c4 0xe5ffe0ff87ff80f8

def z809 : W := mkw 0x5044b902b9022869 0x0a0897205720450d 0x900098023802383a 0x9200130047004707

def z810 : W := mkw 0x29feefdb90000000 0x053fddfb72000000 0x0dfffffff8000007 0x81bfffffff000000

def z811 : W := mkw 0x840100244ffffff9 0xb080200489ffffff 0xf200000007fffff8 0x7e40000000ffffff

def z812 : W := mkw 0x99fdf80004c99000 0x333fbf0000993200 0xcbfff80000fff800 0x797fff00001fff00

def z813 : W := mkw 0x792e6fdbb0000000 0x0f25cdfb76000000 0x0c3ffffff8000007 0x8187ffffff000000

def z814 : W := mkw 0xadb906b006f80580 0x55b720d600df00b0 0x2fff07e007fc07c0 0x65ffe0fc00ff80f8

def z815 : W := mkw 0x29ba06d804800100 0x053740db00900020 0x2dff07fc070001c4 0x05bfe0ff80e00038

def z816 : W := mkw 0x689a07dbb0000000 0x0d1340fb76000000 0x041f07fff8000007 0x8083e0ffff000000

def z817 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x05ef67fff8000007 0x80bdecffff000000

def z818 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0x25df07fc071c07c4 0x04bbe0ff80e380f8

def z819 : W := mkw 0x0044e903d1034070 0x80089d207a20680e 0xd000f803f803c03b 0x9a001f007f007807

def z820 : W := mkw 0x620207fff8244f7a 0x8c4040ffff0489ef 0x340007fff80007ff 0x868000ffff0000ff

def z821 : W := mkw 0x9cd893162b162ae9 0x339b1262c562c55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z822 : W := mkw 0xafbb06fc46fc4790 0x55f760df88df88f2 0x6fff67fdc7fdc7c5 0x6dffecffb8ffb8f8

def z823 : W := mkw 0x99fdfd8307dbb160 0xb33fbfb060fb762c 0xefffffe3c7fff9c3 0x7dfffffc78ffff38

def z824 : W := mkw 0xd9fdf80197dbb000 0x3b3fbf0032fb7600 0xcbfff801c7fff801 0x797fff0038ffff00

def z825 : W := mkw 0x0165ed8300489000 0x002cbdb060091200 0xcfffffe3c0fff803 0x79fffffc781fff00

def z826 : W := mkw 0x860100244ffffefb 0x30c0200489ffffdf 0xf200000007fffff8 0x7e40000000ffffff

def z827 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x8ffffffff81e3807 0xd1ffffffff03c700

def z828 : W := mkw 0x79feffdbb5830160 0x8f3fdffb76b0602c 0xbfffffffff0207ff 0xd7ffffffffe040ff

def z829 : W := mkw 0xfb2f6ce9d4e8d512 0x5f65ed9d3a9d1aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z830 : W := mkw 0x5166fdcbb0000000 0x0a2cdfb976000000 0x0dfffffff8000007 0x81bfffffff000000

def z831 : W := mkw 0x99f9d00007dbb000 0x333f3a0000fb7600 0xcbff000007fff800 0x797fe00000ffff00

def z832 : W := mkw 0x79feffdbb0000160 0x8f3fdffb7600002c 0x2dfffffff80001c7 0x85bfffffff000038

def z833 : W := mkw 0x0202006cd8244e1a 0x0040400d9b0489c3 0x1000001c3800063c 0x82000003870000c7

def z834 : W := mkw 0x8693027c06fc0780 0x50d2604f80df80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z835 : W := mkw 0x0492025c02140280 0x0092404b80428050 0x2fff07fc071c07c4 0x45ffe0ff80e380f8

def z836 : W := mkw 0x9bfad06cdfb76e1a 0x337f5a0d9bf6edc3 0x15c000ffff00063f 0x82b8001fffe000c7

def z837 : W := mkw 0x5044f903b1022061 0x0a089f207620440c 0x0000f803f8000003 0x80001f007f000000

def z838 : W := mkw 0xab2b04ec04ec0700 0x5565609d809d80e0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z839 : W := mkw 0x04d093162b162ae9 0x009a1262c562c55d 0xb3d01f1c3f1e3ffc 0xd67a03e387e3c7ff

def z840 : W := mkw 0x69be2fdbb0000000 0x0d37c5fb76000000 0x0dfffffff8000007 0x81bfffffff000000

def z841 : W := mkw 0x0367edcf9dcf9b6a 0x806cfdb9f3b9f36d 0x21df1f1c3f1c39c4 0x843be3e387e38738

def z842 : W := mkw 0x016085a245a24570 0x002c10b448b448ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z843 : W := mkw 0x0006284890000000 0x0000c50912000000 0x042f60fff8000007 0x8085ec1fff000000

def z844 : W := mkw 0xafbb06fc4efc4f9a 0x55f760df89df89f3 0x3fff07fc07fc07fc 0x67ffe0ff80ff80ff

def z845 : W := mkw 0xadbb06d806d80180 0x55b760db00db0030 0x2fff07fc07fc01c4 0x65ffe0ff80ff8038

def z846 : W := mkw 0x989d380006d9b000 0x3313a70000db3600 0x401f180000fdf800 0x2803e300001fbf00

def z847 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0xefffff0007ffffc0 0x7dffffe000fffff8

def z848 : W := mkw 0x0203006c486c4e18 0x0040600d890d89c3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z849 : W := mkw 0x0005280005cb9000 0x0000a50000b97200 0xca3ff80007fff800 0x7947ff0000ffff00

def z850 : W := mkw 0x7bf9d7b7686cde1a 0x0f7f3af6ed0d9bc3 0xd3c0070000fffe38 0x7a7800e0001fffc7

def z851 : W := mkw 0x09b804a004a00500 0x01370094009400a0 0x2fff07e007e007c0 0x65ffe0fc00fc00f8

def z852 : W := mkw 0x98ddb80007dbb000 0x331bb70000fb7600 0xcbdf980007fff800 0x797bf30000ffff00

def z853 : W := mkw 0xfdfeffdbb79221e1 0x5fbfdffb76f2443c 0x2dffffffff0001c7 0x85bfffffffe00038

def z854 : W := mkw 0x004085a341224570 0x800810b4682448ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z855 : W := mkw 0x29ba06d800000000 0x053740db00000000 0x2fff07fc070007c4 0x45ffe0ff80e000f8

def z856 : W := mkw 0x79feffdbb1020060 0x0f3fdffb7620400c 0x9dfffffff802003f 0x93bfffffff004007

def z857 : W := mkw 0xafbb46fc06fd0780 0x55f768df80dfa0f0 0x6fff67fc07fdc7c4 0x6dffecff80ffb8f8

def z858 : W := mkw 0x989d38000258b000 0x3313a700004b1600 0x403f780000fdf800 0x2807ef00001fbf00

def z859 : W := mkw 0x789e3ed9b0000000 0x0f13c7db36000000 0x001f18fdf8000005 0x8003e31fbf000000

def z860 : W := mkw 0x5006684990000000 0x0a00cd0932000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z861 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x003ff8fff8000007 0x8007ff1fff000000

def z862 : W := mkw 0x7b2f6ce9d4e9d512 0x8f65ed9d3a9d3aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z863 : W := mkw 0xfdfdff9327dbb0e1 0x3fbfbff264fb761c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z864 : W := mkw 0x79be7ed9b0000000 0x0f37cfdb36000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z865 : W := mkw 0xafbb06dc025c0280 0x55f760db804b8050 0x2fff07fc071c07c4 0x45ffe0ff80e380f8

def z866 : W := mkw 0x79feffdbb1032000 0x2f3fdffb76206400 0x0dfffffff8000007 0x81bfffffff000000

def z867 : W := mkw 0x292a04e804a00500 0x0525409d009400a0 0x2fef07e007e007c0 0x65fde0fc00fc00f8

def z868 : W := mkw 0x9d2d6b162ccd9ae9 0x33a5ad62c599b35d 0x742f671e38e1c7fe 0xae85ece3c71c38ff

def z869 : W := mkw 0x98ddb800035ab000 0x331bb700006b5600 0xcbfff80007fff800 0x797fff0000ffff00

def z870 : W := mkw 0x0002004890000000 0x0000400912000000 0x0c3f00fff8000007 0x8187e01fff000000

def z871 : W := mkw 0x860100244a7cde9a 0x50c02004894f9bd3 0xd200000000fffe38 0x7a400000001fffc7

def z872 : W := mkw 0x0044f903f903f87b 0x80089f207f207f0f 0xd000f803f803f83b 0x9a001f007f007f07

def z873 : W := mkw 0x79feffdbb5830000 0x0f3fdffb76b06000 0x0dffffffff000007 0x81bfffffffe00000

def z874 : W := mkw 0x0006284890000000 0x0000c50912000000 0x003f78fdf8000005 0x8007ef1fbf000000

def z875 : W := mkw 0x9e9f3a5cba5cba8b 0x33d3e74b974b9751 0x001f181c381c3804 0x8003e30387038700

def z876 : W := mkw 0x00052800035ab000 0x0000a500006b5600 0xca3ff80007fff800 0x7947ff0000ffff00

def z877 : W := mkw 0x1044f902f903f87b 0x22089f205f207f0f 0xd000f803f803f83b 0x9a001f007f007f07

def z878 : W := mkw 0x01266cc990000000 0x0024cd9932000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z879 : W := mkw 0x0005280090489000 0x0000a50012091200 0xca3ff803f8fff803 0xf947ff007f1fff00

def z880 : W := mkw 0xf9fdff9327dbb000 0x3f3fbff264fb7600 0xcfffffe3c7fff803 0x79fffffc78ffff00

def z881 : W := mkw 0x0006284890009000 0x0000c50912001200 0xcc3ff8fff803f807 0x9987ff1fff007f00

def z882 : W := mkw 0x79feffdbb000b000 0x2f3fdffb76001600 0x0dfffffff8003807 0x81bfffffff000700

def z883 : W := mkw 0x7e9f3a5cba5cba8b 0x0fd3e74b974b9751 0x001f181c381c3804 0x8003e30387038700

def z884 : W := mkw 0x012005a344a04570 0x802400b4689408ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z885 : W := mkw 0xadbb06dc06dc0280 0x15b760db80db8050 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z886 : W := mkw 0x8db9021006d80080 0x11b7204200db0010 0x2bff070007fc01c0 0x657fe0e000ff8038

def z887 : W := mkw 0x7046ffdbb0000000 0x0e08dffb76000000 0x0c3ffffff8000007 0x8187ffffff000000

def z888 : W := mkw 0x0202016ed8244e7a 0x0040402ddb0489cf 0x340007fff80007ff 0x868000ffff0000ff

def z889 : W := mkw 0x780e284890000000 0x0f01c50912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z890 : W := mkw 0x269306fc027c0780 0x44d260df804f80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z891 : W := mkw 0x820100244a7cfe1a 0x30402004894f9fc3 0xd200000000fffe38 0x7a400000001fffc7

def z892 : W := mkw 0x99fdf90227dbb061 0x333fbf2044fb760c 0xcbfff80007fff800 0x797fff0000ffff00

def z893 : W := mkw 0x820100244efcde1a 0x1040200489df9bc3 0xd200000007fffe38 0x7a40000000ffffc7

def z894 : W := mkw 0x1044f9022103b061 0x22089f204420760c 0xc000f8000003f800 0x18001f0000007f00

def z895 : W := mkw 0x992d680004c99000 0x3325ad0000993200 0xc22f600000fff800 0x7845ec00001fff00

def z896 : W := mkw 0x79feffdbb0000060 0x0f3fdffb7600000c 0x3dfffffff80007ff 0x87bfffffff0000ff

def z897 : W := mkw 0x049012142b162ae9 0x009202428562c55d 0xbfd01f1c3f1e3ffc 0xd7fa03e387e3c7ff

def z898 : W := mkw 0x0160c5a345a34570 0x802c18b468b468ae 0xfff0ffe3c7fffffb 0x7ffe1ffc78ffffff

def z899 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0xc03ff80000fff800 0x3807ff00001fff00

def z900 : W := mkw 0x29ba06d890000000 0x053740db12000000 0x0dff07fff8000007 0x81bfe0ffff000000

def z901 : W := mkw 0xadba06f806b00580 0x55b740df00d600b0 0x2fff07fc07e007c4 0x65ffe0ff80fc00f8

def z902 : W := mkw 0x99bd680007dbb000 0x3337ad0000fb7600 0xcbff600007fff800 0x797fec0000ffff00

def z903 : W := mkw 0x00072848d848d81a 0x0000e5091b091b03 0xde3ff8fff8fff83f 0xfbc7ff1fff1fff07

def z904 : W := mkw 0x89b9000006d89000 0x1137200000db1200 0xcbff000007fff800 0x797fe00000ffff00

def z905 : W := mkw 0x0165e80000489000 0x002cbd0000091200 0xcbfff80000fff800 0x797fff00001fff00

def z906 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0x41ff780007fdf800 0x283fef0000ffbf00

def z907 : W := mkw 0x99bd380007dbb000 0x3337a70000fb7600 0xcbff180007fff800 0x797fe30000ffff00

def z908 : W := mkw 0x7cd893162b162ae9 0x0f9b1262c562c55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z909 : W := mkw 0x989d38000258b000 0x3313a700004b1600 0xc21f180000fff800 0x7843e300001fff00

def z910 : W := mkw 0xadba06dc06940380 0x55b740db80d28070 0x2fff07fc071c07c4 0x45ffe0ff80e380f8

def z911 : W := mkw 0x4202016ff8244e1a 0x0840402dff0489c3 0x140000fff800063f 0x8280001fff0000c7

def z912 : W := mkw 0x8c990214025c0280 0x11932042804b8050 0x2fdf071c071c07c4 0x45fbe0e380e380f8

def z913 : W := mkw 0xfdfeffdbb79320e1 0x3fbfdffb76f2641c 0x2dffffffff0001c7 0x85bfffffffe00038

def z914 : W := mkw 0xadb8069006900180 0x55b700d200d20030 0x29ff0700070001c0 0x053fe0e000e00038

def z915 : W := mkw 0x79feffdbb4810000 0x0f3fdffb76902000 0x4dfffffff8e1c007 0xa9bfffffff1c3800

def z916 : W := mkw 0x60d6bfdbb0000000 0x0c1ad7fb76000000 0x0dfffffff8000007 0x81bfffffff000000

def z917 : W := mkw 0x04d093162b162ae9 0x009a1262c562c55d 0xbff0ffffff1e3fff 0xd7fe1fffffe3c7ff

def z918 : W := mkw 0x820100244fffff7a 0xb040200489ffffef 0xf200000007fffff8 0x7e40000000ffffff

def z919 : W := mkw 0x6166efdbb0000000 0x0c2cddfb76000000 0x0dfffffff8000007 0x81bfffffff000000

def z920 : W := mkw 0x0607286cd86cdf9a 0x40c0e50d9b0d9bf3 0xfe3ff8fff8ffffff 0xffc7ff1fff1fffff

def z921 : W := mkw 0x99fdfc8007dbb100 0x333fbf9000fb7620 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z922 : W := mkw 0x0005280000489000 0x0000a50000091200 0xde3ff80200fffe3a 0x7bc7ff00401fffc7

def z923 : W := mkw 0xbfbb16fc06fc2780 0x77f762df80df84f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z924 : W := mkw 0x02010024496ffe1a 0x20402004892dffc3 0xd200000000fffe38 0x7a400000001fffc7

def z925 : W := mkw 0x02010024486cde1a 0x00402004890d9bc3 0x5000000000e1c638 0x2a000000001c38c7

def z926 : W := mkw 0x59fef94bb0000000 0x0b3fdf2976000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z927 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x2fffffffff0007c7 0xc5ffffffffe000f8

def z928 : W := mkw 0xefbb06fcb6fc0780 0x5df760df96df80f0 0x2fff07fc3ffc07c4 0xe5ffe0ff87ff80f8

def z929 : W := mkw 0x0160c12245a34470 0x002c182448b4688e 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z930 : W := mkw 0x04d6bb5ab31220e1 0x009ad76b5662441c 0x2dffffffff0001c7 0x85bfffffffe00038

def z931 : W := mkw 0x99fdf80006d9b000 0x333fbf0000db3600 0x49fff80000fdf800 0x293fff00001fbf00

def z932 : W := mkw 0xf92f6ce9d4e9d510 0xbf25ed9d3a9d3aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z933 : W := mkw 0x992d680006d9b000 0x3325ad0000db3600 0x402f600000fdf800 0x2805ec00001fbf00

def z934 : W := mkw 0xafbb06fc0efc9f8a 0x55f760df81df93f1 0x2fff07fc07fc3fc4 0x65ffe0ff80ff87f8

def z935 : W := mkw 0x19fdf800035ab000 0x033fbf00006b5600 0xcbfff80007fff800 0x797fff0000ffff00

def z936 : W := mkw 0x0040c12341234470 0x800818246824688e 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z937 : W := mkw 0x012004a045a34570 0x8024009408b468ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z938 : W := mkw 0xadb9069006d80180 0x55b720d200db0030 0x21ef070007e001c0 0x243de0e000fc0038

def z939 : W := mkw 0x292e2cc890000000 0x0525c59912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z940 : W := mkw 0x980d280007dbb000 0x3301a50000fb7600 0xc20f000007fff800 0x7841e00000ffff00

def z941 : W := mkw 0x04d0d3172b162ae9 0x009a1a62e562c55d 0xbfd0ff1fff1e3fff 0xd7fa1fe3ffe3c7ff

def z942 : W := mkw 0x0202016fd8244e7a 0x8040402dfb0489cf 0x140000fff800063f 0x8280001fff0000c7

def z943 : W := mkw 0x9dfdf80007dbb0e1 0x33bfbf0000fb761c 0xebfff80007fff9c0 0x7d7fff0000ffff38

def z944 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0xefffe7fc07ffc7c4 0x7dfffcff80fff8f8

def z945 : W := mkw 0x996de80007dbb000 0x332dbd0000fb7600 0xcbefe00007fff800 0x797dfc0000ffff00

def z946 : W := mkw 0x049013162a142ae9 0x00920262c542855d 0x3fd01f1e3f1c3ffe 0xc7fa03e3c7e387ff

def z947 : W := mkw 0xafbb06dc06dc0380 0x55f760db80db8070 0x2bff071c07fc01c4 0x657fe0e380ff8038

def z948 : W := mkw 0xafbb16fc26fc2781 0x55f762df84df84f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z949 : W := mkw 0x99fdf90207dbb060 0x333fbf2040fb760c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z950 : W := mkw 0x0006284890000000 0x0000c50912000000 0xce3ff8fff8e3c007 0xf9c7ff1fff1c7800

def z951 : W := mkw 0x0202006cd8244e1a 0x0040400d9b0489c3 0x1c1098fff800063f 0x8382131fff0000c7

def z952 : W := mkw 0x060100244a7cfe9b 0x00c02004894f9fd3 0xd200000000fffe38 0x7a400000001fffc7

def z953 : W := mkw 0x0602027cf8244e9b 0x00c0404f9f0489d3 0x140000fff800063f 0x8280001fff0000c7

def z954 : W := mkw 0x99fdf80006d89000 0x133fbf0000db1200 0xcbfff80007fff800 0x797fff0000ffff00

def z955 : W := mkw 0x860100244efc4f9a 0x50c0200489df89f3 0x3200000007fc07f8 0x6640000000ff80ff

def z956 : W := mkw 0x0166edcb95830160 0x802cddb972b0602c 0x2dffffffff0001c7 0x85bfffffffe00038

def z957 : W := mkw 0x5044f903f903d87a 0x8a089f207f207b0f 0xd000f803f803f83b 0x9a001f007f007f07

def z958 : W := mkw 0x89fdb80007dab000 0x113fb70000fb5600 0xcbfff80007fff800 0x797fff0000ffff00

def z959 : W := mkw 0xafbb06f806f80580 0x55f760df00df00b0 0x2fef07e007e007c0 0x65fde0fc00fc00f8

def z960 : W := mkw 0x0046e94b90000000 0x0008dd2972000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z961 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0xc3df180007fff800 0x787be30000ffff00

def z962 : W := mkw 0xadb9069406dc0380 0x55b720d280db8070 0x2fff071c07fc07c4 0x65ffe0e380ff80f8

def z963 : W := mkw 0x0045a800014a9000 0x0008b50000295200 0xcbfff80007fff800 0x797fff0000ffff00

def z964 : W := mkw 0xb9fdfc8007dbb100 0x773fbf9000fb7620 0xcbfff80007fff800 0x797fff0000ffff00

def z965 : W := mkw 0x79feffdbb313b000 0x2f3fdffb76627600 0xcfffffffff1ff807 0xd9ffffffffe3ff00

def z966 : W := mkw 0xafbb46fd06fc0780 0x55f768dfa0df80f0 0x2fff67fdc7fc07c5 0x65ffecffb8ff80f8

def z967 : W := mkw 0x99fdfd8307dbb160 0xb33fbfb060fb762c 0xffffff0207fffffa 0x7fffffe040ffffff

def z968 : W := mkw 0x69fa97dbb0000000 0x0d3f52fb76000000 0x0dff9ffff8000007 0x81bff3ffff000000

def z969 : W := mkw 0x99fdf90307dbb000 0x333fbf2060fb7600 0xcbfff803c7fff803 0x797fff0078ffff00

def z970 : W := mkw 0x02010024496fde7a 0x80402004892dfbcf 0xd200000000fffe38 0x7a400000001fffc7

def z971 : W := mkw 0x0166e84890000000 0x002cdd0912000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z972 : W := mkw 0xafbb06fc46fcd792 0x55f760df88df9af2 0x6fff07fc07fdc7c4 0x6dffe0ff80ffb8f8

def z973 : W := mkw 0x02d2937ef8244e1a 0x005a526fdf0489c3 0x1dd09ffff800063f 0x83ba13ffff0000c7

def z974 : W := mkw 0xafbb06f806f80580 0x55f760df00df00b0 0x2dff07fc07e001c4 0x25bfe0ff80fc0038

def z975 : W := mkw 0x02052824486cde1a 0x0040a504890d9bc3 0xd200f80000fffe38 0x7a401f00001fffc7

def z976 : W := mkw 0x7dfeffdbb2102081 0x0fbfdffb76420410 0x0dfffffff8000007 0x81bfffffff000000

def z977 : W := mkw 0x100538000048b000 0x2200a70000091600 0xca3ff80000fff800 0x7947ff00001fff00

def z978 : W := mkw 0x9dfdfa1007dbb080 0x33bfbf4200fb7610 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z979 : W := mkw 0xadf8d793279321e1 0xd5bf1af264f2643c 0x21c00700070001c0 0x043800e000e00038

def z980 : W := mkw 0xf9fdff9327dbb000 0x3f3fbff264fb7600 0xcfffff1e3ffff806 0xf9ffffe3c7ffff00

def z981 : W := mkw 0x0165ed8305cb9160 0x802cbdb060b9722c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z982 : W := mkw 0x260206fc48244f9a 0x44c040df890489f3 0x340007fc000007fc 0x068000ff800000ff

def z983 : W := mkw 0x79feffdbb1020000 0x0f3fdffb76204000 0x8fffffffff020007 0xd1ffffffffe04000

def z984 : W := mkw 0x2fba06fc02340780 0x45f740df804680f0 0x2fff07fc071c07c4 0x45ffe0ff80e380f8

def z985 : W := mkw 0x820100244cecdf1a 0x50402004899d9be3 0xd200000000fffe38 0x7a400000001fffc7

def z986 : W := mkw 0x5044f903b1030060 0x8a089f207620600c 0x0000f803f8000003 0x80001f007f000000

def z987 : W := mkw 0x78defb5bb0000000 0x0f1bdf6b76000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z988 : W := mkw 0x0125280004c89000 0x0024a50000991200 0xcbfff80007fff800 0x797fff0000ffff00

def z989 : W := mkw 0x1044f90341034070 0x82089f206820680e 0xd000f803c003c03b 0x1a001f0078007807

def z990 : W := mkw 0x99fdfd8307dbb000 0x333fbfb060fb7600 0xcbffff0007fff800 0x797fffe000ffff00

def z991 : W := mkw 0x0001000000489000 0x0000200000091200 0xca3f000000fff800 0x7947e000001fff00

def z992 : W := mkw 0x860100244fffdffa 0xd0c0200489fffbff 0xf200000007fffff8 0x7e40000000ffffff

def z993 : W := mkw 0x049002140b162ae9 0x009200428162c55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z994 : W := mkw 0x0006284890000000 0x0000c50912000000 0x8e3ff8fff81e3807 0xd1c7ff1fff03c700

def z995 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0xcffff8e3c7fff803 0x79ffff1c78ffff00

def z996 : W := mkw 0x2dba06fc06b40780 0x05b740df80d680f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z997 : W := mkw 0xd9fdfd83b7dbb000 0x3b3fbfb076fb7600 0xcfffffe3fffff803 0xf9fffffc7fffff00

def z998 : W := mkw 0x9dfdfa1027dbb081 0x33bfbf4204fb7610 0xcbfff80007fff800 0x797fff0000ffff00

def z999 : W := mkw 0xafbb06dc06dc0380 0x55f760db80db8070 0x2fdf071c071c07c4 0x45fbe0e380e380f8

def z1000 : W := mkw 0x99fdf8000258b000 0x333fbf00004b1600 0xcbfff80000fff800 0x797fff00001fff00

def z1001 : W := mkw 0x04910214025c0280 0x00922042804b8050 0x2fff071c07fc07c4 0x65ffe0e380ff80f8

def z1002 : W := mkw 0x8001000007dbb000 0x3000200000fb7600 0xca3f000007fff800 0x7947e00000ffff00

def z1003 : W := mkw 0x99fdfb1227dbb000 0x333fbf6244fb7600 0xcbffff0007fff800 0x797fffe000ffff00

def z1004 : W := mkw 0x99bd380006d8b000 0x3337a70000db1600 0xcbfff80007fff800 0x797fff0000ffff00

def z1005 : W := mkw 0x79be3fdbb0000000 0x0f37c7fb76000000 0x0dff1ffff8000007 0x81bfe3ffff000000

def z1006 : W := mkw 0x0005280000489000 0x0000a50000091200 0xce3ff81e38fff806 0xf9c7ff03c71fff00

def z1007 : W := mkw 0x012045a344a14570 0x802408b4689428ae 0x7fe067e3c7e1c7fb 0x6ffc0cfc78fc38ff

def z1008 : W := mkw 0x99fdfc8007dbb000 0x333fbf9000fb7600 0xcfffffe007fff800 0x79fffffc00ffff00

def z1009 : W := mkw 0xf9fdff9327dbb160 0xbf3fbff264fb762c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z1010 : W := mkw 0x872304ec06fc0780 0x50e4609d80df80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1011 : W := mkw 0xafbb06fc0efc0f88 0x55f760df81df81f1 0xbfff07fc07fe3ffc 0x77ffe0ff80ffc7ff

def z1012 : W := mkw 0x60062fdbb0000000 0x0c00c5fb76000000 0x042f67fff8000007 0x8085ecffff000000

def z1013 : W := mkw 0xafbb06fc0efc2f89 0x55f760df81df85f1 0x2fff07fc07fc3fc4 0x65ffe0ff80ff87f8

def z1014 : W := mkw 0x69fac7dbb0000000 0x0d3f58fb76000000 0x0dffe7fff8000007 0x81bffcffff000000

def z1015 : W := mkw 0x3646fefc0127b780 0x66c8dfdf8024f6f0 0xe400fffc0003ffc4 0x1c801fff80007ff8

def z1016 : W := mkw 0x0040812245a34570 0x8008102448b468ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1017 : W := mkw 0x220204ecd8244f1a 0x4440409d9b0489e3 0x140000fff800063f 0x8280001fff0000c7

def z1018 : W := mkw 0x620204edd8244e1a 0x0c40409dbb0489c3 0x140000fff800063f 0x8280001fff0000c7

def z1019 : W := mkw 0x8db906b406fc0780 0x11b720d680df80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1020 : W := mkw 0xafbb06dc06dc0380 0x55f760db80db8070 0x2dff07fc071c01c4 0x05bfe0ff80e38038

def z1021 : W := mkw 0x79fad7dbb0000000 0x0f3f5afb76000000 0x0dff07fff8000007 0x81bfe0ffff000000

def z1022 : W := mkw 0x1165f80005cbb000 0x222cbf0000b97600 0xcbfff80007fff800 0x797fff0000ffff00

def z1023 : W := mkw 0x0046a94a91020060 0x0008d5295220400c 0xbfffffffff0207ff 0xd7ffffffffe040ff

def z1024 : W := mkw 0xfdfeffdbb2100080 0x5fbfdffb76420010 0x0dfffffff8000007 0x81bfffffff000000

def z1025 : W := mkw 0x2c9a025c02140280 0x0593404b80428050 0x2fdf071c071c07c4 0x45fbe0e380e380f8

def z1026 : W := mkw 0xafbb06fc46fc4790 0x55f760df88df88f2 0xffff07fc07ffc7fc 0x7fffe0ff80fff8ff

def z1027 : W := mkw 0x89f9d00007db2000 0x113f3a0000fb6400 0xcbfff80007fff800 0x797fff0000ffff00

def z1028 : W := mkw 0x0362c5efdda74f7a 0x806c58bdfbb4e9ef 0x35c007ffff0007ff 0x86b800ffffe000ff

def z1029 : W := mkw 0x5044f903f103f070 0xaa089f207e207e0e 0xd000f803f803f83b 0x9a001f007f007f07

def z1030 : W := mkw 0x79fefcc990000000 0x0f3fdf9932000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z1031 : W := mkw 0x0602006cd8244f9a 0x40c0400d9b0489f3 0x340000fff80007ff 0x8680001fff0000ff

def z1032 : W := mkw 0x1046f8489103b000 0x2208df0912207600 0xcc3ff8fff803f807 0x9987ff1fff007f00

def z1033 : W := mkw 0x19fcff9320000000 0x033f9ff264000000 0x0dfffffff8000007 0x81bfffffff000000

def z1034 : W := mkw 0x78debfdbb0000000 0x0f1bd7fb76000000 0x0ddf9ffff8000007 0x81bbf3ffff000000

def z1035 : W := mkw 0x00062dcb90000000 0x0000c5b972000000 0x0c3ffffff8000007 0x8187ffffff000000

def z1036 : W := mkw 0x0005280000489000 0x0000a50000091200 0xc22f600000fff800 0x7845ec00001fff00

def z1037 : W := mkw 0x06d193366b7efefb 0x00da3266cd6fdfdf 0xf3c0070007fffff8 0x7e7800e000ffffff

def z1038 : W := mkw 0x19fdf800014bb000 0x233fbf0000297600 0xcbfff80000fff800 0x797fff00001fff00

def z1039 : W := mkw 0x79feffdbb0019000 0x2f3fdffb76003200 0x4dfffffff801c007 0x89bfffffff003800

def z1040 : W := mkw 0x79be7fdbb0000000 0x0f37cffb76000000 0x043f7ffff8000007 0x8087efffff000000

def z1041 : W := mkw 0x79feffdbb1022000 0x0f3fdffb76204400 0x8dfffffff8023807 0x91bfffffff004700

def z1042 : W := mkw 0x79be6fdbb0000000 0x0f37cdfb76000000 0x0dff67fff8000007 0x81bfecffff000000

def z1043 : W := mkw 0xf9feffdbb7932160 0xbf3fdffb76f2642c 0x2dffffffff0001c7 0x85bfffffffe00038

def z1044 : W := mkw 0x79feffdbb5830160 0x8f3fdffb76b0602c 0xefffffffffe3c1c7 0xfdfffffffffc7838

def z1045 : W := mkw 0x2602027cd8244e9a 0x44c0404f9b0489d3 0x140000fff800063f 0x8280001fff0000c7

def z1046 : W := mkw 0xffbb16fc26fc0780 0x5ff762df84df80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1047 : W := mkw 0x8899000007dbb000 0x3113200000fb7600 0xc21f000007fff800 0x7843e00000ffff00

def z1048 : W := mkw 0x79fefed9b0000000 0x0f3fdfdb36000000 0x09fff8fdf8000005 0x813fff1fbf000000

def z1049 : W := mkw 0x0044e9034103d070 0x80089d2068207a0e 0xd000f803c003f83b 0x1a001f0078007f07

def z1050 : W := mkw 0xafbb06fcdefc4f9a 0x55f760df9bdf89f3 0xbfff9ffffffe3fff 0xf7fff3ffffffc7ff

def z1051 : W := mkw 0x060100244ffffffb 0x80c0200489ffffff 0xf200000007fffff8 0x7e40000000ffffff

def z1052 : W := mkw 0xae9b06fc027c0780 0x55d360df804f80f0 0x2fdf07fc071c07c4 0x45fbe0ff80e380f8

def z1053 : W := mkw 0x4006294bb0000000 0x0800c52976000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1054 : W := mkw 0x99fdf80097dbb000 0x333fbf0012fb7600 0xcbfff803fffff803 0xf97fff007fffff00

def z1055 : W := mkw 0xbe9f3a5c9a5cba8a 0x77d3e74b934b9751 0x001f181c381c3804 0x8003e30387038700

def z1056 : W := mkw 0x79feffdbb1030060 0x8f3fdffb7620600c 0x0dfffffff8000007 0x81bfffffff000000

def z1057 : W := mkw 0x0160c4a045a34510 0x002c189408b468a2 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1058 : W := mkw 0x796eedcb90000000 0x0f2dddb972000000 0x0dfffffff8000007 0x81bfffffff000000

def z1059 : W := mkw 0x00963a58b0000000 0x0012c74b16000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1060 : W := mkw 0x89f9900007dbb000 0x313f320000fb7600 0xcbff980007fff800 0x797ff30000ffff00

def z1061 : W := mkw 0xafbb06fc46fc4790 0x55f760df88df88f2 0x3fff07ffc7fc07ff 0x67ffe0fff8ff80ff

def z1062 : W := mkw 0x14d0d3162b172ae9 0x229a1a62c562e55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1063 : W := mkw 0x020100244b7efe1a 0x00402004896fdfc3 0xd200000007fffe38 0x7a40000000ffffc7

def z1064 : W := mkw 0x1045f80000489000 0x0208bf0000091200 0xca3ff80000fff800 0x7947ff00001fff00

def z1065 : W := mkw 0x02010024486cde1a 0x00402004890d9bc3 0xda20e00000fffe38 0x7b441c00001fffc7

def z1066 : W := mkw 0x19fefb5ab0000000 0x033fdf6b56000000 0x0dfffffff8000007 0x81bfffffff000000

def z1067 : W := mkw 0x79feffdbb1020060 0x0f3fdffb7620400c 0x2dffffffff0001c7 0x85bfffffffe00038

def z1068 : W := mkw 0x99fdfa1007dbb000 0x333fbf4200fb7600 0xcfffff1c07fff804 0x79ffffe380ffff00

def z1069 : W := mkw 0x189d380000489000 0x0313a70000091200 0xca3ff80000fff800 0x7947ff00001fff00

def z1070 : W := mkw 0x192d680000489000 0x0325ad0000091200 0xca3ff80000fff800 0x7947ff00001fff00

def z1071 : W := mkw 0x7dfeffdbb79321e1 0x8fbfdffb76f2643c 0x2dffffffff0001c7 0x85bfffffffe00038

def z1072 : W := mkw 0xf9feffdbb793b000 0x3f3fdffb76f27600 0xcdffffffff03f807 0x99bfffffffe07f00

def z1073 : W := mkw 0x06972a5c9a5c9a8a 0x00d2e54b934b9351 0x001f181c381c3804 0x8003e30387038700

def z1074 : W := mkw 0x00d091060b162a68 0x001a1220c162c54d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1075 : W := mkw 0x820100244cedde1a 0x30402004899dbbc3 0xd200000000fffe38 0x7a400000001fffc7

def z1076 : W := mkw 0x220206fcd8244e1a 0x044040df9b0489c3 0x140007fff800063f 0x828000ffff0000c7

def z1077 : W := mkw 0x1044f9020103b060 0x22089f204020760c 0xd000f8020003f83a 0x1a001f0040007f07

def z1078 : W := mkw 0x99fdff9327dbb000 0x333fbff264fb7600 0xcffffffffffff807 0xf9ffffffffffff00

def z1079 : W := mkw 0x0160c5a344a04510 0x002c18b4689408a2 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1080 : W := mkw 0x99fdfd8307dbb060 0x333fbfb060fb760c 0xffffffe3c7fffffb 0x7ffffffc78ffffff

def z1081 : W := mkw 0xf9feffdbb4800100 0x5f3fdffb76900020 0x0dfffffff8000007 0x81bfffffff000000

def z1082 : W := mkw 0x0044b902b9022869 0x000897205720450d 0x9000f803f802383b 0x92001f007f004707

def z1083 : W := mkw 0xafbb46fd46fd4790 0xd5f768dfa8dfa8f2 0xffffe7ffc7ffc7ff 0x7ffffcfff8fff8ff

def z1084 : W := mkw 0x02010024496ede7a 0x00402004892ddbcf 0xf200000007fffff8 0x7e40000000ffffff

def z1085 : W := mkw 0x60062cc990000000 0x0c00c59932000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1086 : W := mkw 0x79feffdbb583b000 0x2f3fdffb76b07600 0xcfffffffffe3f807 0xf9fffffffffc7f00

def z1087 : W := mkw 0x012044a144a14510 0x80240894289428a2 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1088 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0xafff9ffc07fe3fc4 0x75fff3ff80ffc7f8

def z1089 : W := mkw 0x0243916e296e2e69 0x0048722dc52dc5cd 0x9e3f98fe38fe3e3e 0xf3c7f31fc71fc7c7

def z1090 : W := mkw 0xf9fdfa1027dbb000 0x3f3fbf4204fb7600 0xcbfff80007fff800 0x797fff0000ffff00

def z1091 : W := mkw 0x78deffdbb0000000 0x0f1bdffb76000000 0x041ffffff8000007 0x8083ffffff000000

def z1092 : W := mkw 0x060207fff8244ffb 0x80c040ffff0489ff 0x340007fff80007ff 0x868000ffff0000ff

def z1093 : W := mkw 0x00d0931629060a68 0x001a1262c520c14d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1094 : W := mkw 0x04d0d3162b172ae9 0x009a1a62c562e55d 0xffd0ff1e3f1ffffe 0xdffa1fe3c7e3ffff

def z1095 : W := mkw 0x39fefed890000000 0x073fdfdb12000000 0x0dfffffff8000007 0x81bfffffff000000

def z1096 : W := mkw 0x0602027cd8244e9a 0x00c0404f9b0489d3 0x340007fff80007ff 0x868000ffff0000ff

def z1097 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0xc3ef600007fff800 0x787dec0000ffff00

def z1098 : W := mkw 0x04d092140b162a88 0x009a12428162c551 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1099 : W := mkw 0x789e3a58b0000000 0x0f13c74b16000000 0x041f18fff8000007 0x8083e31fff000000

def z1100 : W := mkw 0x04d0d3172b172ae9 0x809a1a62e562e55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1101 : W := mkw 0xae9b025c025c0280 0x55d3604b804b8050 0x21df071c071c01c4 0x043be0e380e38038

def z1102 : W := mkw 0x8005280004c99000 0x3000a50000993200 0xca3ff80000fff800 0x7947ff00001fff00

def z1103 : W := mkw 0x79feffdbb5830060 0x0f3fdffb76b0600c 0xffffffffffe3c7ff 0xfffffffffffc78ff

def z1104 : W := mkw 0x0160d5a365a36571 0x802c1ab46cb46cae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1105 : W := mkw 0x09bd280000489000 0x0137a50000091200 0xcbfff80000fff800 0x797fff00001fff00

def z1106 : W := mkw 0x02010024486c4e1a 0x00402004890d89c3 0x1200000000fc0638 0x62400000001f80c7

def z1107 : W := mkw 0x044081060b162ae9 0x00881020c162c55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1108 : W := mkw 0x02010024486cde1a 0x00402004890d9bc3 0x4000000000fdf800 0x28000000001fbf00

def z1109 : W := mkw 0x020204ecd8244f1a 0x0040409d9b0489e3 0x340007fff80007ff 0x868000ffff0000ff

def z1110 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0x23df071c07fc07c4 0x647be0e380ff80f8

def z1111 : W := mkw 0x0243c16f416f4670 0x8048782de82de8ce 0xde3fe0ffc0ffc63f 0x7bc7fc1ff81ff8c7

def z1112 : W := mkw 0x0160d5a365a34570 0x802c1ab46cb468ae 0xffe0ffe3ffe3c7fb 0xfffc1ffc7ffc78ff

def z1113 : W := mkw 0x1044f90229022869 0x02089f204520450d 0x9000f8023802383a 0x92001f0047004707

def z1114 : W := mkw 0x99fdf80007dbb000 0x333fbf0000fb7600 0xdffff80207fffe3a 0x7bffff0040ffffc7

def z1115 : W := mkw 0x020100244defde1a 0x0040200489bdfbc3 0xd200000007fffe38 0x7a40000000ffffc7

def z1116 : W := mkw 0xafbb06fc0efc0f88 0x55f760df81df81f1 0x3fff07fe3ffc07fe 0xe7ffe0ffc7ff80ff

def z1117 : W := mkw 0x0160c5a345a34570 0x802c18b468b468ae 0xfff0ffffffe3c7ff 0xfffe1ffffffc78ff

def z1118 : W := mkw 0x0045e800014b9000 0x0008bd0000297200 0xca3ff80000fff800 0x7947ff00001fff00

def z1119 : W := mkw 0x1245f824496ffe1a 0x2248bf04892dffc3 0xd200f80000fffe38 0x7a401f00001fffc7

def z1120 : W := mkw 0x0361c5a74defdf7a 0x806c38b4e9bdfbef 0xf3c0070007fffff8 0x7e7800e000ffffff

def z1121 : W := mkw 0xafbb06fc4efc4f98 0x55f760df89df89f3 0xffffffffffffffff 0xffffffffffffffff

def z1122 : W := mkw 0x0206286cd8244e1a 0x0040c50d9b0489c3 0x1400f8fff800063f 0x82801f1fff0000c7

def z1123 : W := mkw 0x54d0d3172b162ae9 0x0a9a1a62e562c55d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1124 : W := mkw 0x02010024486cdf7a 0x80402004890d9bef 0xf200000000fffff8 0x7e400000001fffff

def z1125 : W := mkw 0x5045f903b0489000 0x0a08bf2076091200 0xca3ff803f8fff803 0xf947ff007f1fff00

def z1126 : W := mkw 0x9df8d793279321e1 0xb3bf1af264f2643c 0x21c00700070001c0 0x043800e000e00038

def z1127 : W := mkw 0x19fdf80005cb9000 0x033fbf0000b97200 0xcbfff80007fff800 0x797fff0000ffff00

def z1128 : W := mkw 0xa9bb06f806f80500 0x153760df00df00a0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1129 : W := mkw 0xadba06d806900180 0x55b740db00d20030 0x21ef07e0070001c0 0x043de0fc00e00038

def z1130 : W := mkw 0x00d6b84890000000 0x001ad70912000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z1131 : W := mkw 0x692a07dbb0000000 0x0d2540fb76000000 0x042f07fff8000007 0x8085e0ffff000000

def z1132 : W := mkw 0x780e2fdbb0000000 0x0f01c5fb76000000 0x040f07fff8000007 0x8081e0ffff000000

def z1133 : W := mkw 0xf9fdfc8107dbb000 0x3f3fbf9020fb7600 0xcbfff80007fff800 0x797fff0000ffff00

def z1134 : W := mkw 0x89f9c00007dbb000 0x313f380000fb7600 0xcbffe00007fff800 0x797ffc0000ffff00

def z1135 : W := mkw 0x0007284c984c9a08 0x0000e50993099341 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z1136 : W := mkw 0x04d083160b160ae8 0x009a1062c162c15d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1137 : W := mkw 0x79feffdbb2102000 0x0f3fdffb76420400 0x0dfffffff81c3807 0x81bfffffff038700

def z1138 : W := mkw 0xf9feffdbb4810000 0x3f3fdffb76902000 0x0dfffffff8000007 0x81bfffffff000000

def z1139 : W := mkw 0x789e3a58b0000000 0x0f13c74b16000000 0x003f78fdf8000005 0x8007ef1fbf000000

def z1140 : W := mkw 0x8929000007dbb000 0x3125200000fb7600 0xc22f000007fff800 0x7845e00000ffff00

def z1141 : W := mkw 0x79feffdbb2100000 0x0f3fdffb76420000 0x0fffffffff1c0007 0xc1ffffffffe38000

def z1142 : W := mkw 0xafbb06fc06fc0780 0x55f760df80df80f0 0x21ff07fc07fc01c4 0x243fe0ff80ff8038

def z1143 : W := mkw 0xafbb06fc46fd4790 0xd5f760df88dfa8f2 0x6fff07fc07fdc7c4 0x6dffe0ff80ffb8f8

def z1144 : W := mkw 0x99fdf80007dbb160 0xb33fbf0000fb762c 0xebfff80007fff9c0 0x7d7fff0000ffff38

def z1145 : W := mkw 0x792e6ed9b0000000 0x0f25cddb36000000 0x002f60fdf8000005 0x8005ec1fbf000000

def z1146 : W := mkw 0x99fdf90227dbb000 0x333fbf2044fb7600 0xcbfff8023ffff802 0xf97fff0047ffff00

def z1147 : W := mkw 0xafbb06fc4efcdf9a 0x55f760df89df9bf3 0xffffe7ffc7ffffff 0x7ffffcfff8ffffff

def z1148 : W := mkw 0x7dfeffdbb31220e1 0x0fbfdffb7662441c 0xbfffffffff0207ff 0xd7ffffffffe040ff

def z1149 : W := mkw 0x020100244ceddf1a 0x80402004899dbbe3 0xd200000000fffe38 0x7a400000001fffc7

def z1150 : W := mkw 0xabbb04e806f80500 0x5577609d00df00a0 0x2fff07e007fc07c0 0x65ffe0fc00ff80f8

def z1151 : W := mkw 0xefbb06fd96fc0780 0x5df760dfb2df80f0 0x2fff07fdc7fc07c5 0x65ffe0ffb8ff80f8

def z1152 : W := mkw 0x009538000258b000 0x0012a700004b1600 0xca3ff80000fff800 0x7947ff00001fff00

def z1153 : W := mkw 0x0602006cd8244efb 0x00c0400d9b0489df 0x340000fff80007ff 0x8680001fff0000ff

def z1154 : W := mkw 0x0440831629060ae9 0x00881062c520c15d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1155 : W := mkw 0x2dba06d802100080 0x05b740db00420010 0x2dff07fc070001c4 0x05bfe0ff80e00038

def z1156 : W := mkw 0x892904a004e80500 0x11252094009d00a0 0x2fef07e007e007c0 0x65fde0fc00fc00f8

def z1157 : W := mkw 0x0046b94ab0000000 0x0008d72956000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1158 : W := mkw 0x07b306fc06fc0780 0x00f660df80df80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1159 : W := mkw 0xd9fdf90327dbb000 0x3b3fbf2064fb7600 0xcbfff80007fff800 0x797fff0000ffff00

def z1160 : W := mkw 0x0005280000489000 0x0000a50000091200 0x403f780000fdf800 0x2807ef00001fbf00

def z1161 : W := mkw 0x260207ff68244ff9 0xc4c040ffed0489ff 0x340007fff80007ff 0x868000ffff0000ff

def z1162 : W := mkw 0xafb906b44efcdf9a 0x55f720d689df9bf3 0xf3c0070007fffff8 0x7e7800e000ffffff

def z1163 : W := mkw 0x01f5f80007dbb000 0x003ebf0000fb7600 0xcbfff80007fff800 0x797fff0000ffff00

def z1164 : W := mkw 0x0006284890000000 0x0000c50912000000 0x041f18fff8000007 0x8083e31fff000000

def z1165 : W := mkw 0x99fdfc8107dbb100 0xb33fbf9020fb7620 0xcbfff80007fff800 0x797fff0000ffff00

def z1166 : W := mkw 0x99fdfb1227dbb060 0x333fbf6244fb760c 0xffffff1e3ffffffe 0xffffffe3c7ffffff

def z1167 : W := mkw 0x1160d5a345a36570 0xa22c1ab468b46cae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1168 : W := mkw 0x01f6ffdbb0000000 0x003edffb76000000 0x0dfffffff8000007 0x81bfffffff000000

def z1169 : W := mkw 0x992d680007dbb000 0x3325ad0000fb7600 0xca3ff80007fff800 0x7947ff0000ffff00

def z1170 : W := mkw 0x5246f96ff8244e1a 0x0a48df2dff0489c3 0x1400f8fff800063f 0x82801f1fff0000c7

def z1171 : W := mkw 0x2fba06fc04a40780 0x45f740df809480f0 0x2fff07fc07e007c4 0x65ffe0ff80fc00f8

def z1172 : W := mkw 0xaedb935e2b5e2ae9 0x55db726bc56bc55d 0x901f981e381e383e 0x9203f303c703c707

def z1173 : W := mkw 0xf9feffdbb7932000 0x3f3fdffb76f26400 0x8fffffffff1e3807 0xd1ffffffffe3c700

def z1174 : W := mkw 0x7dfeffdbb31220e1 0x0fbfdffb7662441c 0xafffffffff1e39c7 0xd5ffffffffe3c738

def z1175 : W := mkw 0x0202006cd8244e1a 0x0040400d9b0489c3 0x000000fdf8000005 0x8000001fbf000000

def z1176 : W := mkw 0xafbb025c06dc0280 0x55f7604b80db8050 0x2fff071c07fc07c4 0x65ffe0e380ff80f8

def z1177 : W := mkw 0xab6bc5eb45eb4570 0xd56d78bd68bd68ae 0xd02fe0e3c0e3c03b 0x3a05fc1c781c7807

def z1178 : W := mkw 0xfe9f3a5cba5c9a8a 0x5fd3e74b974b9351 0x001f181c381c3804 0x8003e30387038700

def z1179 : W := mkw 0xabbb06f804e80500 0x557760df009d00a0 0x2fff07fc07e007c4 0x65ffe0ff80fc00f8

def z1180 : W := mkw 0x7bfad7fff8244e1a 0x0f7f5affff0489c3 0x15c007fff800063f 0x82b800ffff0000c7

def z1181 : W := mkw 0x00962a5890000000 0x0012c54b12000000 0x0dfffffff8000007 0x81bfffffff000000

def z1182 : W := mkw 0x796efdcbb0000000 0x0f2ddfb976000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1183 : W := mkw 0x0000002040204410 0x0000000408040882 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1184 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x05df1ffff8000007 0x80bbe3ffff000000

def z1185 : W := mkw 0x260207ffd8244ffa 0xc4c040fffb0489ff 0x340007fff80007ff 0x868000ffff0000ff

def z1186 : W := mkw 0x99fdf90307dbb060 0xb33fbf2060fb760c 0xcbfff80007fff800 0x797fff0000ffff00

def z1187 : W := mkw 0xd9fdf800b7dbb000 0x3b3fbf0016fb7600 0xcbfff8003ffff800 0xf97fff0007ffff00

def z1188 : W := mkw 0x032304e804e80500 0x0064609d009d00a0 0x2fef07e007e007c0 0x65fde0fc00fc00f8

def z1189 : W := mkw 0x0207286cd86cde1a 0x0040e50d9b0d9bc3 0xffffffffffffffff 0xffffffffffffffff

def z1190 : W := mkw 0x012204e804a00500 0x0024409d009400a0 0x2fff07fc07e007c4 0x65ffe0ff80fc00f8

def z1191 : W := mkw 0x792e6cc990000000 0x0f25cd9932000000 0x042f60fff8000007 0x8085ec1fff000000

def z1192 : W := mkw 0x79be3ed8b0000000 0x0f37c7db16000000 0x0dfffffff8000007 0x81bfffffff000000

def z1193 : W := mkw 0x0693025c025c0280 0x00d2604b804b8050 0x2fdf071c071c07c4 0x45fbe0e380e380f8

def z1194 : W := mkw 0x060100244a7cde9a 0x00c02004894f9bd3 0xf200000007fffff8 0x7e40000000ffffff

def z1195 : W := mkw 0xaf2b04ec06fc0780 0x55e5609d80df80f0 0x2fef07e007fc07c0 0x65fde0fc00ff80f8

def z1196 : W := mkw 0x0005280000489000 0x0000a50000091200 0xce3ff8e3c0fff803 0x79c7ff1c781fff00

def z1197 : W := mkw 0x02d190244b7efe1a 0x005a3204896fdfc3 0xdbd0980007fffe38 0x7b7a130000ffffc7

def z1198 : W := mkw 0x600207dbb0000000 0x0c0040fb76000000 0x0c3f07fff8000007 0x8187e0ffff000000

def z1199 : W := mkw 0x5160d5a365a34570 0x8a2c1ab46cb468ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1200 : W := mkw 0x79feffdbb1030000 0x0f3fdffb76206000 0xcdfffffff803c007 0x99bfffffff007800

def z1201 : W := mkw 0x50d6fb5bb0000000 0x0a1adf6b76000000 0x0dfffffff8000007 0x81bfffffff000000

def z1202 : W := mkw 0x660207fff8244f9a 0x4cc040ffff0489f3 0x340007fff80007ff 0x868000ffff0000ff

def z1203 : W := mkw 0x00d0931223122060 0x001a12624462440c 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1204 : W := mkw 0x01262cc890000000 0x0024c59912000000 0x0dfffffff8000007 0x81bfffffff000000

def z1205 : W := mkw 0x0044a902d902d87a 0x000895205b205b0f 0xd000f803f803f83b 0x9a001f007f007f07

def z1206 : W := mkw 0x02010024486cde1a 0x00402004890d9bc3 0xde00800200fffe3a 0x7bc01000401fffc7

def z1207 : W := mkw 0x0125680004c99000 0x0024ad0000993200 0xca3ff80000fff800 0x7947ff00001fff00

def z1208 : W := mkw 0xab2f6ce9d4e9d512 0xd565ed9d3a9d3aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z1209 : W := mkw 0x99fdfc8107dbb000 0x333fbf9020fb7600 0xcbfff8e1c7fff801 0x797fff1c38ffff00

def z1210 : W := mkw 0x0202006cd8244e1a 0x0040400d9b0489c3 0x1c20e0fff800063f 0x83841c1fff0000c7

def z1211 : W := mkw 0xafbb06fcdefc4f9a 0x55f760df9bdf89f3 0xffffe7ffffffc7ff 0xfffffcfffffff8ff

def z1212 : W := mkw 0x1046f84890000000 0x0208df0912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1213 : W := mkw 0x20062ed890000000 0x0400c5db12000000 0x0c3ffffff8000007 0x8187ffffff000000

def z1214 : W := mkw 0x19fcf80007932000 0x033f9f0000f26400 0xcbfff80007fff800 0x797fff0000ffff00

def z1215 : W := mkw 0x00062b5ab0000000 0x0000c56b56000000 0x0c3ffffff8000007 0x8187ffffff000000

def z1216 : W := mkw 0x7dfeffdbb2100080 0x0fbfdffb76420010 0x2dffffffff0001c7 0x85bfffffffe00038

def z1217 : W := mkw 0x79feffdbb0009000 0x0f3fdffb76001200 0xcdfffffff803f807 0x99bfffffff007f00

def z1218 : W := mkw 0x9045f80007dbb000 0x3208bf0000fb7600 0xca3ff80007fff800 0x7947ff0000ffff00

def z1219 : W := mkw 0x00052800014bb000 0x2000a50000297600 0xca3ff80000fff800 0x7947ff00001fff00

def z1220 : W := mkw 0x189e384890000000 0x0313c70912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1221 : W := mkw 0xafbb06fc0efc0f88 0x55f760df81df81f1 0x2fff1ffc3ffc3fc4 0xe5ffe3ff87ff87f8

def z1222 : W := mkw 0x192e684890000000 0x0325cd0912000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1223 : W := mkw 0x8005280006d89000 0x1000a50000db1200 0xca3ff80007fff800 0x7947ff0000ffff00

def z1224 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x01ff7ffdf8000005 0x803fefffbf000000

def z1225 : W := mkw 0xafbb06fd46fc4790 0xd5f760dfa8df88f2 0x2fff07fdc7fc07c5 0x65ffe0ffb8ff80f8

def z1226 : W := mkw 0xafbb06f806f80580 0x55f760df00df00b0 0x2bff07e007fc01c0 0x657fe0fc00ff8038

def z1227 : W := mkw 0xafbb16fc2efc2f89 0x55f762df85df85f1 0xbfff9ffe3ffe3ffe 0xf7fff3ffc7ffc7ff

def z1228 : W := mkw 0x79be7ed9b0000000 0x0f37cfdb36000000 0x0dff7ffdf8000005 0x81bfefffbf000000

def z1229 : W := mkw 0x79fdff9320489000 0x0f3fbff264091200 0xcbffff0000fff800 0x797fffe0001fff00

def z1230 : W := mkw 0x00d5b80000489000 0x001ab70000091200 0xcbfff80000fff800 0x797fff00001fff00

def z1231 : W := mkw 0x98ddf800035bb000 0x331bbf00006b7600 0xca3ff80000fff800 0x7947ff00001fff00

def z1232 : W := mkw 0x0045a902014a9060 0x0008b5204029520c 0xffffff0207fffffa 0x7fffffe040ffffff

def z1233 : W := mkw 0xafbb16fc26fc0780 0x55f762df84df80f0 0x2fff1ffc3ffc07c4 0xe5ffe3ff87ff80f8

def z1234 : W := mkw 0x272306fc04ec0780 0x44e460df809d80f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1235 : W := mkw 0x049012142a142a89 0x0092024285428551 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1236 : W := mkw 0x8005280007dbb000 0x3000a50000fb7600 0xc21f180007fff800 0x7843e30000ffff00

def z1237 : W := mkw 0x020204edd8244f1a 0x8040409dbb0489e3 0x140000fff800063f 0x8280001fff0000c7

def z1238 : W := mkw 0x8bbb04ec06fc0700 0x1177609d80df80e0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1239 : W := mkw 0xaf2b06fc04ec0780 0x55e560df809d80f0 0x2fef07fc07e007c4 0x65fde0ff80fc00f8

def z1240 : W := mkw 0x02418126496ede7a 0x00483024c92ddbcf 0xffc0870207fffffa 0x7ff810e040ffffff

def z1241 : W := mkw 0x889d280002589000 0x1113a500004b1200 0xca3ff80000fff800 0x7947ff00001fff00

def z1242 : W := mkw 0xae9b027c027c0680 0x55d3604f804f80d0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1243 : W := mkw 0x79be6ed990000000 0x0f37cddb32000000 0x0dfffffff8000007 0x81bfffffff000000

def z1244 : W := mkw 0x02010024496efe7b 0x00402004892ddfcf 0xd200000000fffe38 0x7a400000001fffc7

def z1245 : W := mkw 0x996df80005cbb000 0x332dbf0000b97600 0xca3ff80000fff800 0x7947ff00001fff00

def z1246 : W := mkw 0x0160c58305830060 0x002c18b060b0600c 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1247 : W := mkw 0xafbb06fc4efcdf9a 0x55f760df89df9bf3 0xffff9ffe3ffffffe 0xfffff3ffc7ffffff

def z1248 : W := mkw 0x29fad7db20000000 0x053f5afb64000000 0x0dfffffff8000007 0x81bfffffff000000

def z1249 : W := mkw 0x2fbb06fc027c0680 0x05f760df804f80d0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1250 : W := mkw 0xab2b04e804e80500 0x5565609d009d00a0 0x21ef07e007e001c0 0x243de0fc00fc0038

def z1251 : W := mkw 0x980d280000489000 0x3301a50000091200 0xca3ff80000fff800 0x7947ff00001fff00

def z1252 : W := mkw 0x892d280004c89000 0x1125a50000991200 0xca3ff80000fff800 0x7947ff00001fff00

def z1253 : W := mkw 0xd9fdfb13b7dbb000 0x3b3fbf6276fb7600 0xcfffff1ffffff807 0xf9ffffe3ffffff00

def z1254 : W := mkw 0x10d5f800035bb000 0x221abf00006b7600 0xcbfff80007fff800 0x797fff0000ffff00

def z1255 : W := mkw 0xbdfdff9307dbb1e0 0xf7bfbff260fb763c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z1256 : W := mkw 0x09be284890000000 0x0137c50912000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z1257 : W := mkw 0xadb9069006d80180 0x55b720d200db0030 0x21df0700071c01c0 0x043be0e000e38038

def z1258 : W := mkw 0xafbb46fd06fd0780 0xd5f768dfa0dfa0f0 0x2fff07fc07fc07c4 0x65ffe0ff80ff80f8

def z1259 : W := mkw 0x0361c0244defde1a 0x006c380489bdfbc3 0xdbe0e00007fffe38 0x7b7c1c0000ffffc7

def z1260 : W := mkw 0x79feffdbb4800000 0x0f3fdffb76900000 0x0fffffffffe00007 0xe1fffffffffc0000

def z1261 : W := mkw 0x6202027cf8244e1a 0x0c40404f9f0489c3 0x140000fff800063f 0x8280001fff0000c7

def z1262 : W := mkw 0x03272ce8d4e8d512 0x0064e59d1a9d1aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z1263 : W := mkw 0x9dfdf80007dbb180 0x73bfbf0000fb7630 0xebfff80007fff9c0 0x7d7fff0000ffff38

def z1264 : W := mkw 0x020100244cecdf1a 0x00402004899d9be3 0xf200000007fffff8 0x7e40000000ffffff

def z1265 : W := mkw 0x79feffdbb3122000 0x0f3fdffb76624400 0x0dffffffff000007 0x81bfffffffe00000

def z1266 : W := mkw 0x800528000258b000 0x3000a500004b1600 0xca3ff80000fff800 0x7947ff00001fff00

def z1267 : W := mkw 0x049003162a140ae9 0x00920062c542815d 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1268 : W := mkw 0x0362c5efd8244e1a 0x006c58bdfb0489c3 0x1de0e7fff800063f 0x83bc1cffff0000c7

def z1269 : W := mkw 0x8fb904a406fc0780 0x51f7209480df80f0 0x2fff07e007fc07c0 0x65ffe0fc00ff80f8

def z1270 : W := mkw 0x99fdf90207dbb060 0x333fbf2040fb760c 0xdbfff80207fff83a 0x7b7fff0040ffff07

def z1271 : W := mkw 0x0202006cd8244f7a 0x8040400d9b0489ef 0x340000fff80007ff 0x8680001fff0000ff

def z1272 : W := mkw 0x0166e84895830000 0x002cdd0912b06000 0xcffff8ffffe3c007 0xf9ffff1ffffc7800

def z1273 : W := mkw 0x01242ca0dca0dd1a 0x002485941b941ba3 0xffe0ffe3ffe3fffb 0xfffc1ffc7ffc7fff

def z1274 : W := mkw 0x9bf9d0244ffffe1a 0x337f3a0489ffffc3 0xd3c0000007fffe38 0x7a78000000ffffc7

def z1275 : W := mkw 0x0006286cd8244e18 0x0000c50d9b0489c3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z1276 : W := mkw 0x29febfdab0000000 0x053fd7fb56000000 0x0dfffffff8000007 0x81bfffffff000000

def z1277 : W := mkw 0x06010024486cdf9a 0x40c02004890d9bf3 0xf200000000fffff8 0x7e400000001fffff

def z1278 : W := mkw 0x0202006cd8244e1a 0x0040400d9b0489c3 0x9e0080fff802063f 0xd3c0101fff0040c7

def z1279 : W := mkw 0x5044f903f902f87b 0x0a089f207f205f0f 0xd000f803f803f83b 0x9a001f007f007f07

def z1280 : W := mkw 0x89fde80007db9000 0x113fbd0000fb7200 0xcbfff80007fff800 0x797fff0000ffff00

def z1281 : W := mkw 0x79fefa58b0000000 0x0f3fdf4b16000000 0x0dfff8fff8000007 0x81bfff1fff000000

def z1282 : W := mkw 0x04d5bb12235ab0e1 0x009ab762446b561c 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z1283 : W := mkw 0x0046a94a90000000 0x0008d52952000000 0x0dfffffff8000007 0x81bfffffff000000

def z1284 : W := mkw 0x99bd780006d9b000 0x3337af0000db3600 0x4bff780007fdf800 0x697fef0000ffbf00

def z1285 : W := mkw 0xae9b027c06fc0780 0x55d3604f80df80f0 0x2fdf071c07fc07c4 0x65fbe0e380ff80f8

def z1286 : W := mkw 0xfdf8d793279320e1 0x3fbf1af264f2641c 0x21c00700070001c0 0x043800e000e00038

def z1287 : W := mkw 0x00052824486cde18 0x0000a504890d9bc3 0xde3ff8fff8fffe3f 0xfbc7ff1fff1fffc7

def z1288 : W := mkw 0x992d680004c99000 0x3325ad0000993200 0x403f780000fdf800 0x2807ef00001fbf00

def z1289 : W := mkw 0x9b2f6ce9d4e9d512 0xb365ed9d3a9d3aa2 0x402f60e1c0e1c001 0x2805ec1c381c3800

def z1290 : W := mkw 0xfdfdff9327dbb180 0x7fbfbff264fb7630 0xebffff0007fff9c0 0x7d7fffe000ffff38

def z1291 : W := mkw 0x0006284890000000 0x0000c50912000000 0x9e3ff8fff802063f 0xd3c7ff1fff0040c7

def z1292 : W := mkw 0x1044f9036903f879 0xa2089f206d207f0f 0xd000f803f803f83b 0x9a001f007f007f07

def z1293 : W := mkw 0x0160d5a345a36570 0x802c1ab468b46cae 0xffe0ffe3c7e3fffb 0x7ffc1ffc78fc7fff

def z1294 : W := mkw 0x996de80005cb9000 0x332dbd0000b97200 0xcbfff80007fff800 0x797fff0000ffff00

def z1295 : W := mkw 0x5044f903b903b869 0x2a089f207720770d 0xd000f803f803f83b 0x9a001f007f007f07

def z1296 : W := mkw 0x02010024486cde1a 0x00402004890d9bc3 0xda10980000fffe38 0x7b421300001fffc7

def z1297 : W := mkw 0x7dfeffdbb0000180 0x4fbfdffb76000030 0x2dfffffff80001c7 0x85bfffffff000038

def z1298 : W := mkw 0xf9feffdbb6900000 0x1f3fdffb76d20000 0x0dffffffff000007 0x81bfffffffe00000

def z1299 : W := mkw 0x0095280002589000 0x0012a500004b1200 0xcbfff80007fff800 0x797fff0000ffff00

def z1300 : W := mkw 0xf9feffdbb2102000 0x3f3fdffb76420400 0x0dfffffff8000007 0x81bfffffff000000

def z1301 : W := mkw 0xafbb06fc06fd9780 0x75f760df80dfb2f0 0x6fff07fc07fdc7c4 0x6dffe0ff80ffb8f8

def z1302 : W := mkw 0xa968c5a345a34570 0xd52d18b468b468ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1303 : W := mkw 0x0202037ef8244e1a 0x0040406fdf0489c3 0x140007fff800063f 0x828000ffff0000c7

def z1304 : W := mkw 0x78debb5ab0000000 0x0f1bd76b56000000 0x0dfffffff8000007 0x81bfffffff000000

def z1305 : W := mkw 0x0044e903d103d072 0x80089d207a207a0e 0xd000e003c003c03b 0x1a001c0078007807

def z1306 : W := mkw 0x1044e9034103d070 0xa2089d2068207a0e 0xd000e003c003c03b 0x1a001c0078007807

def z1307 : W := mkw 0x289e2a5890000000 0x0513c54b12000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1308 : W := mkw 0x5044f903f9036879 0x8a089f207f206d0f 0xd000f803f803f83b 0x9a001f007f007f07

def z1309 : W := mkw 0x640207fff8244ff9 0x8c8040ffff0489ff 0x340007fff80007ff 0x868000ffff0000ff

def z1310 : W := mkw 0x9968c5a345a34570 0xb32d18b468b468ae 0xffe0e7e3c7e3c7fb 0x7ffc1cfc78fc78ff

def z1311 : W := mkw 0x79feffdbb0000000 0x0f3fdffb76000000 0x9ffffffff802063f 0xd3ffffffff0040c7

def z1312 : W := mkw 0x989d380007dbb000 0x3313a70000fb7600 0xca3ff80007fff800 0x7947ff0000ffff00

def z1313 : W := mkw 0x99fdf80007dbb060 0x333fbf0000fb760c 0xfbfff80007fffff8 0x7f7fff0000ffffff

def z1314 : W := mkw 0xafba06fcdeb44f9a 0x55f740df9bd689f3 0x35c007ffff0007ff 0x86b800ffffe000ff

def z1315 : W := mkw 0x79feffdbb4810100 0x8f3fdffb76902020 0x0dfffffff8000007 0x81bfffffff000000

def z1316 : W := mkw 0x0045b800014ab000 0x0008b70000295600 0xca3ff80000fff800 0x7947ff00001fff00

def z1317 : W := mkw 0x796eefdbb0000000 0x0f2dddfb76000000 0x0defe7fff8000007 0x81bdfcffff000000

def z1318 : W := mkw 0x860100244ffefffb 0x50c0200489ffdfff 0xf200000007fffff8 0x7e40000000ffffff

def z1319 : W := mkw 0x796effdbb0000000 0x0f2ddffb76000000 0x042ffffff8000007 0x8085ffffff000000

def z1320 : W := mkw 0x8165e80007dbb000 0x302cbd0000fb7600 0xcbfff80007fff800 0x797fff0000ffff00

def z1321 : W := mkw 0x60062fdbb0000000 0x0c00c5fb76000000 0x041f1ffff8000007 0x8083e3ffff000000

def z1322 : W := mkw 0xafbb06fc06fcb780 0x75f760df80df96f0 0x2fff07fc07fc3fc4 0x65ffe0ff80ff87f8

def z1323 : W := mkw 0x79feffdbb3122060 0x0f3fdffb7662440c 0xbfffffffff1e3fff 0xd7ffffffffe3c7ff

def z1324 : W := mkw 0x00d5bb1220489000 0x001ab76244091200 0xcfffff1e38fff806 0xf9ffffe3c71fff00

def z1325 : W := mkw 0x0db8021402140280 0x01b7004280428050 0x2fff071c071c07c4 0x45ffe0e380e380f8

def z1326 : W := mkw 0x79feffdbb4800100 0x0f3fdffb76900020 0x2dffffffff0001c7 0x85bfffffffe00038

def z1327 : W := mkw 0x0000000408040a08 0x0000000081008141 0xbfd09f1e3f1e3ffe 0xd7fa13e3c7e3c7ff

def z1328 : W := mkw 0x260207fef8244ffb 0x44c040ffdf0489ff 0x340007fff80007ff 0x868000ffff0000ff

def z1329 : W := mkw 0x06010024486cdefb 0x00c02004890d9bdf 0xf200000000fffff8 0x7e400000001fffff

def z1330 : W := mkw 0x99fdf90207dbb000 0x333fbf2040fb7600 0xcfffff0207fff802 0x79ffffe040ffff00

def z1331 : W := mkw 0x50063848b0000000 0x0a00c70916000000 0x0c3ff8fff8000007 0x8187ff1fff000000

def z1332 : W := mkw 0x660207fff8244efb 0x0cc040ffff0489df 0x340007fff80007ff 0x868000ffff0000ff

def z1333 : W := mkw 0x1044f903d903f87a 0xa2089f207b207f0f 0xd000f803f803f83b 0x9a001f007f007f07

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z2,z7,z3,z8,z4,z9,z6]),(0,[z10,z2,z3,z4,z9,z5,z6]),(0,[z11,z12,z2,z3,z4,z9,z6]),(0,[z2,z13,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z4,z15,z5,z6])],[(0,[z0,z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z6,z17]),(0,[z18,z2,z3,z4,z19,z5,z6]),(0,[z20,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z21,z9,z5,z6]),(1,[z3,z4,z9,z5,z22,z6]),(0,[z2,z23,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z24])],[(0,[z2,z3,z4,z9,z25,z26,z6]),(0,[z2,z27,z3,z4,z9,z5,z6]),(0,[z2,z28,z3,z9,z5,z29,z6]),(0,[z30,z2,z3,z4,z9,z5,z6]),(0,[z2,z16,z3,z4,z31,z9,z6]),(0,[z2,z3,z4,z9,z32,z5,z6])],[(0,[z1,z33,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z34,z5,z6]),(0,[z35,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z36,z9,z5,z6]),(0,[z37,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z38,z9,z6,z39]),(0,[z2,z3,z4,z40,z38,z9,z5])],[(0,[z1,z41,z2,z3,z4,z5,z6]),(0,[z2,z14,z3,z4,z42,z5,z6]),(0,[z43,z2,z44,z3,z4,z9,z5]),(1,[z1,z2,z3,z4,z5,z6]),(0,[z45,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z46,z6]),(0,[z2,z3,z4,z47,z5,z6,z48])],[(0,[z11,z43,z2,z3,z4,z9,z6]),(0,[z43,z2,z3,z4,z40,z9,z5]),(0,[z49,z2,z4,z50,z9,z5,z6]),(1,[z2,z3,z4,z9,z6,z51]),(1,[z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z52,z53,z5,z6]),(0,[z2,z3,z4,z54,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z55]),(0,[z2,z3,z4,z9,z5,z56,z6])],[(0,[z2,z3,z4,z9,z5,z57,z6]),(0,[z2,z3,z4,z9,z5,z58,z6]),(1,[z59,z3,z60,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z61,z6]),(0,[z2,z16,z3,z4,z9,z6,z62]),(0,[z2,z3,z4,z9,z5,z63,z6]),(0,[z2,z3,z4,z9,z64,z6,z62])],[(0,[z49,z2,z3,z4,z9,z5,z65]),(0,[z2,z3,z66,z4,z9,z5,z6]),(0,[z2,z3,z4,z67,z9,z5,z6])]],
   [[(0,[z2,z3,z4,z68,z9,z5,z6]),(0,[z2,z3,z4,z69,z70,z5,z6]),(0,[z2,z14,z3,z4,z31,z5,z6]),(0,[z2,z3,z4,z9,z71,z5,z6]),(0,[z72,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z73,z9,z5,z6])],[(0,[z2,z3,z4,z9,z74,z5,z6]),(0,[z2,z3,z4,z75,z9,z5,z6]),(0,[z76,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z4,z9,z77,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z78]),(0,[z2,z16,z3,z79,z4,z9,z6])],[(0,[z2,z3,z4,z80,z9,z5,z6]),(0,[z2,z81,z14,z3,z4,z5,z6]),(0,[z11,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z82,z4,z9,z5,z6]),(0,[z2,z3,z4,z83,z9,z5,z6]),(0,[z2,z3,z4,z9,z84,z5,z6]),(0,[z2,z3,z4,z85,z9,z5,z63]),(0,[z86,z2,z3,z4,z87,z9,z5])],[(0,[z2,z16,z3,z8,z4,z9,z6]),(0,[z2,z3,z4,z9,z88,z5,z6]),(1,[z2,z3,z4,z9,z89,z6]),(0,[z2,z90,z3,z4,z9,z5,z6]),(0,[z91,z2,z3,z4,z87,z9,z5]),(0,[z1,z2,z3,z79,z4,z5,z6]),(0,[z11,z92,z2,z3,z4,z9,z6]),(0,[z93,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z94,z5,z6]),(0,[z2,z3,z4,z87,z9,z5,z6])],[(0,[z2,z3,z4,z9,z95,z5,z6]),(0,[z43,z2,z14,z3,z4,z5,z6]),(0,[z11,z2,z28,z3,z4,z9,z6]),(1,[z2,z14,z3,z4,z5,z96]),(0,[z2,z3,z4,z97,z9,z5,z6]),(0,[z2,z3,z4,z98,z9,z5,z6]),(0,[z11,z86,z2,z3,z4,z9,z6]),(0,[z99,z2,z3,z4,z9,z5,z6])],[(0,[z1,z2,z3,z8,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z100,z6]),(0,[z101,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z102,z6]),(1,[z2,z3,z4,z103,z5,z6]),(0,[z2,z104,z3,z4,z9,z5,z6])],[(0,[z0,z43,z3,z4,z9,z5,z6]),(0,[z105,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z106,z6]),(0,[z2,z3,z4,z107,z50,z5,z6]),(0,[z2,z3,z4,z108,z9,z5,z6])],[(0,[z2,z3,z4,z9,z109,z5,z6]),(0,[z12,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z9,z5,z6]),(0,[z2,z110,z3,z4,z9,z5,z6]),(0,[z111,z2,z14,z3,z4,z5,z6]),(0,[z112,z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z113,z4,z9,z5,z6])]],
   [[(0,[z114,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z115,z5,z6]),(0,[z2,z3,z116,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z117]),(0,[z2,z3,z4,z9,z5,z61,z118]),(0,[z2,z3,z4,z9,z119,z5,z6]),(0,[z2,z3,z120,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z121,z6])],[(0,[z2,z3,z4,z9,z5,z122,z6]),(0,[z2,z123,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z124,z6]),(0,[z2,z3,z4,z125,z9,z5,z6]),(0,[z2,z3,z4,z126,z9,z61,z6]),(1,[z127,z2,z3,z128,z5,z6])],[(0,[z129,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z130,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z131,z5,z6]),(0,[z132,z1,z2,z3,z4,z5,z6]),(0,[z2,z16,z3,z4,z9,z6,z133])],[(0,[z134,z2,z3,z4,z9,z5,z6]),(0,[z49,z12,z2,z3,z9,z5,z6]),(0,[z2,z3,z4,z135,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z136]),(0,[z30,z11,z2,z3,z4,z9,z6]),(0,[z2,z137,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z138,z9,z5,z6]),(0,[z2,z3,z4,z139,z47,z5,z6])],[(0,[z2,z16,z3,z60,z4,z9,z6]),(0,[z2,z3,z4,z9,z140,z5,z6])],[(0,[z41,z2,z3,z4,z19,z5,z6]),(0,[z141,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z142,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z143,z118]),(0,[z49,z1,z2,z3,z4,z5,z6]),(0,[z144,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z63,z6]),(0,[z2,z3,z145,z4,z9,z64,z6]),(0,[z2,z3,z4,z146,z9,z5,z6])],[(0,[z2,z147,z3,z4,z9,z5,z6]),(0,[z2,z3,z148,z4,z9,z5,z6]),(0,[z1,z2,z3,z60,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z149,z6]),(0,[z49,z2,z16,z3,z4,z9,z6]),(0,[z1,z150,z2,z3,z4,z5,z6]),(0,[z2,z3,z151,z4,z9,z5,z6]),(0,[z2,z152,z3,z4,z9,z5,z6]),(0,[z153,z2,z3,z4,z9,z5,z6])],[(0,[z154,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z139,z19,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z118])]],
   [[(0,[z155,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z77,z5,z6])],[(0,[z11,z2,z3,z4,z139,z9,z6]),(0,[z2,z3,z4,z9,z5,z156,z6]),(0,[z2,z3,z4,z157,z9,z5,z6]),(0,[z2,z16,z3,z4,z38,z9,z6]),(0,[z2,z3,z4,z158,z9,z128,z5])],[(0,[z2,z3,z4,z159,z9,z5,z6]),(0,[z2,z3,z4,z160,z9,z47,z5])],[(1,[z2,z161,z3,z4,z9,z6]),(0,[z1,z2,z3,z4,z38,z5,z6]),(0,[z2,z162,z3,z4,z9,z5,z6]),(1,[z2,z3,z79,z9,z5,z163]),(0,[z2,z3,z4,z164,z9,z5,z6])],[(1,[z41,z3,z4,z70,z5,z6]),(0,[z2,z3,z4,z9,z165,z5,z6]),(0,[z2,z28,z3,z166,z9,z5,z6]),(0,[z2,z14,z3,z4,z77,z5,z6]),(0,[z2,z3,z4,z167,z9,z5,z6]),(0,[z2,z16,z3,z4,z9,z71,z6]),(0,[z2,z3,z4,z9,z168,z5,z6])],[(0,[z0,z2,z169,z4,z9,z5,z6]),(0,[z11,z2,z3,z4,z80,z9,z6]),(0,[z1,z2,z3,z4,z5,z106,z6]),(1,[z3,z4,z170,z9,z5,z6]),(0,[z2,z3,z171,z4,z9,z5,z6]),(0,[z2,z3,z4,z172,z5,z173,z6]),(0,[z2,z3,z4,z9,z174,z5,z6])],[(0,[z2,z3,z3,z4,z9,z5,z6]),(0,[z129,z175,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z176,z9,z5,z6]),(0,[z177,z1,z2,z3,z4,z5,z6]),(0,[z2,z16,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z158,z9,z5,z6]),(0,[z178,z2,z3,z4,z9,z5,z6])],[(0,[z2,z3,z4,z9,z179,z5,z6]),(0,[z2,z3,z4,z9,z5,z180,z6]),(0,[z181,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z173,z6])]],
   [[(0,[z182,z2,z3,z4,z9,z5,z6]),(1,[z183,z2,z3,z9,z5,z6]),(0,[z2,z161,z3,z4,z9,z5,z6]),(0,[z12,z2,z3,z4,z9,z109,z6]),(0,[z59,z2,z3,z4,z9,z5,z184]),(0,[z1,z2,z16,z3,z4,z5,z6]),(0,[z2,z81,z3,z4,z9,z5,z6]),(0,[z11,z2,z3,z4,z9,z5,z6]),(0,[z2,z44,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z40,z9,z185,z6])],[(0,[z91,z3,z4,z9,z5,z106,z6]),(1,[z186,z2,z3,z4,z5,z6]),(0,[z114,z11,z2,z3,z4,z9,z6]),(0,[z11,z2,z4,z9,z5,z173,z6]),(0,[z2,z3,z79,z9,z5,z6,z163])],[(0,[z43,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z185,z5,z143]),(0,[z2,z3,z79,z4,z9,z5,z29]),(0,[z2,z3,z4,z31,z139,z5,z6])],[(0,[z2,z3,z4,z9,z187,z5,z6]),(0,[z3,z4,z9,z5,z22,z6,z143]),(0,[z2,z3,z4,z87,z5,z6,z62])],[(0,[z11,z2,z3,z4,z19,z9,z6]),(0,[z3,z4,z9,z42,z5,z26,z6]),(0,[z1,z2,z3,z4,z25,z5,z6]),(0,[z2,z14,z16,z3,z4,z5,z6])],[(0,[z2,z3,z4,z188,z9,z5,z6]),(0,[z12,z2,z3,z4,z9,z5,z6]),(0,[z111,z2,z3,z4,z9,z5,z6]),(0,[z11,z2,z3,z189,z4,z9,z6]),(0,[z2,z16,z3,z4,z69,z9,z6]),(0,[z86,z2,z44,z3,z4,z9,z5]),(1,[z2,z3,z4,z126,z9,z6]),(0,[z2,z3,z4,z9,z190,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z118]),(0,[z91,z2,z44,z3,z4,z9,z5]),(0,[z191,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z14,z4,z9,z5,z6]),(0,[z192,z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z193,z4,z69,z5,z6]),(0,[z2,z3,z4,z9,z5,z194,z6]),(0,[z86,z2,z3,z4,z40,z9,z5]),(0,[z2,z3,z4,z9,z185,z5,z39])],[(0,[z41,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z195,z4,z9,z5,z6]),(0,[z91,z2,z3,z4,z40,z9,z5]),(0,[z2,z123,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z69,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z196]),(0,[z2,z3,z4,z9,z5,z197,z6]),(0,[z2,z3,z4,z160,z9,z5,z143]),(0,[z2,z3,z4,z9,z5,z6,z62])]],
   [[(0,[z129,z2,z3,z4,z9,z5,z6]),(0,[z2,z198,z3,z4,z9,z5,z6]),(0,[z175,z2,z14,z3,z4,z5,z6]),(0,[z2,z166,z4,z50,z9,z5,z6]),(0,[z2,z3,z4,z9,z199,z5,z6]),(0,[z2,z200,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z53,z5,z6,z201]),(0,[z2,z202,z3,z4,z9,z5,z6])],[(0,[z2,z16,z3,z4,z9,z77,z6]),(0,[z2,z203,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z25,z5,z6,z62])],[(0,[z0,z3,z4,z9,z5,z106,z6]),(1,[z2,z3,z4,z9,z204,z6]),(0,[z2,z3,z4,z205,z9,z5,z6]),(0,[z2,z3,z4,z206,z9,z5,z6])],[(0,[z175,z2,z3,z4,z9,z26,z6]),(0,[z129,z3,z4,z9,z42,z5,z6]),(1,[z43,z3,z4,z9,z5,z118]),(0,[z2,z16,z3,z207,z4,z9,z6]),(0,[z2,z3,z4,z31,z9,z25,z6]),(0,[z2,z3,z4,z9,z5,z6,z208])],[(0,[z33,z2,z169,z4,z9,z5,z6]),(0,[z41,z2,z3,z4,z9,z209,z6]),(0,[z2,z3,z4,z210,z9,z5,z6]),(0,[z2,z3,z4,z9,z211,z5,z6]),(0,[z2,z3,z4,z212,z9,z5,z6])],[(0,[z2,z16,z3,z4,z9,z70,z6]),(1,[z2,z3,z4,z213,z9,z6]),(0,[z86,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z214,z9,z5,z6])],[(0,[z91,z2,z14,z3,z4,z5,z6]),(0,[z2,z14,z3,z166,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z173,z6]),(0,[z11,z2,z3,z3,z4,z9,z6]),(1,[z215,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z216,z9,z5,z6]),(0,[z2,z3,z4,z217,z9,z5,z6]),(0,[z2,z3,z4,z218,z9,z5,z6])],[(0,[z2,z3,z4,z219,z9,z5,z6]),(1,[z2,z3,z4,z5,z6,z201]),(0,[z2,z3,z9,z64,z5,z63,z6])]],
   [[(0,[z2,z220,z3,z4,z9,z5,z6]),(1,[z2,z3,z4,z9,z5,z184]),(0,[z11,z2,z3,z4,z9,z6,z163]),(0,[z2,z3,z4,z9,z5,z6,z221]),(0,[z127,z2,z3,z4,z9,z174,z6]),(0,[z2,z3,z4,z9,z222,z5,z6])],[(0,[z2,z2,z3,z4,z9,z5,z6]),(1,[z18,z3,z4,z19,z5,z6]),(0,[z223,z2,z3,z4,z9,z5,z6]),(0,[z224,z1,z2,z3,z4,z5,z6]),(0,[z11,z11,z2,z3,z4,z9,z6]),(0,[z2,z16,z3,z4,z9,z128,z6]),(1,[z2,z3,z4,z158,z9,z5])],[(0,[z2,z3,z4,z225,z9,z5,z6]),(0,[z2,z14,z3,z145,z4,z5,z6]),(0,[z2,z3,z4,z226,z9,z5,z6])],[(0,[z175,z2,z3,z4,z34,z5,z6]),(0,[z2,z3,z227,z4,z9,z5,z6]),(0,[z2,z3,z4,z228,z9,z5,z6]),(0,[z11,z2,z3,z4,z9,z29,z6]),(0,[z2,z3,z4,z9,z5,z6,z133]),(0,[z229,z2,z3,z4,z9,z5,z143]),(0,[z2,z3,z193,z4,z128,z5,z6]),(0,[z230,z2,z3,z4,z9,z5,z6])],[(0,[z2,z3,z231,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z42,z5,z6]),(0,[z2,z14,z3,z4,z5,z6,z48]),(0,[z2,z16,z4,z9,z53,z5,z6]),(0,[z2,z3,z4,z9,z232,z5,z6])],[(0,[z33,z2,z3,z4,z9,z204,z6]),(0,[z2,z3,z4,z9,z5,z233,z6]),(0,[z2,z3,z4,z9,z5,z6,z234])],[(0,[z2,z14,z3,z4,z70,z5,z6]),(0,[z235,z2,z3,z4,z9,z5,z6]),(0,[z236,z2,z3,z4,z9,z5,z6]),(0,[z2,z44,z3,z79,z4,z9,z5]),(0,[z2,z3,z4,z9,z5,z6,z237]),(0,[z2,z3,z4,z9,z5,z6,z238]),(0,[z2,z3,z4,z239,z9,z5,z6])],[(0,[z0,z2,z14,z3,z4,z5,z6]),(0,[z186,z2,z3,z4,z50,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z240]),(0,[z2,z3,z4,z241,z9,z5,z6]),(0,[z2,z3,z4,z9,z242,z5,z6]),(0,[z2,z3,z4,z243,z9,z5,z6]),(1,[z2,z3,z4,z9,z6,z244])]],
   [[(0,[z2,z14,z3,z4,z128,z5,z6]),(0,[z127,z2,z3,z4,z69,z5,z6])],[(0,[z2,z3,z4,z9,z5,z245,z6]),(0,[z129,z11,z2,z3,z4,z9,z6]),(0,[z2,z16,z3,z4,z9,z6,z118]),(0,[z2,z3,z4,z9,z246,z5,z6]),(0,[z11,z112,z2,z3,z4,z9,z6]),(0,[z2,z3,z247,z4,z9,z5,z6])],[(0,[z11,z175,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z248,z5,z6])],[(0,[z2,z3,z4,z249,z50,z9,z6]),(0,[z2,z3,z4,z9,z250,z5,z6]),(1,[z2,z14,z3,z4,z5,z6]),(0,[z1,z2,z3,z171,z4,z5,z6]),(0,[z229,z86,z2,z3,z4,z9,z5]),(0,[z2,z3,z4,z251,z9,z5,z6]),(0,[z2,z3,z252,z4,z9,z5,z6]),(0,[z2,z3,z253,z4,z9,z5,z6])],[(0,[z2,z254,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z255,z5,z6]),(0,[z2,z16,z3,z4,z9,z53,z6])],[(0,[z41,z2,z3,z4,z9,z5,z6]),(0,[z256,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z257]),(0,[z258,z2,z3,z4,z9,z5,z6]),(0,[z2,z16,z3,z4,z15,z9,z6]),(0,[z2,z16,z3,z4,z9,z5,z259]),(0,[z2,z3,z4,z9,z185,z5,z61]),(0,[z2,z3,z4,z260,z9,z128,z5]),(0,[z261,z2,z3,z4,z9,z5,z6])],[(0,[z262,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z263,z50,z9,z5]),(0,[z2,z3,z4,z40,z264,z5,z6])],[(0,[z1,z2,z3,z4,z15,z5,z6]),(0,[z2,z3,z4,z265,z9,z5,z6]),(1,[z2,z3,z145,z9,z64,z6]),(0,[z2,z3,z4,z139,z9,z5,z6])]],
   [[(1,[z2,z3,z4,z9,z209,z6]),(0,[z2,z3,z4,z9,z266,z5,z6]),(0,[z49,z2,z28,z4,z9,z5,z6]),(0,[z2,z16,z3,z4,z9,z25,z6]),(1,[z2,z3,z9,z5,z267,z6]),(0,[z2,z3,z4,z9,z5,z6,z268])],[(0,[z269,z2,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z193,z4,z5,z6]),(0,[z2,z3,z4,z270,z9,z5,z6]),(0,[z2,z3,z4,z9,z271,z5,z6]),(0,[z2,z3,z4,z9,z272,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z273]),(0,[z2,z3,z4,z274,z9,z5,z6])],[(0,[z2,z3,z4,z275,z9,z5,z6]),(0,[z2,z3,z4,z9,z276,z5,z6]),(0,[z1,z2,z277,z3,z4,z5,z6]),(0,[z2,z3,z4,z213,z9,z5,z6]),(0,[z278,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z279])],[(0,[z3,z4,z19,z9,z70,z5,z6]),(0,[z1,z2,z3,z4,z42,z5,z6]),(1,[z49,z2,z50,z9,z5,z6]),(1,[z2,z3,z4,z280,z9,z6]),(0,[z2,z16,z3,z4,z9,z6,z48]),(1,[z2,z3,z4,z9,z5,z133]),(1,[z2,z16,z4,z9,z53,z6]),(0,[z86,z2,z3,z4,z9,z5,z6]),(0,[z281,z2,z3,z4,z9,z5,z6])],[(1,[z2,z282,z3,z4,z5,z6]),(0,[z91,z2,z3,z4,z9,z5,z6]),(0,[z2,z16,z3,z4,z50,z9,z6]),(0,[z2,z3,z4,z9,z283,z5,z6])],[(0,[z2,z3,z4,z9,z5,z6,z284]),(0,[z285,z1,z2,z3,z4,z5,z6]),(0,[z1,z127,z2,z3,z4,z5,z6]),(0,[z112,z2,z14,z3,z4,z5,z6]),(0,[z2,z286,z3,z4,z9,z5,z6]),(0,[z287,z2,z3,z4,z9,z5,z6])],[(0,[z33,z2,z14,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z50,z5,z6]),(1,[z2,z14,z3,z4,z5,z78]),(0,[z285,z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z6,z288])],[(0,[z2,z282,z3,z8,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z289]),(0,[z2,z290,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z31,z5,z6]),(0,[z2,z3,z4,z38,z9,z6,z62])]],
   [[(0,[z291,z2,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z4,z5,z26,z6]),(0,[z91,z43,z3,z4,z9,z5,z6]),(0,[z229,z1,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z9,z292,z6]),(0,[z11,z2,z44,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z293,z6]),(0,[z2,z3,z4,z294,z9,z5,z6])],[(0,[z169,z3,z60,z4,z9,z5,z6]),(0,[z11,z2,z3,z4,z9,z61,z6]),(0,[z11,z2,z3,z4,z40,z9,z6]),(0,[z229,z2,z16,z3,z4,z9,z6])],[(0,[z295,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z166,z4,z9,z5,z6]),(0,[z2,z14,z3,z4,z50,z5,z6]),(0,[z2,z3,z4,z9,z5,z296,z6]),(0,[z2,z3,z4,z9,z5,z6,z297])],[(0,[z2,z3,z4,z9,z298,z5,z6]),(0,[z43,z3,z4,z9,z5,z6,z118]),(0,[z1,z91,z2,z3,z4,z5,z6]),(0,[z2,z16,z3,z4,z9,z64,z6]),(0,[z299,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z300,z9,z5,z6])],[(0,[z0,z12,z3,z4,z9,z5,z6]),(0,[z301,z2,z3,z8,z4,z9,z5]),(1,[z2,z3,z4,z9,z109,z6]),(0,[z2,z3,z4,z9,z77,z5,z6]),(0,[z302,z2,z3,z4,z9,z5,z6])],[(0,[z0,z2,z3,z4,z9,z5,z6]),(0,[z303,z2,z3,z4,z9,z5,z6]),(0,[z304,z2,z3,z4,z9,z5,z6]),(1,[z2,z3,z4,z9,z5,z305]),(0,[z2,z14,z3,z4,z5,z96,z6])],[(0,[z2,z3,z306,z4,z9,z5,z6]),(0,[z2,z3,z79,z4,z9,z5,z118])],[(0,[z2,z3,z4,z9,z26,z6,z62])]],
   [[(0,[z307,z2,z3,z4,z9,z5,z6]),(0,[z1,z59,z2,z3,z4,z5,z6]),(1,[z11,z2,z14,z3,z4,z6]),(0,[z2,z14,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z308,z5,z6]),(1,[z2,z3,z4,z9,z309,z5]),(0,[z2,z3,z4,z310,z9,z5,z6]),(0,[z311,z2,z3,z4,z9,z5,z6])],[(1,[z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z312,z9,z5,z6]),(1,[z33,z169,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z172,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z313]),(0,[z314,z2,z3,z4,z9,z5,z6])],[(0,[z2,z3,z4,z315,z9,z5,z6]),(0,[z2,z3,z4,z316,z9,z5,z6]),(0,[z43,z2,z3,z4,z9,z5,z29]),(1,[z2,z16,z3,z4,z9,z259])],[(0,[z317,z2,z3,z4,z9,z5,z6]),(0,[z318,z2,z3,z4,z9,z5,z6]),(0,[z2,z4,z15,z9,z77,z5,z6]),(0,[z319,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z320,z5,z6]),(0,[z2,z3,z4,z321,z9,z5,z6]),(0,[z322,z2,z3,z4,z9,z5,z6])],[(0,[z2,z3,z323,z4,z9,z5,z6]),(0,[z2,z3,z4,z324,z9,z5,z26]),(0,[z2,z3,z4,z325,z9,z5,z6]),(0,[z2,z14,z3,z4,z185,z5,z6]),(0,[z2,z3,z4,z9,z5,z326,z6]),(0,[z2,z3,z4,z9,z5,z6,z327])],[],[(0,[z2,z3,z4,z9,z5,z6,z328]),(0,[z2,z3,z4,z329,z9,z5,z6]),(0,[z2,z3,z4,z19,z9,z5,z6]),(0,[z18,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z143,z163]),(0,[z2,z3,z4,z9,z63,z6,z62]),(0,[z330,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z185,z6,z39])],[(0,[z2,z16,z3,z4,z9,z26,z6]),(0,[z2,z3,z4,z9,z64,z26,z6]),(1,[z2,z3,z4,z9,z32,z6]),(0,[z2,z3,z69,z9,z128,z5,z6])]],
   [[(0,[z2,z282,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z70,z128,z5,z6]),(0,[z2,z3,z4,z9,z331,z5,z6]),(0,[z2,z3,z332,z4,z9,z5,z6]),(0,[z333,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z25,z5,z6]),(0,[z2,z3,z4,z9,z25,z185,z6]),(0,[z334,z2,z3,z4,z9,z5,z6])],[(0,[z335,z2,z3,z4,z9,z5,z6]),(0,[z2,z336,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z337,z6]),(0,[z338,z2,z3,z4,z9,z5,z6]),(0,[z11,z2,z3,z4,z9,z320,z6]),(0,[z2,z4,z9,z53,z5,z173,z6])],[(0,[z339,z2,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z4,z340,z5,z6])],[(0,[z112,z2,z3,z4,z9,z5,z6])],[(0,[z33,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z341,z9,z5,z6]),(0,[z2,z3,z4,z342,z9,z5,z6]),(0,[z343,z2,z3,z4,z9,z5,z6]),(0,[z344,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z345,z5,z6]),(0,[z2,z14,z28,z3,z4,z5,z6]),(1,[z2,z3,z4,z9,z5,z78]),(0,[z346,z2,z3,z4,z9,z5,z6])],[(0,[z12,z2,z3,z60,z9,z5,z6]),(0,[z347,z2,z3,z4,z9,z5,z6]),(0,[z348,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z349,z5,z6])],[(0,[z0,z11,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z6,z350]),(0,[z2,z3,z4,z9,z351,z5,z6]),(0,[z2,z3,z4,z352,z9,z5,z6])],[(0,[z132,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z353,z9,z5,z6]),(1,[z1,z2,z4,z77,z5,z6]),(0,[z354,z2,z3,z4,z9,z5,z6])]],
   [[(0,[z2,z3,z4,z9,z5,z6,z355]),(0,[z2,z3,z4,z87,z5,z6,z48])],[(1,[z2,z3,z356,z9,z5,z6]),(0,[z2,z3,z4,z249,z9,z5,z6]),(0,[z2,z14,z3,z357,z4,z5,z6]),(0,[z11,z2,z3,z4,z160,z9,z6]),(0,[z2,z3,z358,z4,z9,z5,z6])],[(0,[z2,z3,z4,z9,z359,z5,z6]),(0,[z2,z3,z4,z9,z5,z360,z6]),(1,[z11,z2,z3,z4,z9,z6])],[(0,[z2,z3,z4,z361,z9,z5,z6]),(0,[z2,z3,z4,z362,z9,z5,z6]),(0,[z11,z2,z3,z4,z9,z185,z6]),(0,[z2,z16,z3,z4,z139,z9,z6]),(0,[z2,z3,z4,z9,z363,z5,z6])],[(0,[z2,z3,z4,z9,z5,z6,z364]),(0,[z365,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z366,z6]),(0,[z2,z3,z4,z9,z367,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z48])],[(0,[z2,z3,z4,z368,z9,z5,z6]),(0,[z2,z3,z4,z369,z9,z5,z6]),(0,[z1,z2,z3,z4,z139,z5,z6]),(1,[z2,z3,z4,z9,z5,z96]),(0,[z2,z3,z4,z9,z5,z6,z370]),(0,[z371,z2,z3,z4,z9,z5,z6])],[(0,[z2,z3,z4,z9,z70,z5,z6]),(0,[z2,z3,z4,z9,z372,z5,z6]),(0,[z2,z3,z373,z4,z9,z5,z6]),(0,[z2,z3,z374,z4,z9,z5,z6]),(0,[z2,z3,z375,z4,z9,z5,z6])],[(0,[z2,z3,z4,z9,z376,z5,z6]),(0,[z2,z16,z3,z4,z80,z9,z6]),(0,[z2,z3,z4,z9,z5,z6,z377]),(0,[z2,z3,z4,z9,z378,z5,z6])]],
   [[(0,[z379,z2,z3,z4,z9,z5,z6]),(0,[z12,z2,z3,z4,z9,z122,z6]),(0,[z2,z3,z4,z9,z5,z380,z6]),(0,[z2,z3,z4,z381,z9,z5,z6]),(0,[z2,z3,z4,z9,z382,z5,z6]),(0,[z383,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z143]),(0,[z2,z3,z4,z384,z9,z5,z6]),(0,[z385,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z386,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z387]),(0,[z2,z3,z4,z9,z388,z5,z6]),(0,[z2,z3,z389,z4,z9,z5,z6]),(1,[z2,z3,z4,z390,z5,z6])],[(0,[z2,z3,z4,z391,z9,z5,z6]),(0,[z2,z14,z3,z4,z139,z5,z6]),(0,[z2,z3,z189,z4,z9,z5,z6]),(0,[z2,z3,z4,z392,z9,z5,z6])],[(0,[z2,z393,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z394,z9,z5,z6]),(0,[z395,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z396,z5,z6]),(0,[z2,z3,z4,z397,z9,z5,z6])],[(0,[z398,z2,z3,z4,z9,z5,z6]),(0,[z2,z16,z3,z166,z4,z9,z6]),(0,[z177,z2,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z4,z5,z6,z163]),(0,[z2,z3,z4,z9,z309,z5,z63])],[(0,[z2,z399,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z400,z5,z6]),(0,[z401,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z402,z5,z6]),(0,[z18,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z403,z9,z5,z6]),(0,[z2,z14,z3,z4,z5,z6,z143]),(0,[z2,z3,z404,z4,z9,z5,z6])],[(0,[z2,z3,z4,z9,z405,z5,z6]),(0,[z2,z14,z3,z4,z80,z5,z6]),(0,[z2,z3,z4,z9,z5,z406,z6]),(0,[z1,z2,z3,z166,z4,z5,z6]),(0,[z2,z14,z4,z15,z9,z5,z6]),(0,[z2,z3,z4,z128,z5,z6,z62]),(0,[z2,z3,z4,z31,z5,z6,z62]),(0,[z2,z3,z4,z9,z407,z5,z6])],[(0,[z59,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z19,z5,z6,z62]),(0,[z2,z3,z408,z4,z9,z5,z6]),(0,[z229,z2,z4,z9,z5,z61,z6]),(0,[z2,z3,z4,z69,z9,z5,z6]),(1,[z2,z3,z4,z139,z25,z6]),(0,[z2,z3,z4,z409,z9,z5,z6])],[(0,[z2,z3,z4,z9,z5,z410,z6]),(0,[z2,z3,z4,z9,z5,z6,z411]),(0,[z2,z16,z3,z145,z4,z9,z6]),(0,[z2,z3,z4,z52,z9,z5,z6]),(0,[z2,z3,z4,z9,z412,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z413]),(0,[z2,z3,z4,z414,z9,z5,z6]),(0,[z2,z3,z4,z160,z9,z6,z244])]],
   [[(0,[z2,z14,z3,z4,z5,z6,z39]),(0,[z11,z2,z3,z4,z87,z9,z6]),(0,[z2,z3,z4,z9,z5,z415,z6]),(0,[z86,z2,z3,z79,z9,z5,z6]),(0,[z2,z3,z4,z9,z416,z5,z6]),(0,[z2,z3,z4,z9,z264,z5,z6])],[(0,[z2,z3,z4,z9,z26,z63,z6]),(0,[z1,z2,z3,z145,z4,z5,z6]),(0,[z2,z3,z4,z87,z9,z5,z48])],[(0,[z41,z3,z4,z9,z70,z5,z6]),(0,[z2,z3,z4,z9,z5,z417,z6]),(0,[z127,z2,z3,z4,z9,z326,z6])],[(1,[z2,z3,z4,z9,z5,z418]),(0,[z2,z3,z4,z9,z5,z419,z6]),(0,[z1,z2,z3,z4,z5,z6,z48]),(0,[z2,z420,z14,z3,z4,z5,z6]),(0,[z2,z421,z14,z3,z4,z5,z6]),(1,[z112,z2,z3,z9,z63,z6]),(0,[z2,z3,z422,z4,z9,z5,z6]),(0,[z86,z2,z3,z4,z9,z5,z29]),(0,[z423,z2,z3,z4,z9,z5,z6])],[(0,[z11,z33,z2,z3,z4,z9,z6]),(1,[z2,z3,z4,z9,z5,z364]),(0,[z2,z14,z3,z4,z19,z5,z6]),(0,[z91,z2,z3,z4,z9,z5,z29]),(0,[z49,z2,z3,z50,z9,z5,z6]),(0,[z2,z3,z4,z280,z9,z77,z6])],[(0,[z2,z424,z3,z4,z9,z5,z6]),(0,[z11,z41,z2,z3,z4,z9,z6]),(0,[z1,z2,z3,z4,z70,z5,z6]),(0,[z2,z3,z425,z4,z9,z5,z6]),(1,[z426,z2,z3,z4,z9,z5]),(1,[z2,z3,z4,z321,z5,z6]),(0,[z2,z3,z145,z9,z64,z5,z6])],[(0,[z2,z3,z4,z427,z9,z5,z6]),(1,[z2,z3,z4,z249,z9,z6]),(0,[z2,z3,z166,z4,z250,z5,z6]),(0,[z2,z3,z4,z9,z5,z428,z6]),(0,[z2,z429,z3,z4,z9,z5,z6])],[(0,[z0,z2,z8,z4,z9,z5,z6]),(0,[z301,z2,z3,z4,z9,z5,z6]),(0,[z33,z2,z3,z4,z405,z5,z6]),(0,[z2,z3,z4,z9,z5,z418,z6]),(0,[z430,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z431,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z128,z5,z6]),(0,[z2,z3,z4,z432,z9,z5,z6]),(0,[z2,z3,z145,z4,z9,z5,z6]),(0,[z2,z3,z4,z433,z9,z5,z6])]],
   [[(0,[z181,z2,z3,z4,z9,z5,z6]),(0,[z434,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z435,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z26,z6]),(0,[z436,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z437,z5,z6])],[(0,[z33,z169,z3,z4,z9,z5,z6]),(0,[z59,z2,z3,z60,z9,z5,z6]),(0,[z2,z3,z4,z9,z25,z42,z6]),(0,[z1,z2,z3,z4,z210,z5,z6]),(0,[z1,z2,z3,z4,z64,z5,z6]),(0,[z11,z2,z14,z3,z4,z9,z6]),(0,[z11,z2,z3,z4,z9,z6,z62]),(0,[z438,z2,z3,z4,z9,z5,z6])],[(0,[z439,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z440,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z441]),(1,[z2,z14,z4,z15,z5,z6]),(0,[z2,z16,z3,z4,z9,z6,z163])],[(0,[z2,z3,z4,z9,z5,z442,z6]),(1,[z2,z28,z166,z9,z5,z6]),(0,[z2,z16,z3,z4,z9,z6,z143]),(0,[z2,z3,z4,z40,z9,z5,z143])],[(0,[z11,z2,z3,z79,z4,z9,z6])],[(0,[z0,z33,z3,z4,z9,z5,z6]),(0,[z183,z2,z3,z4,z9,z5,z6]),(0,[z18,z11,z2,z3,z4,z9,z6]),(1,[z2,z3,z4,z250,z5,z6]),(0,[z2,z14,z3,z4,z64,z5,z6]),(0,[z2,z3,z4,z9,z5,z96,z6]),(1,[z2,z3,z4,z52,z5,z6]),(0,[z443,z2,z3,z4,z9,z5,z6])],[(0,[z11,z2,z3,z8,z4,z9,z6]),(0,[z2,z161,z3,z8,z4,z9,z6]),(0,[z43,z2,z3,z4,z9,z5,z118]),(0,[z444,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z50,z9,z5,z6]),(0,[z2,z16,z3,z193,z4,z9,z6])],[(0,[z229,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z445,z5,z6]),(0,[z2,z16,z3,z4,z9,z6,z39]),(0,[z2,z3,z4,z9,z5,z29,z143]),(0,[z2,z3,z4,z9,z446,z5,z6]),(0,[z2,z3,z4,z40,z9,z5,z39])]],
   [[(0,[z2,z3,z4,z447,z9,z5,z6]),(0,[z2,z3,z60,z4,z9,z5,z448]),(0,[z1,z2,z3,z193,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z449,z6])],[(0,[z175,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z450,z4,z9,z5,z6]),(0,[z2,z3,z4,z451,z9,z5,z6]),(0,[z2,z3,z4,z38,z9,z25,z6]),(0,[z452,z2,z3,z4,z9,z5,z6])],[(0,[z43,z169,z3,z4,z9,z5,z6]),(0,[z2,z3,z453,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z51]),(0,[z2,z3,z4,z9,z61,z6,z221]),(0,[z2,z3,z4,z454,z9,z5,z6])],[(0,[z2,z3,z4,z324,z9,z5,z6]),(0,[z11,z2,z16,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z455,z6]),(0,[z2,z3,z4,z9,z456,z5,z6])],[(0,[z59,z2,z3,z4,z9,z5,z6]),(0,[z11,z2,z3,z4,z9,z42,z6]),(0,[z2,z16,z3,z4,z9,z259,z6]),(0,[z2,z16,z3,z4,z9,z47,z6]),(0,[z2,z3,z4,z9,z457,z5,z6]),(0,[z2,z3,z4,z9,z185,z5,z6])],[(0,[z12,z169,z3,z4,z9,z5,z6]),(0,[z175,z3,z4,z9,z5,z26,z6]),(0,[z2,z3,z4,z9,z5,z458,z6]),(0,[z2,z3,z4,z160,z9,z5,z61])],[(0,[z33,z2,z8,z4,z9,z5,z6]),(0,[z1,z175,z2,z3,z4,z5,z6]),(0,[z459,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z69,z5,z6,z62])],[(0,[z2,z3,z4,z9,z5,z460,z6]),(0,[z11,z2,z3,z60,z4,z9,z6]),(0,[z1,z2,z3,z4,z5,z26,z6]),(0,[z461,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z462,z6]),(0,[z2,z147,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z463,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z464]),(0,[z2,z465,z3,z4,z9,z5,z6]),(1,[z2,z3,z4,z9,z466,z6])]],
   [[(0,[z2,z3,z467,z4,z9,z5,z6]),(0,[z468,z2,z3,z4,z9,z5,z6]),(1,[z11,z2,z16,z4,z9,z6]),(0,[z2,z3,z4,z469,z9,z5,z6]),(0,[z127,z2,z3,z4,z128,z5,z6]),(0,[z470,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z139,z25,z5,z6])],[(1,[z2,z7,z3,z4,z9,z6]),(1,[z301,z2,z3,z4,z9,z5]),(0,[z471,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z472,z6]),(0,[z2,z421,z3,z4,z9,z5,z6]),(0,[z181,z11,z2,z3,z4,z9,z6]),(0,[z473,z2,z3,z4,z9,z5,z6])],[(0,[z2,z3,z4,z9,z340,z5,z6]),(0,[z2,z3,z4,z9,z5,z474,z6]),(0,[z2,z3,z4,z9,z5,z6,z475])],[(0,[z2,z3,z8,z4,z9,z5,z6]),(0,[z2,z16,z169,z3,z4,z9,z6]),(0,[z476,z2,z3,z4,z50,z9,z6]),(0,[z2,z3,z4,z9,z5,z6,z477]),(0,[z2,z3,z4,z139,z69,z5,z6])],[(0,[z129,z2,z3,z4,z9,z42,z6]),(0,[z11,z2,z3,z4,z38,z9,z6]),(0,[z2,z3,z4,z478,z5,z61,z6]),(1,[z2,z3,z4,z260,z9,z5]),(0,[z2,z3,z4,z40,z38,z9,z6])],[(0,[z1,z2,z169,z3,z4,z5,z6]),(0,[z479,z2,z3,z4,z9,z5,z6]),(0,[z3,z60,z4,z80,z9,z5,z6]),(0,[z2,z3,z4,z9,z42,z6,z62]),(0,[z2,z28,z3,z4,z9,z5,z6]),(0,[z480,z2,z3,z4,z9,z5,z6])],[(0,[z12,z2,z3,z4,z481,z5,z6]),(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z482,z5,z6]),(0,[z127,z2,z3,z193,z9,z5,z6]),(1,[z2,z3,z4,z40,z38,z9])],[(0,[z1,z12,z2,z3,z4,z5,z6]),(0,[z49,z2,z14,z3,z4,z5,z6]),(0,[z49,z2,z3,z79,z9,z5,z6]),(0,[z483,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z484,z6]),(0,[z2,z3,z79,z4,z9,z5,z163])]],
   [[(0,[z2,z3,z485,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z25,z63,z6])],[(0,[z2,z169,z3,z4,z9,z5,z6]),(0,[z2,z14,z169,z3,z4,z5,z6]),(0,[z18,z3,z4,z19,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z486]),(0,[z229,z2,z3,z4,z9,z5,z61]),(0,[z487,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z488,z9,z5,z6])],[(0,[z2,z489,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z490,z9,z5,z6]),(0,[z285,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z491]),(0,[z215,z2,z3,z4,z9,z5,z6])],[(0,[z1,z2,z3,z4,z185,z5,z6]),(0,[z2,z3,z4,z9,z5,z492,z6]),(1,[z2,z3,z4,z172,z5,z6]),(0,[z2,z3,z4,z493,z9,z5,z6])],[(0,[z33,z2,z3,z4,z9,z58,z6]),(1,[z2,z3,z4,z9,z122,z6]),(0,[z41,z2,z3,z4,z70,z5,z6]),(0,[z1,z43,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z494,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z61,z163]),(0,[z2,z3,z4,z9,z5,z6,z495]),(0,[z2,z3,z4,z9,z496,z5,z6])],[(0,[z2,z3,z497,z4,z9,z5,z6]),(0,[z2,z3,z498,z4,z9,z5,z6]),(0,[z2,z16,z3,z485,z4,z9,z6]),(0,[z229,z2,z3,z4,z9,z5,z6]),(1,[z2,z3,z4,z9,z174,z6]),(0,[z2,z3,z4,z9,z5,z499,z6]),(0,[z2,z3,z4,z87,z139,z5,z6])],[(0,[z2,z3,z4,z139,z70,z5,z6]),(0,[z500,z2,z3,z4,z9,z5,z6]),(0,[z501,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z207,z4,z9,z5,z6])],[(0,[z2,z502,z3,z4,z9,z5,z6])]],
   [[(0,[z2,z3,z503,z4,z9,z5,z6]),(0,[z2,z14,z44,z3,z4,z5,z6]),(0,[z461,z11,z2,z3,z4,z9,z6]),(0,[z11,z2,z3,z4,z69,z9,z6]),(0,[z2,z3,z4,z31,z9,z5,z6]),(0,[z2,z3,z4,z139,z9,z6,z62]),(1,[z2,z3,z4,z87,z5,z48])],[(0,[z2,z3,z504,z4,z9,z5,z6]),(0,[z2,z3,z4,z505,z9,z5,z6]),(0,[z175,z2,z3,z4,z506,z5,z6]),(0,[z2,z16,z28,z3,z4,z9,z6]),(0,[z2,z14,z3,z4,z40,z5,z6]),(0,[z468,z11,z2,z3,z4,z9,z6]),(0,[z92,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z507])],[(0,[z2,z3,z4,z9,z5,z508,z6]),(0,[z2,z3,z4,z9,z509,z5,z6]),(1,[z229,z2,z4,z9,z5,z61]),(0,[z2,z3,z4,z9,z5,z29,z61])],[(0,[z2,z3,z4,z9,z204,z5,z6]),(0,[z510,z2,z3,z4,z9,z5,z6]),(0,[z1,z2,z28,z3,z4,z5,z6]),(0,[z2,z3,z166,z4,z9,z276,z6]),(0,[z1,z86,z2,z3,z4,z5,z6]),(0,[z11,z2,z3,z4,z9,z63,z6]),(0,[z2,z3,z4,z9,z5,z6,z163])],[(0,[z2,z393,z3,z8,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z511]),(0,[z2,z3,z79,z4,z9,z5,z106]),(0,[z11,z2,z3,z4,z9,z77,z6]),(0,[z2,z3,z4,z9,z5,z6,z143]),(0,[z2,z3,z4,z5,z61,z6,z234]),(0,[z512,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z513]),(0,[z2,z3,z4,z87,z9,z47,z5])],[(0,[z426,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z85,z9,z5,z6])],[(0,[z2,z3,z4,z9,z5,z6,z514]),(0,[z2,z14,z3,z4,z5,z515,z6]),(0,[z2,z44,z4,z9,z5,z6,z143]),(0,[z2,z3,z4,z9,z5,z267,z6]),(0,[z2,z516,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z517,z6]),(0,[z2,z3,z518,z4,z9,z5,z6])],[(0,[z12,z2,z28,z3,z9,z5,z6]),(0,[z86,z2,z3,z4,z9,z5,z118]),(0,[z2,z28,z3,z50,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z519]),(0,[z2,z16,z3,z4,z9,z5,z133]),(0,[z2,z3,z4,z9,z520,z5,z6])]],
   [[(0,[z2,z3,z4,z9,z5,z6,z521]),(0,[z2,z3,z467,z8,z4,z9,z5]),(0,[z11,z2,z3,z4,z9,z70,z6]),(0,[z91,z2,z3,z4,z9,z5,z118]),(0,[z2,z3,z4,z9,z5,z6,z522]),(0,[z1,z2,z3,z4,z5,z6,z486]),(0,[z127,z2,z16,z3,z4,z9,z6]),(1,[z2,z3,z4,z451,z5,z6]),(0,[z2,z523,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z160,z47,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z39])],[(0,[z524,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z61,z106]),(0,[z49,z2,z3,z4,z9,z5,z305]),(1,[z1,z2,z14,z4,z5,z6]),(0,[z2,z525,z3,z4,z9,z5,z6])],[(0,[z2,z7,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z19,z69,z5,z6]),(0,[z175,z2,z3,z4,z9,z42,z6]),(1,[z2,z3,z4,z9,z276,z6]),(0,[z2,z526,z3,z4,z9,z5,z6])],[(1,[z2,z3,z4,z527,z9,z5]),(0,[z3,z4,z9,z5,z106,z6,z118]),(0,[z11,z2,z3,z4,z9,z106,z6]),(0,[z2,z3,z4,z107,z9,z5,z6]),(0,[z2,z3,z4,z15,z9,z6,z51])],[(0,[z2,z3,z4,z9,z5,z184,z6]),(0,[z2,z528,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z529,z9,z5,z6]),(0,[z11,z2,z3,z4,z9,z128,z6]),(0,[z2,z3,z4,z478,z9,z5,z6])],[(0,[z530,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z531,z4,z9,z5,z6]),(0,[z532,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z448]),(0,[z49,z2,z3,z4,z9,z5,z6]),(1,[z11,z2,z4,z9,z173,z6]),(0,[z2,z3,z4,z9,z5,z259,z6])],[(0,[z2,z3,z4,z533,z9,z5,z6]),(0,[z534,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z535,z5,z6]),(0,[z229,z11,z2,z3,z4,z9,z6]),(1,[z2,z3,z536,z9,z5,z6]),(0,[z2,z3,z4,z537,z9,z5,z6])],[(0,[z0,z3,z8,z4,z9,z5,z6]),(0,[z59,z2,z3,z4,z9,z5,z364]),(0,[z538,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z16,z3,z4,z6]),(0,[z501,z11,z2,z3,z4,z9,z6])]],
   [[(0,[z2,z3,z4,z9,z5,z539,z6]),(0,[z540,z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z541,z9,z5,z6]),(0,[z2,z3,z542,z4,z9,z5,z6]),(0,[z2,z3,z4,z38,z9,z185,z5])],[(0,[z2,z3,z4,z87,z9,z5,z143]),(0,[z543,z2,z3,z4,z9,z5,z6]),(0,[z2,z544,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z545,z9,z5,z6]),(0,[z2,z3,z4,z546,z9,z5,z6])],[(0,[z2,z3,z4,z9,z547,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z163]),(0,[z11,z2,z3,z4,z548,z9,z6]),(0,[z2,z3,z79,z4,z160,z9,z5])],[(0,[z2,z3,z356,z4,z9,z5,z6]),(1,[z12,z3,z80,z9,z5,z6]),(0,[z2,z16,z3,z4,z160,z9,z6]),(0,[z229,z2,z3,z79,z4,z9,z5]),(0,[z2,z3,z4,z9,z128,z5,z6]),(0,[z112,z2,z3,z145,z9,z5,z6])],[(0,[z183,z2,z3,z8,z9,z5,z6]),(0,[z1,z2,z3,z4,z80,z5,z6]),(1,[z2,z3,z4,z506,z5,z6]),(0,[z11,z2,z3,z4,z9,z6,z118]),(0,[z2,z3,z4,z9,z5,z106,z143]),(0,[z2,z549,z3,z4,z9,z5,z6]),(0,[z2,z3,z79,z4,z9,z185,z5])],[(0,[z2,z550,z3,z4,z9,z5,z6]),(1,[z383,z3,z4,z9,z5,z6]),(0,[z2,z16,z3,z4,z9,z5,z6]),(0,[z2,z16,z3,z4,z9,z185,z6]),(1,[z2,z3,z4,z54,z9,z6]),(0,[z2,z3,z4,z9,z64,z5,z6])],[(0,[z41,z2,z16,z3,z4,z9,z6]),(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z551,z9,z5,z6]),(0,[z2,z3,z4,z552,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z553])],[(1,[z2,z3,z4,z405,z5,z6]),(0,[z2,z3,z4,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z42,z63,z6]),(0,[z2,z3,z4,z9,z554,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z39]),(0,[z1,z2,z3,z4,z47,z5,z6]),(0,[z2,z14,z3,z4,z21,z5,z6]),(0,[z11,z2,z3,z4,z9,z53,z6]),(0,[z229,z2,z44,z4,z9,z5,z6]),(0,[z2,z3,z145,z4,z9,z63,z6])]],
   [[(1,[z2,z3,z4,z9,z5,z521]),(1,[z2,z3,z4,z9,z555,z5]),(0,[z2,z3,z556,z4,z9,z5,z6]),(1,[z2,z3,z4,z107,z5,z6]),(1,[z476,z2,z3,z4,z9,z6]),(0,[z2,z14,z3,z4,z9,z5,z96]),(0,[z11,z2,z3,z4,z15,z9,z6]),(0,[z2,z557,z3,z4,z9,z5,z6])],[(0,[z2,z16,z3,z4,z19,z9,z6]),(0,[z2,z3,z558,z4,z9,z5,z6]),(0,[z2,z14,z3,z4,z5,z29,z6]),(0,[z2,z14,z3,z4,z160,z5,z6])],[(0,[z2,z3,z4,z9,z5,z559,z6]),(1,[z2,z3,z4,z264,z5,z6])],[(0,[z1,z2,z3,z4,z19,z5,z6]),(0,[z2,z3,z4,z9,z5,z560,z6]),(1,[z2,z3,z4,z9,z5,z65]),(0,[z2,z14,z3,z4,z47,z5,z6]),(0,[z11,z2,z3,z4,z9,z25,z6]),(1,[z2,z3,z4,z9,z6,z221]),(0,[z2,z3,z4,z9,z561,z5,z6])],[(0,[z2,z3,z4,z9,z562,z5,z6]),(0,[z1,z2,z3,z4,z53,z5,z6]),(0,[z2,z14,z3,z4,z5,z6,z62]),(0,[z11,z2,z3,z4,z9,z173,z6]),(0,[z2,z3,z4,z9,z5,z6,z244]),(1,[z2,z3,z4,z160,z47,z5])],[(0,[z192,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z563,z5,z6]),(0,[z2,z3,z4,z527,z9,z5,z6]),(0,[z564,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z565]),(0,[z383,z3,z4,z50,z9,z5,z6]),(0,[z150,z2,z3,z4,z9,z5,z6]),(0,[z2,z566,z3,z4,z9,z5,z6]),(0,[z2,z567,z3,z4,z9,z5,z6])],[(0,[z2,z3,z4,z9,z568,z5,z6]),(1,[z91,z3,z4,z9,z5,z106]),(0,[z49,z11,z2,z3,z4,z9,z6]),(0,[z11,z127,z2,z3,z4,z9,z6]),(0,[z11,z2,z3,z4,z9,z6,z48]),(0,[z2,z3,z4,z569,z9,z5,z6])],[(0,[z570,z2,z3,z4,z9,z5,z6]),(1,[z2,z3,z4,z469,z5,z6]),(0,[z2,z200,z3,z4,z9,z5,z6]),(0,[z2,z3,z536,z4,z9,z5,z6])]],
   [[(0,[z2,z3,z4,z9,z5,z6,z571]),(0,[z2,z14,z3,z4,z53,z5,z6]),(0,[z11,z2,z3,z4,z31,z9,z6]),(0,[z2,z572,z3,z4,z9,z5,z6]),(0,[z86,z2,z3,z9,z5,z29,z6])],[(0,[z2,z28,z166,z4,z9,z5,z6]),(0,[z2,z3,z79,z4,z87,z9,z5])],[(1,[z2,z3,z4,z481,z5,z6]),(0,[z2,z28,z3,z79,z9,z5,z6]),(0,[z2,z16,z3,z4,z87,z9,z6]),(1,[z2,z3,z4,z5,z6,z234]),(0,[z573,z2,z3,z4,z9,z5,z6]),(0,[z574,z2,z3,z4,z9,z5,z6])],[(1,[z2,z3,z4,z575,z5,z6]),(0,[z2,z3,z4,z9,z5,z462,z6]),(0,[z576,z2,z14,z3,z4,z5,z6]),(0,[z2,z16,z3,z3,z4,z9,z6])],[(0,[z11,z91,z2,z3,z4,z9,z6]),(0,[z1,z2,z3,z4,z87,z5,z6]),(0,[z577,z2,z3,z4,z9,z5,z6])],[(0,[z2,z3,z4,z9,z5,z209,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z2,z3,z578,z4,z9,z5,z6])],[(0,[z2,z3,z4,z213,z9,z77,z6]),(0,[z11,z2,z3,z4,z9,z64,z6]),(0,[z579,z2,z3,z4,z9,z5,z6]),(0,[z2,z44,z3,z4,z9,z5,z143]),(0,[z2,z3,z4,z580,z9,z5,z6])],[(0,[z43,z2,z3,z4,z9,z5,z163]),(0,[z93,z2,z16,z3,z4,z9,z6]),(0,[z2,z4,z9,z5,z61,z6,z143]),(1,[z2,z3,z4,z478,z5,z6]),(0,[z2,z3,z4,z160,z9,z466,z6]),(0,[z2,z3,z4,z9,z581,z5,z6])]],
   [[(0,[z2,z14,z3,z4,z87,z5,z6]),(0,[z2,z16,z3,z4,z9,z29,z6])],[(0,[z582,z2,z3,z4,z9,z5,z6]),(0,[z169,z3,z4,z9,z5,z106,z6]),(0,[z2,z583,z3,z4,z9,z5,z6]),(0,[z11,z59,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z34,z5,z6]),(0,[z224,z2,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z3,z4,z5,z6]),(0,[z584,z2,z14,z3,z4,z5,z6]),(1,[z2,z3,z4,z446,z5,z6])],[(0,[z585,z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z586,z9,z5,z6])],[(0,[z12,z2,z3,z80,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z587,z6]),(0,[z18,z2,z3,z4,z70,z5,z6]),(0,[z2,z3,z4,z588,z9,z5,z6])],[(0,[z2,z3,z589,z4,z9,z5,z6]),(0,[z2,z3,z590,z4,z9,z5,z6]),(0,[z318,z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z87,z9,z5,z61])],[(1,[z2,z393,z3,z4,z5,z6]),(0,[z12,z2,z3,z4,z400,z5,z6]),(0,[z2,z3,z591,z4,z9,z5,z6]),(0,[z1,z2,z14,z3,z4,z5,z6])],[(0,[z33,z2,z3,z4,z575,z5,z6]),(0,[z2,z3,z4,z575,z9,z5,z6]),(0,[z2,z3,z4,z592,z9,z70,z5]),(1,[z2,z44,z4,z9,z5,z143]),(0,[z2,z3,z4,z9,z593,z5,z6])],[(1,[z0,z8,z4,z9,z5,z6]),(0,[z2,z3,z4,z594,z9,z5,z6]),(0,[z595,z2,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z4,z5,z61,z6]),(0,[z2,z3,z4,z596,z9,z5,z6]),(0,[z2,z3,z4,z47,z5,z6,z62]),(0,[z2,z3,z4,z9,z5,z597,z6]),(0,[z2,z3,z4,z598,z9,z5,z6])]],
   [[(0,[z2,z3,z4,z9,z5,z599,z6]),(0,[z144,z1,z2,z3,z4,z5,z6]),(0,[z1,z112,z2,z3,z4,z5,z6]),(0,[z2,z600,z3,z4,z9,z5,z6])],[(0,[z2,z14,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z601])],[(0,[z11,z2,z3,z4,z9,z26,z6]),(0,[z2,z3,z4,z9,z555,z5,z26]),(0,[z2,z602,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z603,z5,z6])],[(0,[z2,z3,z4,z9,z103,z5,z6]),(0,[z112,z2,z3,z4,z446,z5,z6]),(0,[z2,z3,z4,z604,z9,z5,z6]),(0,[z605,z2,z3,z4,z9,z5,z6])],[(1,[z2,z3,z4,z9,z58,z6]),(0,[z2,z420,z3,z4,z9,z5,z6]),(0,[z43,z2,z3,z4,z9,z5,z106]),(0,[z186,z2,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z79,z4,z5,z6]),(0,[z2,z3,z4,z160,z9,z5,z6])],[(0,[z33,z2,z16,z3,z4,z9,z6]),(0,[z606,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z607,z9,z5,z6]),(0,[z2,z3,z4,z608,z9,z5,z6])],[(0,[z2,z14,z3,z8,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z5,z6]),(0,[z2,z16,z3,z4,z9,z42,z6]),(0,[z609,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z515,z6]),(0,[z610,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z611,z5,z6])],[(0,[z0,z2,z3,z4,z9,z5,z612]),(0,[z2,z3,z613,z4,z9,z5,z6]),(0,[z2,z3,z4,z592,z9,z5,z6]),(0,[z2,z3,z4,z614,z9,z5,z6])]],
   [[(0,[z615,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z616,z9,z5,z6]),(0,[z2,z3,z9,z5,z267,z6,z143]),(0,[z2,z3,z4,z9,z32,z6,z143]),(0,[z2,z3,z4,z9,z5,z617,z6])],[(0,[z576,z2,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z618,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z619])],[(0,[z2,z3,z4,z9,z620,z5,z6]),(0,[z129,z2,z3,z4,z9,z26,z6]),(0,[z2,z3,z4,z9,z42,z64,z6]),(0,[z224,z11,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z621,z9,z5,z6]),(0,[z2,z3,z4,z139,z9,z25,z6])],[(1,[z2,z3,z4,z9,z5,z612]),(0,[z2,z3,z4,z9,z5,z622,z6]),(0,[z11,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z54,z9,z6,z143]),(0,[z2,z3,z4,z623,z9,z5,z6]),(1,[z2,z3,z4,z31,z6,z62])],[(0,[z49,z59,z2,z3,z9,z5,z6]),(0,[z2,z3,z4,z70,z5,z6,z62]),(0,[z11,z2,z16,z3,z4,z9,z6]),(0,[z2,z81,z16,z3,z4,z9,z6]),(0,[z2,z624,z3,z4,z9,z5,z6])],[(1,[z2,z3,z4,z592,z9,z5]),(0,[z2,z16,z44,z3,z4,z9,z6]),(0,[z2,z3,z79,z4,z40,z9,z5])],[(0,[z43,z2,z16,z3,z4,z9,z6]),(0,[z2,z14,z3,z4,z5,z63,z6]),(0,[z127,z2,z14,z3,z4,z5,z6]),(0,[z2,z16,z3,z4,z9,z61,z6]),(0,[z2,z16,z3,z4,z40,z9,z6]),(0,[z112,z2,z3,z4,z9,z63,z6])],[(0,[z2,z14,z3,z60,z4,z5,z6]),(0,[z2,z3,z4,z9,z625,z5,z6]),(0,[z49,z2,z3,z9,z5,z29,z6]),(0,[z1,z2,z44,z3,z4,z5,z6]),(0,[z584,z2,z3,z4,z9,z5,z6]),(1,[z2,z3,z4,z9,z326,z6]),(0,[z626,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z627,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z40,z5,z6]),(0,[z585,z2,z3,z4,z9,z5,z6])],[(0,[z2,z3,z60,z4,z9,z5,z6]),(0,[z12,z2,z16,z3,z4,z9,z6]),(0,[z2,z14,z3,z4,z5,z6,z78]),(0,[z2,z3,z357,z4,z9,z5,z6]),(0,[z2,z44,z3,z4,z9,z5,z61]),(0,[z2,z3,z4,z40,z9,z5,z61]),(0,[z628,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z629,z6]),(0,[z2,z3,z9,z5,z29,z6,z163])],[(0,[z2,z3,z356,z8,z9,z5,z6]),(0,[z43,z2,z3,z4,z160,z9,z5]),(0,[z2,z3,z166,z4,z325,z5,z6]),(0,[z2,z3,z4,z103,z5,z6,z143]),(0,[z2,z3,z193,z4,z9,z5,z6])],[(0,[z2,z3,z4,z630,z9,z5,z6]),(0,[z129,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z631,z5,z6]),(0,[z1,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z469,z5,z173,z6]),(0,[z2,z3,z4,z139,z128,z5,z6])],[(0,[z18,z1,z2,z3,z4,z5,z6]),(0,[z129,z2,z16,z3,z4,z9,z6]),(0,[z43,z2,z3,z4,z9,z185,z5]),(0,[z2,z14,z3,z4,z38,z5,z6]),(0,[z2,z3,z618,z4,z9,z5,z6]),(0,[z2,z3,z4,z632,z9,z5,z6]),(0,[z2,z3,z193,z69,z9,z5,z6]),(0,[z2,z3,z4,z9,z633,z5,z6]),(0,[z634,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z635,z9,z5,z6]),(0,[z636,z2,z3,z4,z9,z5,z6])],[(0,[z18,z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z185,z6,z62]),(0,[z2,z3,z4,z87,z160,z5,z6]),(0,[z2,z3,z4,z40,z9,z5,z6])],[(0,[z2,z14,z3,z4,z5,z106,z6]),(0,[z11,z2,z3,z166,z4,z9,z6]),(0,[z2,z3,z166,z4,z9,z360,z6]),(1,[z2,z14,z16,z3,z4,z6])],[(0,[z59,z2,z3,z80,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z637]),(0,[z459,z2,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z4,z9,z5,z6]),(0,[z609,z11,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z548,z9,z5,z6]),(0,[z2,z16,z3,z4,z632,z9,z6]),(0,[z2,z3,z4,z638,z9,z5,z6])]],
   [[(0,[z2,z3,z4,z639,z9,z5,z6]),(0,[z18,z41,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z321,z5,z6,z143]),(0,[z86,z2,z3,z4,z9,z5,z163]),(0,[z2,z3,z640,z4,z9,z5,z6])],[(0,[z91,z2,z3,z4,z9,z5,z163]),(1,[z2,z3,z4,z325,z5,z6]),(1,[z2,z3,z4,z9,z5,z259]),(0,[z2,z3,z4,z9,z5,z22,z6]),(0,[z2,z3,z4,z9,z5,z29,z6])],[(0,[z2,z3,z641,z4,z9,z5,z6]),(0,[z11,z2,z3,z145,z4,z9,z6])],[(0,[z11,z2,z3,z4,z167,z9,z6]),(0,[z2,z3,z4,z9,z642,z5,z6]),(0,[z2,z3,z4,z9,z47,z5,z6])],[(0,[z2,z3,z4,z9,z5,z643,z6]),(0,[z2,z3,z4,z390,z9,z5,z6])],[(0,[z12,z59,z3,z4,z9,z5,z6]),(0,[z644,z2,z3,z4,z9,z5,z6]),(1,[z2,z3,z4,z9,z360,z6]),(0,[z2,z14,z3,z4,z25,z5,z6]),(0,[z11,z2,z3,z4,z9,z492,z6]),(0,[z2,z16,z3,z4,z9,z63,z6]),(0,[z2,z3,z4,z9,z466,z5,z6])],[(0,[z2,z3,z4,z9,z89,z5,z6]),(0,[z2,z645,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z15,z9,z292,z6])],[(1,[z2,z3,z4,z324,z9,z5]),(0,[z2,z14,z3,z4,z5,z6,z118]),(0,[z2,z3,z536,z9,z5,z6,z143])]],
   [[(0,[z2,z3,z4,z9,z5,z65,z6]),(0,[z181,z1,z2,z3,z4,z5,z6]),(0,[z333,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z646,z5,z6]),(0,[z2,z14,z3,z4,z69,z5,z6]),(0,[z647,z2,z3,z4,z9,z5,z6]),(0,[z584,z11,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z53,z5,z6]),(0,[z2,z3,z4,z126,z9,z5,z6]),(0,[z127,z2,z3,z9,z128,z5,z6]),(0,[z2,z3,z4,z9,z648,z5,z6])],[(0,[z59,z3,z60,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z649,z5,z6]),(0,[z43,z2,z3,z4,z87,z9,z5]),(0,[z181,z2,z16,z3,z4,z9,z6]),(1,[z2,z3,z4,z85,z9,z5])],[(0,[z2,z14,z3,z4,z9,z5,z78]),(0,[z2,z3,z650,z4,z9,z5,z6])],[(0,[z651,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z652,z9,z5,z6]),(0,[z229,z91,z2,z3,z4,z9,z5]),(0,[z1,z2,z3,z4,z5,z180,z6])],[(0,[z2,z3,z4,z653,z9,z5,z6]),(0,[z654,z2,z3,z4,z9,z5,z6]),(0,[z127,z2,z3,z4,z9,z5,z6])],[(0,[z2,z16,z3,z4,z9,z106,z6]),(0,[z86,z2,z3,z4,z9,z5,z106]),(0,[z2,z3,z4,z263,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z201]),(0,[z112,z2,z3,z4,z451,z5,z6]),(0,[z2,z3,z655,z4,z9,z5,z6])],[(0,[z2,z656,z3,z4,z9,z5,z6]),(0,[z657,z2,z3,z4,z9,z5,z6]),(0,[z91,z2,z3,z4,z9,z5,z106]),(0,[z426,z2,z3,z4,z50,z9,z5]),(0,[z11,z2,z3,z4,z9,z6,z143]),(0,[z2,z3,z4,z38,z9,z5,z6]),(0,[z658,z2,z3,z4,z9,z5,z6])],[(0,[z0,z2,z3,z4,z9,z5,z521]),(0,[z659,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z660,z4,z9,z5,z6]),(0,[z2,z3,z4,z527,z9,z70,z5]),(0,[z2,z3,z4,z15,z9,z5,z6]),(0,[z2,z14,z3,z4,z5,z173,z6]),(0,[z2,z3,z4,z160,z9,z5,z48]),(0,[z2,z3,z4,z661,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z662])]],
   [[(0,[z2,z3,z4,z9,z5,z663,z6]),(0,[z2,z3,z4,z9,z664,z5,z6]),(0,[z2,z3,z4,z9,z5,z665,z6]),(0,[z1,z2,z3,z4,z5,z29,z6]),(0,[z1,z2,z3,z4,z160,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z666])],[(1,[z2,z3,z4,z400,z5,z6]),(1,[z175,z3,z4,z9,z26,z6]),(0,[z229,z43,z2,z3,z4,z9,z5]),(0,[z49,z2,z3,z166,z9,z5,z6]),(0,[z2,z3,z4,z667,z9,z5,z6]),(1,[z11,z1,z2,z3,z4,z6]),(0,[z11,z2,z3,z193,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z6,z668]),(0,[z2,z3,z4,z9,z5,z669,z6]),(0,[z2,z3,z4,z31,z9,z6,z62])],[(0,[z2,z3,z4,z19,z128,z5,z6]),(0,[z175,z2,z16,z3,z4,z9,z6]),(0,[z11,z2,z3,z4,z9,z6,z39]),(0,[z2,z3,z79,z4,z9,z5,z6])],[(0,[z2,z3,z4,z9,z670,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z62]),(0,[z2,z16,z3,z4,z125,z9,z6]),(0,[z2,z3,z4,z671,z9,z5,z6]),(1,[z2,z3,z4,z9,z185,z39])],[(0,[z538,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z672]),(0,[z476,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z673,z9,z5,z6]),(0,[z540,z2,z3,z4,z9,z5,z6]),(0,[z674,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z40,z390,z5,z6])],[(0,[z0,z3,z60,z4,z9,z5,z6]),(0,[z59,z2,z16,z3,z4,z9,z6]),(0,[z112,z2,z3,z9,z5,z63,z6]),(0,[z2,z3,z4,z9,z675,z5,z6]),(0,[z2,z3,z4,z9,z676,z5,z6])],[(0,[z2,z3,z4,z9,z5,z677,z6]),(0,[z2,z3,z4,z678,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z679]),(0,[z2,z3,z4,z9,z5,z680,z6]),(0,[z2,z3,z4,z681,z9,z5,z6]),(0,[z2,z277,z3,z4,z9,z5,z6]),(0,[z11,z2,z549,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z25,z64,z6]),(0,[z682,z2,z3,z4,z9,z5,z6])],[(0,[z41,z2,z3,z4,z9,z89,z6]),(1,[z2,z3,z4,z263,z9,z5]),(0,[z2,z3,z4,z9,z5,z683,z6]),(0,[z11,z2,z3,z4,z9,z47,z6]),(1,[z2,z16,z3,z4,z9,z133]),(0,[z86,z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z61,z6]),(0,[z2,z3,z4,z9,z684,z5,z6]),(0,[z2,z3,z4,z9,z685,z5,z6])]],
   [[(1,[z2,z3,z4,z9,z5,z448]),(1,[z129,z3,z4,z9,z42,z6]),(0,[z2,z3,z4,z9,z5,z686,z6]),(0,[z2,z3,z687,z4,z9,z5,z6]),(0,[z91,z2,z16,z3,z4,z9,z6]),(0,[z1,z2,z3,z4,z211,z5,z6]),(0,[z2,z3,z4,z280,z9,z5,z6]),(0,[z2,z3,z4,z9,z688,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z689])],[(0,[z2,z3,z4,z9,z555,z5,z6]),(0,[z2,z3,z4,z690,z9,z5,z6]),(0,[z112,z2,z3,z4,z9,z64,z6]),(0,[z2,z3,z4,z691,z9,z5,z6])],[(0,[z2,z3,z4,z9,z5,z6,z692]),(0,[z2,z3,z4,z9,z5,z6,z693]),(0,[z2,z3,z4,z9,z5,z6,z305]),(0,[z11,z2,z3,z4,z50,z9,z6]),(0,[z2,z3,z4,z9,z292,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z694])],[(0,[z169,z3,z8,z4,z9,z5,z6]),(0,[z2,z3,z60,z4,z9,z5,z418]),(0,[z2,z3,z4,z695,z9,z5,z6]),(0,[z3,z4,z170,z50,z9,z5,z6]),(0,[z2,z290,z16,z3,z4,z9,z6]),(0,[z696,z2,z3,z4,z9,z5,z6]),(0,[z2,z697,z3,z4,z9,z5,z6]),(1,[z86,z2,z3,z9,z5,z29]),(0,[z86,z2,z3,z4,z160,z9,z5]),(0,[z698,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z699,z5,z6])],[(1,[z2,z3,z467,z4,z9,z5]),(0,[z2,z3,z4,z506,z9,z5,z6]),(0,[z91,z2,z3,z4,z160,z9,z5]),(0,[z11,z2,z3,z4,z9,z6,z377]),(1,[z2,z3,z193,z69,z5,z6]),(0,[z2,z3,z4,z9,z5,z700,z6])],[(0,[z2,z3,z4,z9,z5,z701,z6]),(0,[z2,z3,z4,z481,z9,z5,z6]),(0,[z702,z2,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z703,z5,z6]),(0,[z2,z3,z4,z9,z704,z5,z6]),(0,[z2,z3,z4,z170,z9,z5,z6]),(0,[z215,z3,z4,z9,z5,z6,z143]),(0,[z86,z2,z3,z4,z9,z185,z5])],[(0,[z11,z2,z169,z3,z4,z9,z6]),(0,[z12,z3,z4,z80,z9,z5,z6]),(0,[z59,z2,z28,z3,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z6,z6]),(0,[z91,z2,z3,z4,z9,z185,z5]),(0,[z2,z16,z3,z4,z9,z173,z6]),(0,[z2,z3,z4,z9,z309,z5,z6])],[(0,[z2,z3,z4,z9,z5,z612,z6]),(0,[z2,z3,z4,z705,z9,z5,z6]),(0,[z11,z1,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z260,z9,z5,z6]),(0,[z2,z3,z4,z706,z9,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z2,z3,z4,z5,z6,z707])],[(0,[z2,z3,z4,z9,z708,z6]),(0,[z175,z549,z3,z4,z9,z6]),(0,[z709,z3,z4,z9,z5,z6]),(0,[z426,z476,z2,z3,z4,z9]),(0,[z2,z3,z4,z9,z710,z6])],[(0,[z2,z3,z4,z9,z711,z6]),(0,[z2,z3,z4,z9,z5,z712])],[(0,[z0,z467,z8,z4,z9,z5]),(0,[z2,z3,z4,z713,z9,z58]),(0,[z2,z3,z4,z9,z555,z62]),(0,[z2,z3,z618,z128,z5,z6]),(0,[z2,z3,z4,z260,z139,z5]),(0,[z2,z3,z4,z608,z25,z6])],[(0,[z2,z3,z4,z9,z5,z714])],[(0,[z2,z3,z9,z5,z715,z6]),(0,[z2,z3,z4,z716,z5,z6]),(0,[z186,z2,z3,z4,z5,z6]),(0,[z2,z14,z16,z3,z4,z6]),(0,[z1,z2,z4,z280,z77,z6]),(0,[z2,z14,z3,z4,z6,z244])],[(0,[z2,z3,z4,z9,z717,z122])],[(0,[z2,z16,z3,z356,z9,z6]),(0,[z3,z4,z718,z9,z5,z6]),(0,[z3,z4,z9,z5,z719,z118]),(0,[z2,z3,z4,z9,z5,z720]),(0,[z16,z3,z4,z9,z22,z6]),(0,[z2,z3,z4,z69,z326,z6])],[(0,[z721,z2,z3,z9,z5,z6]),(0,[z2,z3,z4,z9,z722,z58]),(0,[z2,z3,z4,z723,z5,z6]),(0,[z1,z2,z3,z4,z5,z724]),(0,[z574,z2,z3,z128,z5,z6])],[(0,[z0,z7,z8,z4,z9,z6]),(0,[z129,z14,z3,z4,z42,z6]),(0,[z2,z3,z4,z340,z6,z62]),(0,[z2,z3,z4,z5,z96,z48]),(0,[z2,z3,z4,z9,z466,z143]),(0,[z2,z3,z4,z9,z725,z5])],[(1,[z3,z4,z9,z726,z6]),(0,[z112,z2,z3,z446,z63,z6])],[(0,[z2,z3,z727,z9,z5,z6]),(0,[z2,z16,z3,z4,z9,z418]),(0,[z383,z28,z3,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z728])],[(0,[z2,z3,z4,z9,z729,z6]),(0,[z2,z3,z4,z730,z5,z6]),(0,[z2,z4,z9,z5,z6,z731]),(0,[z91,z137,z3,z4,z9,z5]),(0,[z2,z3,z4,z732,z5,z6])],[(0,[z1,z2,z3,z4,z733,z6]),(0,[z540,z147,z3,z4,z9,z6]),(0,[z229,z2,z3,z536,z9,z5]),(0,[z2,z3,z4,z5,z6,z734])],[(0,[z11,z2,z3,z4,z405,z6]),(0,[z2,z3,z4,z405,z58,z6]),(0,[z11,z2,z4,z172,z173,z6]),(0,[z2,z3,z145,z125,z9,z6])],[(0,[z570,z2,z3,z128,z5,z6]),(0,[z2,z3,z4,z9,z5,z735])]],
   [[(0,[z736,z2,z4,z9,z5,z6]),(0,[z1,z2,z465,z4,z5,z6])],[(0,[z2,z14,z3,z4,z40,z38])],[(0,[z2,z3,z4,z9,z5,z737]),(0,[z2,z3,z4,z9,z738,z6])],[(0,[z2,z3,z4,z9,z6,z739])],[(0,[z2,z3,z4,z9,z5,z184]),(0,[z2,z3,z4,z47,z5,z78])],[(0,[z2,z3,z740,z9,z5,z6]),(0,[z2,z3,z4,z741,z9,z5]),(0,[z12,z3,z80,z9,z122,z6]),(0,[z2,z3,z4,z5,z742,z6]),(0,[z127,z2,z16,z3,z128,z6])],[(0,[z2,z3,z4,z325,z276,z6]),(0,[z1,z2,z4,z633,z5,z6])],[(0,[z2,z3,z4,z9,z743,z6]),(0,[z2,z744,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z745,z5])],[(0,[z2,z3,z4,z9,z746,z6]),(0,[z2,z3,z4,z400,z122,z6]),(0,[z747,z2,z3,z4,z9,z6]),(0,[z175,z3,z4,z9,z26,z6]),(0,[z2,z3,z4,z5,z6,z748]),(0,[z3,z4,z9,z5,z106,z719]),(0,[z11,z91,z3,z4,z9,z106]),(0,[z3,z4,z749,z9,z5,z6]),(0,[z2,z3,z4,z9,z6,z750])],[(0,[z751,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z752]),(0,[z11,z2,z4,z9,z520,z6]),(0,[z2,z753,z3,z4,z9,z6])],[(0,[z2,z3,z4,z9,z754,z6]),(0,[z2,z3,z4,z9,z185,z39])],[(0,[z2,z3,z755,z9,z5,z6]),(0,[z41,z3,z4,z718,z5,z6]),(0,[z2,z14,z3,z4,z5,z305]),(0,[z1,z2,z16,z3,z4,z259]),(0,[z2,z3,z4,z160,z5,z96])],[(0,[z2,z3,z4,z9,z717,z5]),(0,[z229,z2,z4,z9,z5,z756])],[(0,[z2,z161,z3,z356,z9,z6]),(0,[z757,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z133]),(0,[z758,z2,z3,z4,z5,z6]),(0,[z759,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z760,z5,z6])],[(0,[z1,z2,z3,z4,z466,z6]),(0,[z605,z2,z14,z4,z5,z6]),(0,[z2,z761,z3,z4,z9,z6])],[(0,[z2,z3,z4,z9,z5,z448]),(0,[z1,z2,z3,z4,z5,z762]),(0,[z2,z123,z3,z618,z5,z6]),(0,[z2,z3,z4,z9,z6,z763]),(0,[z2,z3,z69,z760,z5,z6]),(0,[z2,z3,z4,z160,z242,z5])]],
   [[(0,[z11,z43,z3,z4,z9,z118]),(0,[z229,z2,z4,z9,z61,z221]),(0,[z2,z3,z4,z446,z63,z6]),(0,[z2,z3,z4,z31,z6,z764])],[(0,[z2,z3,z4,z765,z9,z5]),(0,[z91,z2,z3,z4,z9,z466]),(0,[z2,z3,z4,z9,z766,z6])],[(0,[z585,z420,z3,z4,z5,z6])],[(0,[z2,z3,z467,z4,z9,z5]),(0,[z2,z44,z558,z4,z9,z5]),(0,[z49,z186,z2,z50,z5,z6]),(0,[z2,z3,z4,z9,z6,z767]),(0,[z2,z3,z193,z69,z5,z6]),(0,[z3,z4,z9,z5,z6,z768])],[(0,[z2,z4,z769,z9,z5,z6]),(0,[z2,z16,z3,z4,z6,z234])],[(0,[z584,z2,z3,z4,z515,z6]),(0,[z11,z770,z2,z3,z4,z9]),(0,[z86,z2,z3,z409,z9,z5])],[(0,[z11,z2,z4,z678,z9,z6]),(0,[z11,z1,z2,z4,z6,z143]),(0,[z11,z771,z2,z3,z4,z9]),(0,[z2,z3,z4,z548,z25,z6])],[(0,[z1,z2,z3,z4,z249,z6]),(0,[z2,z3,z4,z280,z9,z6])],[(0,[z132,z150,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z772])],[(0,[z2,z3,z4,z9,z5,z773]),(0,[z2,z3,z4,z774,z9,z6]),(0,[z2,z3,z4,z775,z5,z6])],[(0,[z49,z2,z263,z50,z9,z5]),(0,[z2,z3,z4,z9,z776,z6]),(0,[z11,z2,z3,z4,z325,z6])],[(0,[z2,z3,z4,z9,z5,z777]),(0,[z426,z186,z2,z3,z4,z5]),(0,[z2,z3,z4,z9,z778,z6]),(0,[z1,z2,z4,z5,z669,z6]),(0,[z2,z14,z3,z4,z5,z779])],[(0,[z2,z780,z3,z4,z5,z6]),(0,[z3,z4,z9,z5,z781,z6]),(0,[z2,z3,z4,z9,z6,z51]),(0,[z2,z3,z9,z5,z6,z782])],[(0,[z2,z783,z3,z4,z9,z5]),(0,[z2,z3,z4,z40,z9,z622]),(1,[z2,z769,z9,z5,z6]),(0,[z2,z16,z3,z4,z451,z6])],[],[(0,[z11,z2,z3,z4,z324,z9]),(0,[z129,z1,z3,z4,z42,z6]),(0,[z2,z3,z4,z9,z5,z784]),(0,[z2,z3,z79,z9,z5,z712])]],
   [[(0,[z2,z3,z4,z9,z109,z6]),(0,[z2,z3,z4,z218,z6,z62]),(0,[z2,z3,z4,z5,z785,z48])],[(0,[z2,z3,z786,z4,z9,z6]),(0,[z2,z4,z9,z787,z5,z6]),(0,[z1,z2,z453,z4,z5,z6]),(0,[z2,z3,z4,z9,z788,z6]),(0,[z2,z3,z789,z4,z9,z5])],[(0,[z2,z3,z4,z9,z89,z6]),(0,[z41,z3,z4,z70,z209,z6]),(0,[z2,z28,z166,z325,z5,z6])],[(0,[z2,z3,z4,z790,z9,z5]),(0,[z2,z14,z3,z4,z5,z96]),(0,[z2,z3,z791,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z792])],[(0,[z2,z793,z4,z9,z5,z6]),(0,[z2,z794,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z309,z5]),(0,[z2,z3,z4,z38,z569,z9]),(1,[z2,z3,z4,z5,z785])],[(0,[z2,z3,z4,z9,z795,z6])],[(0,[z3,z60,z68,z9,z5,z6]),(0,[z2,z28,z166,z9,z360,z6]),(0,[z1,z2,z3,z4,z5,z796]),(0,[z2,z3,z4,z126,z478,z6])],[(0,[z2,z16,z3,z467,z4,z9]),(0,[z2,z3,z4,z797,z9,z6])],[(0,[z2,z3,z4,z9,z5,z798]),(0,[z11,z2,z3,z4,z263,z9]),(0,[z2,z3,z4,z250,z360,z6]),(0,[z2,z3,z4,z799,z5,z6]),(0,[z2,z3,z4,z5,z800,z6]),(0,[z215,z3,z4,z40,z9,z5]),(0,[z229,z2,z151,z4,z9,z5])],[(0,[z0,z11,z1,z2,z4,z6]),(0,[z2,z3,z4,z801,z5,z6]),(0,[z178,z3,z4,z9,z26,z6]),(0,[z2,z3,z4,z9,z5,z802]),(0,[z1,z383,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z276,z6]),(0,[z11,z1,z2,z14,z4,z6])],[(0,[z2,z3,z4,z803,z5,z6]),(0,[z1,z476,z2,z3,z4,z6])],[(0,[z12,z3,z80,z481,z5,z6]),(0,[z2,z3,z4,z9,z32,z6])],[(0,[z11,z2,z425,z4,z9,z6]),(0,[z43,z14,z3,z4,z5,z118]),(0,[z2,z3,z4,z804,z9,z5])],[(0,[z0,z356,z8,z9,z5,z6]),(0,[z805,z2,z3,z4,z9,z5])],[(0,[z2,z3,z4,z806,z5,z6]),(0,[z11,z2,z3,z4,z807,z6]),(0,[z2,z3,z4,z9,z259,z221])],[(0,[z169,z4,z9,z5,z599,z6]),(0,[z2,z3,z4,z9,z5,z808]),(0,[z2,z3,z4,z809,z9,z5]),(0,[z215,z14,z3,z4,z5,z6]),(0,[z11,z2,z16,z4,z9,z259])]],
   [[(0,[z2,z3,z4,z9,z5,z78]),(0,[z229,z2,z14,z4,z5,z61]),(0,[z2,z3,z4,z25,z6,z764])],[(0,[z2,z3,z467,z356,z9,z5]),(0,[z2,z3,z4,z810,z5,z6]),(0,[z2,z3,z4,z811,z5,z6]),(0,[z2,z3,z4,z9,z812,z6]),(0,[z2,z3,z4,z813,z5,z6]),(0,[z2,z3,z4,z9,z259,z133])],[(0,[z3,z727,z80,z9,z5,z6]),(0,[z215,z3,z4,z9,z5,z29])],[(0,[z11,z33,z169,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z814])],[(0,[z3,z4,z170,z9,z5,z6]),(0,[z443,z2,z14,z4,z5,z6])],[(0,[z0,z393,z8,z4,z5,z6]),(0,[z2,z3,z4,z815,z405,z5]),(0,[z86,z2,z3,z9,z5,z458]),(0,[z2,z3,z4,z816,z5,z6]),(0,[z383,z16,z3,z4,z9,z6]),(0,[z11,z2,z3,z4,z817,z6])],[(0,[z348,z2,z16,z4,z9,z6]),(0,[z3,z4,z9,z42,z726,z6]),(0,[z11,z2,z3,z4,z9,z818]),(0,[z2,z3,z536,z103,z5,z6])],[],[(0,[z1,z819,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z22,z6]),(0,[z2,z3,z4,z478,z6,z221])],[(0,[z2,z3,z4,z820,z9,z6]),(0,[z2,z3,z4,z83,z6,z62])],[(0,[z301,z2,z7,z3,z4,z9]),(0,[z2,z3,z9,z5,z821,z6]),(0,[z1,z2,z3,z4,z5,z65]),(0,[z1,z2,z3,z4,z6,z221]),(0,[z2,z203,z3,z4,z6,z62])],[(0,[z2,z3,z4,z9,z5,z822]),(0,[z2,z3,z4,z34,z42,z6]),(0,[z2,z3,z4,z5,z515,z96]),(0,[z11,z2,z14,z4,z173,z6]),(0,[z2,z3,z4,z9,z823,z6])],[(0,[z2,z3,z9,z5,z29,z522]),(0,[z2,z465,z4,z9,z5,z61]),(0,[z2,z3,z4,z9,z6,z824])],[(0,[z0,z8,z4,z9,z5,z521]),(0,[z2,z161,z3,z467,z4,z9]),(0,[z11,z12,z3,z80,z9,z6]),(0,[z3,z4,z9,z726,z26,z6]),(0,[z11,z2,z3,z4,z160,z47])],[(0,[z1,z2,z3,z4,z5,z364]),(0,[z2,z825,z3,z4,z9,z6]),(0,[z2,z3,z4,z826,z5,z6])],[(0,[z2,z16,z3,z4,z469,z6])]],
   [[(0,[z59,z3,z60,z9,z5,z364]),(0,[z2,z3,z4,z827,z5,z6]),(0,[z2,z3,z4,z828,z5,z6]),(0,[z2,z3,z9,z5,z6,z829]),(0,[z11,z2,z3,z193,z69,z6]),(0,[z11,z2,z4,z9,z378,z6]),(0,[z2,z16,z3,z4,z87,z48])],[(0,[z2,z3,z4,z9,z204,z6]),(0,[z2,z3,z4,z830,z5,z6]),(0,[z33,z169,z4,z9,z204,z6]),(0,[z3,z4,z9,z5,z106,z692]),(0,[z2,z14,z3,z4,z209,z6]),(0,[z1,z2,z3,z4,z831,z6]),(0,[z2,z3,z536,z87,z9,z5]),(0,[z2,z3,z4,z139,z593,z6])],[(0,[z2,z3,z4,z713,z9,z5]),(0,[z2,z254,z4,z9,z5,z143]),(0,[z2,z14,z16,z3,z4,z259]),(0,[z11,z2,z3,z4,z9,z779]),(0,[z229,z2,z4,z126,z9,z61]),(0,[z2,z3,z4,z139,z25,z6])],[(0,[z2,z16,z3,z4,z250,z6])],[(0,[z2,z14,z3,z4,z5,z133])],[(0,[z2,z14,z3,z4,z466,z6])],[(0,[z3,z4,z107,z170,z5,z6]),(0,[z2,z3,z4,z5,z6,z201])],[(0,[z2,z3,z4,z9,z722,z5]),(0,[z2,z3,z4,z832,z5,z6]),(0,[z2,z421,z3,z4,z5,z78])],[(0,[z2,z833,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z834,z5]),(0,[z483,z2,z3,z79,z9,z5]),(0,[z2,z3,z835,z4,z9,z5]),(0,[z2,z3,z4,z9,z836,z6]),(0,[z2,z3,z4,z9,z25,z259]),(0,[z2,z3,z9,z32,z267,z6])],[(0,[z2,z3,z4,z160,z631,z5]),(0,[z2,z14,z3,z4,z292,z6])],[(0,[z2,z3,z4,z837,z250,z5]),(0,[z11,z2,z3,z4,z9,z96])],[(0,[z93,z2,z3,z4,z9,z259])],[(0,[z2,z3,z4,z9,z5,z838]),(0,[z1,z2,z3,z839,z5,z6]),(0,[z2,z16,z3,z4,z321,z6]),(0,[z2,z16,z4,z9,z53,z133])],[(0,[z72,z3,z4,z70,z5,z6]),(0,[z2,z3,z4,z527,z139,z5])],[(0,[z2,z14,z3,z4,z249,z6]),(0,[z2,z3,z4,z840,z5,z6])],[(0,[z3,z841,z4,z9,z5,z6]),(0,[z3,z4,z54,z9,z22,z6])]],
   [[(0,[z92,z3,z4,z9,z42,z6]),(0,[z842,z3,z4,z9,z5,z6])],[(0,[z2,z7,z393,z3,z4,z6]),(0,[z843,z2,z3,z4,z5,z6]),(0,[z2,z14,z3,z4,z5,z844]),(0,[z2,z14,z3,z4,z5,z845]),(0,[z2,z3,z4,z9,z846,z6])],[(0,[z2,z3,z4,z9,z847,z6]),(0,[z2,z848,z4,z9,z5,z6]),(0,[z285,z2,z3,z4,z71,z6])],[(0,[z1,z2,z3,z4,z58,z6])],[(0,[z849,z2,z3,z4,z9,z6]),(0,[z1,z2,z3,z4,z158,z5]),(0,[z2,z4,z15,z850,z5,z6]),(0,[z2,z3,z4,z851,z9,z5])],[(0,[z1,z2,z3,z145,z64,z6]),(0,[z2,z3,z4,z87,z456,z5])],[(0,[z301,z2,z16,z3,z4,z9]),(0,[z2,z3,z4,z9,z852,z6]),(0,[z476,z186,z2,z3,z4,z6]),(0,[z3,z4,z103,z5,z22,z6]),(0,[z2,z3,z4,z5,z6,z853])],[(0,[z854,z3,z4,z9,z5,z6]),(0,[z2,z3,z9,z5,z267,z6]),(0,[z229,z11,z1,z2,z4,z6]),(0,[z1,z2,z4,z691,z5,z6])],[(0,[z2,z3,z4,z855,z9,z5]),(0,[z1,z2,z3,z536,z5,z6])],[(0,[z2,z3,z4,z856,z5,z6]),(0,[z2,z3,z4,z9,z5,z857]),(0,[z2,z14,z195,z4,z5,z6]),(0,[z2,z3,z4,z9,z858,z6]),(0,[z2,z3,z4,z859,z5,z6]),(0,[z2,z3,z4,z860,z5,z6])],[(0,[z1,z2,z3,z4,z5,z612]),(0,[z43,z2,z3,z4,z9,z466]),(0,[z49,z2,z50,z9,z5,z6])],[(0,[z2,z3,z4,z861,z5,z6]),(0,[z261,z3,z4,z9,z42,z6])],[(0,[z2,z3,z9,z862,z5,z6]),(0,[z2,z3,z4,z405,z204,z6]),(0,[z11,z2,z3,z4,z575,z6]),(0,[z3,z4,z321,z5,z22,z6]),(0,[z2,z3,z4,z9,z6,z863])],[(0,[z2,z3,z4,z864,z5,z6]),(0,[z2,z3,z4,z9,z5,z865]),(0,[z2,z3,z4,z866,z5,z6]),(0,[z2,z3,z4,z867,z9,z5]),(0,[z2,z3,z9,z5,z868,z6])],[(0,[z2,z3,z4,z9,z869,z6]),(0,[z2,z16,z3,z4,z405,z6]),(0,[z1,z2,z3,z4,z122,z6]),(0,[z870,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z326,z6])],[(0,[z18,z11,z3,z4,z19,z6])]],
   [[(0,[z0,z8,z4,z9,z5,z612]),(0,[z2,z3,z4,z871,z5,z6]),(0,[z2,z14,z3,z4,z276,z6]),(0,[z2,z16,z4,z621,z9,z6]),(0,[z2,z3,z4,z260,z9,z5])],[(0,[z872,z2,z3,z4,z9,z5]),(0,[z2,z3,z4,z873,z5,z6]),(0,[z874,z2,z3,z4,z5,z6]),(0,[z3,z4,z9,z5,z875,z6]),(0,[z2,z28,z769,z9,z5,z6]),(0,[z11,z2,z14,z4,z15,z6]),(0,[z86,z2,z3,z4,z9,z466])],[(0,[z59,z16,z3,z60,z9,z6]),(0,[z2,z14,z4,z15,z5,z96]),(0,[z876,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z40,z38,z9])],[(0,[z2,z3,z4,z107,z263,z5]),(0,[z2,z3,z4,z877,z9,z5]),(0,[z11,z2,z3,z4,z478,z6])],[(0,[z878,z2,z3,z4,z5,z6]),(0,[z2,z14,z3,z4,z527,z5]),(0,[z879,z2,z3,z4,z9,z6])],[],[(0,[z0,z183,z3,z9,z5,z6]),(0,[z2,z3,z4,z9,z6,z880]),(0,[z881,z2,z3,z4,z5,z6])],[(0,[z11,z2,z14,z3,z4,z6]),(0,[z11,z2,z152,z4,z9,z6]),(0,[z2,z3,z9,z5,z29,z712])],[(0,[z2,z3,z4,z9,z5,z6]),(0,[z33,z169,z4,z9,z5,z6]),(0,[z2,z3,z4,z882,z5,z6]),(0,[z3,z4,z9,z883,z5,z6]),(0,[z884,z3,z4,z9,z5,z6])],[(0,[z1,z2,z3,z4,z213,z6]),(0,[z2,z16,z3,z4,z9,z259]),(0,[z2,z200,z3,z4,z9,z133]),(0,[z215,z3,z4,z321,z5,z6]),(0,[z2,z3,z4,z9,z174,z6])],[(0,[z2,z3,z4,z9,z5,z885])],[(0,[z2,z3,z4,z9,z886,z5]),(0,[z2,z14,z4,z588,z5,z6]),(0,[z11,z2,z3,z4,z9,z133]),(0,[z2,z3,z4,z887,z5,z6])],[(0,[z2,z888,z3,z4,z9,z6]),(0,[z129,z3,z207,z4,z9,z6]),(0,[z11,z2,z3,z4,z6,z201]),(0,[z11,z2,z3,z4,z390,z6]),(0,[z2,z3,z4,z87,z5,z48])],[(0,[z2,z3,z4,z889,z5,z6]),(0,[z2,z3,z4,z695,z6,z62]),(0,[z2,z3,z4,z890,z9,z5]),(0,[z11,z2,z3,z4,z103,z6]),(0,[z2,z3,z9,z760,z5,z6])],[(0,[z487,z3,z4,z19,z5,z6]),(0,[z2,z3,z4,z891,z5,z6]),(0,[z11,z2,z567,z4,z9,z6])],[]],
   [[(0,[z2,z3,z4,z9,z892,z6]),(0,[z11,z2,z3,z4,z52,z6])],[],[(0,[z2,z16,z3,z4,z34,z6]),(0,[z11,z2,z14,z3,z4,z78]),(0,[z2,z3,z4,z893,z5,z6])],[(0,[z2,z3,z4,z894,z9,z5])],[(0,[z91,z14,z3,z4,z5,z106]),(1,[z2,z3,z9,z868,z6])],[(0,[z2,z14,z3,z4,z5,z364]),(0,[z11,z2,z3,z4,z9,z305]),(0,[z2,z3,z4,z9,z895,z6]),(0,[z2,z3,z536,z160,z9,z5])],[(0,[z2,z3,z4,z896,z5,z6]),(0,[z2,z3,z897,z9,z5,z6]),(0,[z2,z4,z9,z836,z173,z6]),(0,[z2,z3,z4,z446,z64,z6])],[(0,[z898,z3,z4,z9,z5,z6]),(0,[z2,z3,z536,z9,z185,z5])],[(0,[z2,z3,z356,z9,z5,z6]),(0,[z144,z2,z3,z171,z5,z6])],[(0,[z2,z3,z4,z9,z899,z6]),(0,[z576,z3,z357,z4,z5,z6]),(0,[z770,z2,z3,z4,z9,z5])],[(0,[z1,z2,z3,z4,z5,z521]),(0,[z12,z3,z80,z9,z109,z6]),(0,[z1,z2,z3,z4,z185,z39]),(0,[z1,z2,z16,z4,z77,z6]),(0,[z2,z3,z4,z900,z5,z6])],[],[(0,[z2,z3,z4,z9,z5,z756])],[(0,[z2,z3,z4,z9,z5,z901]),(0,[z2,z3,z4,z9,z902,z6]),(0,[z903,z2,z4,z9,z5,z6])],[(0,[z476,z3,z4,z170,z9,z6]),(0,[z2,z14,z3,z4,z904,z6])],[(0,[z169,z841,z4,z9,z5,z6]),(1,[z3,z727,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z448]),(0,[z2,z905,z3,z4,z9,z6]),(0,[z2,z16,z3,z4,z324,z9]),(0,[z285,z2,z3,z4,z211,z6]),(0,[z2,z16,z3,z4,z260,z9])]],
   [[(0,[z2,z3,z4,z9,z906,z6]),(0,[z2,z3,z4,z9,z907,z6]),(0,[z2,z3,z536,z9,z32,z6])],[(0,[z383,z3,z4,z9,z5,z6]),(0,[z2,z3,z9,z908,z5,z6]),(0,[z2,z3,z4,z9,z909,z6]),(0,[z2,z3,z4,z54,z9,z6])],[(0,[z2,z14,z3,z4,z5,z910]),(0,[z2,z3,z4,z911,z9,z6])],[(0,[z2,z3,z4,z405,z5,z6])],[(0,[z2,z3,z4,z9,z555,z5]),(0,[z476,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z632,z6,z62]),(0,[z2,z3,z4,z160,z47,z244])],[(0,[z2,z3,z4,z9,z912,z5])],[(0,[z426,z3,z4,z170,z9,z5]),(0,[z2,z3,z4,z5,z6,z913])],[(0,[z11,z383,z3,z4,z9,z6]),(0,[z2,z44,z3,z536,z9,z5]),(0,[z2,z3,z4,z9,z5,z914])],[(0,[z43,z3,z4,z9,z5,z521]),(0,[z2,z3,z4,z915,z5,z6]),(0,[z2,z3,z4,z139,z703,z6]),(0,[z2,z28,z3,z263,z9,z5]),(0,[z2,z3,z4,z916,z5,z6]),(0,[z11,z1,z2,z166,z4,z6]),(0,[z2,z14,z4,z15,z292,z6]),(0,[z2,z3,z4,z160,z47,z5])],[(0,[z2,z3,z917,z9,z5,z6]),(0,[z2,z3,z4,z918,z5,z6]),(0,[z1,z2,z14,z4,z5,z96]),(0,[z2,z14,z3,z4,z904,z78])],[(0,[z2,z14,z3,z4,z58,z6]),(0,[z2,z3,z4,z9,z5,z418]),(0,[z11,z278,z2,z4,z9,z6]),(0,[z11,z605,z2,z4,z9,z6]),(0,[z112,z2,z3,z9,z63,z6])],[(0,[z2,z3,z4,z919,z5,z6]),(0,[z2,z14,z3,z4,z158,z5]),(0,[z2,z3,z4,z6,z764,z62])],[(0,[z426,z2,z3,z4,z9,z5]),(0,[z2,z4,z920,z9,z5,z6])],[(0,[z2,z3,z4,z9,z921,z6]),(0,[z922,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z249,z9,z6]),(0,[z1,z2,z16,z4,z53,z6])],[(0,[z301,z2,z14,z3,z4,z5]),(0,[z2,z3,z4,z9,z5,z923]),(0,[z1,z2,z3,z4,z592,z5]),(0,[z2,z924,z3,z4,z5,z6])],[(0,[z49,z170,z50,z9,z5,z6])]],
   [[(0,[z1,z2,z429,z4,z5,z6]),(0,[z2,z925,z3,z4,z5,z6]),(0,[z2,z3,z4,z926,z5,z6])],[(0,[z2,z3,z4,z927,z5,z6]),(0,[z2,z3,z4,z9,z5,z928]),(0,[z186,z2,z3,z4,z263,z5]),(0,[z11,z2,z16,z4,z9,z133]),(0,[z2,z16,z44,z4,z9,z143])],[(0,[z1,z2,z3,z4,z89,z6]),(0,[z2,z16,z4,z9,z372,z6]),(0,[z929,z3,z4,z9,z5,z6]),(0,[z2,z16,z697,z4,z9,z6])],[(0,[z3,z4,z9,z726,z5,z6]),(0,[z11,z2,z3,z4,z9,z555])],[(0,[z1,z86,z2,z3,z5,z29]),(0,[z2,z3,z4,z52,z5,z6])],[(0,[z2,z7,z282,z3,z4,z6]),(0,[z2,z14,z3,z4,z122,z6])],[(0,[z2,z3,z4,z930,z5,z6]),(0,[z2,z44,z4,z9,z5,z756])],[(0,[z2,z3,z4,z9,z931,z6]),(0,[z2,z3,z4,z718,z5,z6]),(0,[z2,z3,z9,z5,z6,z932]),(0,[z383,z476,z3,z4,z9,z6])],[(0,[z2,z3,z4,z9,z933,z6]),(0,[z11,z2,z3,z4,z107,z6]),(0,[z186,z2,z16,z3,z4,z6]),(0,[z2,z14,z3,z4,z5,z934])],[(0,[z12,z14,z3,z80,z5,z6]),(0,[z2,z3,z4,z935,z9,z6]),(0,[z936,z3,z4,z9,z5,z6]),(0,[z1,z2,z4,z217,z5,z6]),(0,[z937,z3,z4,z9,z5,z6]),(0,[z2,z3,z189,z9,z64,z6]),(0,[z2,z44,z4,z103,z5,z143]),(0,[z2,z3,z4,z54,z9,z185]),(0,[z2,z3,z4,z9,z5,z938]),(0,[z2,z3,z4,z939,z5,z6])],[(0,[z2,z3,z4,z9,z940,z6]),(0,[z2,z3,z941,z9,z5,z6]),(0,[z2,z3,z4,z9,z185,z221])],[(0,[z2,z942,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z943,z6]),(0,[z2,z290,z3,z485,z9,z6])],[(0,[z2,z3,z4,z9,z5,z944]),(0,[z11,z2,z3,z4,z9,z364]),(0,[z2,z3,z4,z225,z6,z62]),(0,[z49,z426,z2,z50,z9,z5]),(0,[z1,z2,z3,z4,z85,z5])],[(0,[z2,z3,z4,z9,z945,z6]),(0,[z2,z16,z3,z4,z160,z47]),(0,[z2,z3,z4,z9,z185,z133]),(0,[z112,z2,z3,z85,z9,z63])],[(0,[z11,z2,z3,z4,z527,z9]),(0,[z2,z3,z946,z9,z5,z6]),(0,[z2,z3,z4,z5,z96,z78]),(0,[z2,z16,z3,z4,z9,z947]),(0,[z2,z3,z4,z40,z9,z46])],[(0,[z2,z3,z4,z9,z5,z948]),(0,[z18,z3,z4,z718,z5,z6])]],
   [[(0,[z2,z7,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z949,z6]),(0,[z950,z2,z3,z4,z5,z6]),(0,[z2,z28,z166,z9,z276,z6]),(0,[z2,z14,z3,z4,z213,z6]),(0,[z2,z16,z3,z193,z69,z6]),(0,[z2,z951,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z185,z238])],[(0,[z2,z3,z4,z952,z5,z6]),(0,[z2,z3,z4,z953,z9,z6]),(0,[z41,z16,z3,z4,z70,z6]),(0,[z11,z430,z2,z4,z9,z6]),(0,[z49,z11,z2,z50,z9,z6]),(0,[z2,z3,z4,z9,z954,z6]),(0,[z2,z16,z3,z4,z955,z6])],[(0,[z2,z956,z3,z4,z5,z6]),(0,[z2,z3,z4,z957,z9,z5]),(0,[z2,z3,z4,z9,z958,z6]),(0,[z1,z709,z3,z4,z5,z6])],[(0,[z3,z60,z727,z9,z5,z6]),(0,[z229,z215,z3,z4,z9,z5])],[(0,[z215,z3,z4,z9,z5,z521]),(0,[z3,z4,z9,z5,z106,z521])],[(0,[z14,z3,z4,z5,z22,z6])],[(0,[z2,z3,z4,z9,z5,z959]),(0,[z49,z2,z769,z9,z5,z6]),(0,[z383,z3,z4,z249,z9,z6]),(0,[z2,z16,z624,z4,z9,z6])],[(0,[z960,z2,z3,z4,z5,z6]),(0,[z49,z2,z107,z50,z5,z6]),(0,[z2,z16,z3,z4,z900,z133])],[(0,[z2,z3,z4,z9,z961,z6]),(0,[z2,z16,z3,z4,z9,z962])],[(0,[z183,z2,z393,z3,z5,z6]),(0,[z963,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z6,z964]),(0,[z2,z3,z4,z965,z5,z6])],[(0,[z2,z3,z4,z9,z5,z966]),(0,[z2,z3,z4,z172,z5,z6])],[(0,[z0,z14,z8,z4,z5,z6]),(0,[z2,z3,z4,z817,z5,z6]),(0,[z2,z3,z4,z9,z967,z6])],[(0,[z18,z16,z3,z4,z19,z6]),(0,[z2,z3,z4,z968,z5,z6])],[(0,[z2,z3,z4,z9,z969,z6]),(0,[z2,z970,z3,z4,z5,z6])],[(0,[z0,z841,z4,z9,z5,z6]),(0,[z2,z3,z4,z70,z209,z6]),(0,[z2,z971,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z972]),(0,[z696,z1,z2,z4,z5,z6]),(0,[z11,z2,z3,z4,z9,z309]),(0,[z127,z2,z3,z128,z326,z6])],[(0,[z49,z2,z623,z9,z5,z6]),(0,[z2,z166,z769,z9,z5,z6]),(0,[z2,z3,z973,z4,z9,z6])]],
   [[(0,[z1,z2,z16,z3,z4,z133]),(0,[z2,z14,z3,z4,z5,z974]),(0,[z114,z549,z3,z4,z9,z6]),(0,[z2,z975,z3,z4,z5,z6])],[(0,[z2,z14,z3,z4,z5,z521]),(0,[z2,z3,z4,z976,z5,z6]),(0,[z1,z2,z3,z4,z204,z6]),(0,[z2,z3,z4,z977,z9,z6]),(0,[z91,z2,z3,z4,z390,z5]),(0,[z2,z3,z4,z9,z978,z6])],[(0,[z183,z2,z161,z3,z9,z6])],[(0,[z2,z4,z9,z5,z979,z6]),(0,[z43,z16,z3,z4,z9,z118]),(0,[z1,z2,z28,z166,z5,z6]),(0,[z1,z2,z3,z835,z4,z5]),(0,[z11,z2,z4,z9,z222,z6])],[(0,[z0,z282,z8,z4,z5,z6]),(0,[z2,z14,z3,z4,z5,z65]),(0,[z2,z14,z3,z4,z6,z221])],[(0,[z2,z3,z4,z9,z6,z980]),(0,[z2,z3,z4,z9,z5,z259])],[(0,[z0,z183,z8,z9,z5,z6]),(0,[z2,z981,z3,z4,z9,z6]),(0,[z2,z14,z3,z4,z982,z6]),(0,[z215,z16,z3,z4,z9,z6])],[(0,[z2,z3,z4,z983,z5,z6]),(0,[z1,z2,z3,z4,z5,z184]),(0,[z43,z2,z3,z4,z390,z5]),(0,[z2,z3,z4,z451,z5,z6])],[(0,[z2,z3,z4,z955,z5,z6]),(0,[z2,z3,z4,z984,z9,z5]),(0,[z2,z3,z4,z985,z5,z6])],[(0,[z59,z3,z60,z9,z5,z184]),(0,[z129,z3,z4,z9,z726,z6]),(0,[z2,z4,z9,z5,z756,z6])],[(0,[z2,z3,z4,z986,z9,z5]),(0,[z2,z3,z4,z987,z5,z6]),(0,[z2,z3,z4,z527,z9,z5]),(0,[z175,z3,z4,z34,z26,z6]),(0,[z988,z2,z3,z4,z9,z6])],[(0,[z2,z3,z4,z989,z9,z5])],[(0,[z2,z3,z4,z9,z990,z6]),(0,[z2,z3,z4,z5,z96,z62]),(0,[z11,z2,z3,z755,z9,z6]),(0,[z991,z2,z3,z4,z9,z6]),(0,[z11,z2,z120,z4,z9,z6])],[(0,[z2,z16,z602,z4,z9,z6]),(0,[z2,z3,z536,z9,z5,z6]),(0,[z2,z16,z3,z4,z325,z6]),(0,[z2,z14,z4,z520,z5,z6]),(0,[z2,z3,z4,z160,z5,z785])],[(0,[z2,z7,z3,z356,z9,z6]),(0,[z2,z3,z4,z992,z5,z6]),(0,[z2,z28,z166,z250,z5,z6])],[(0,[z2,z3,z993,z9,z5,z6]),(0,[z994,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z4,z9,z995,z6]),(0,[z2,z3,z4,z400,z109,z6]),(0,[z1,z2,z3,z79,z5,z163]),(0,[z111,z2,z3,z4,z5,z96])],[(0,[z2,z14,z3,z4,z982,z78])],[(0,[z0,z301,z8,z4,z9,z5]),(0,[z12,z3,z80,z9,z5,z6]),(0,[z2,z3,z4,z996,z9,z5]),(0,[z696,z2,z16,z4,z9,z6]),(0,[z2,z16,z202,z4,z9,z6])],[(0,[z2,z3,z4,z9,z6,z997]),(0,[z2,z3,z4,z107,z249,z6]),(0,[z2,z16,z3,z4,z478,z6]),(0,[z2,z16,z4,z53,z6,z201])],[(0,[z2,z3,z4,z9,z998,z6]),(0,[z11,z2,z3,z4,z400,z6]),(0,[z59,z3,z60,z9,z5,z448]),(0,[z2,z3,z4,z34,z26,z6]),(0,[z11,z1,z2,z4,z77,z6]),(0,[z127,z2,z3,z158,z128,z5])],[(0,[z2,z3,z4,z400,z5,z6]),(0,[z2,z14,z3,z4,z592,z5]),(0,[z538,z277,z3,z4,z5,z6]),(0,[z11,z2,z3,z4,z158,z9])],[(0,[z2,z3,z4,z9,z5,z999]),(0,[z33,z169,z4,z405,z5,z6]),(0,[z2,z3,z4,z850,z5,z6]),(0,[z2,z14,z16,z3,z4,z96])],[(0,[z2,z3,z4,z9,z1000,z6]),(0,[z2,z28,z116,z9,z5,z6]),(0,[z2,z3,z4,z38,z264,z6])],[(0,[z2,z769,z50,z9,z5,z6]),(0,[z2,z14,z4,z378,z5,z6]),(0,[z2,z3,z1001,z4,z9,z5]),(0,[z2,z3,z4,z9,z1002,z6])],[(0,[z2,z3,z4,z9,z1003,z6]),(0,[z2,z3,z4,z264,z185,z6])],[(0,[z1,z183,z2,z3,z5,z6]),(0,[z2,z3,z4,z9,z1004,z6]),(0,[z2,z3,z4,z1005,z5,z6]),(0,[z262,z2,z3,z210,z5,z6]),(0,[z2,z3,z4,z31,z320,z6]),(0,[z11,z2,z4,z9,z415,z6]),(0,[z2,z16,z4,z638,z9,z6])],[(0,[z2,z16,z3,z4,z263,z9]),(0,[z1,z2,z3,z4,z5,z772]),(0,[z1006,z2,z3,z4,z9,z6])],[(0,[z2,z16,z3,z4,z6,z201]),(0,[z2,z44,z9,z5,z267,z143]),(0,[z2,z3,z4,z87,z5,z785])],[(0,[z49,z2,z3,z263,z9,z5]),(0,[z2,z3,z9,z868,z63,z6])],[(0,[z2,z3,z79,z9,z5,z366]),(0,[z2,z3,z171,z69,z5,z6]),(0,[z1007,z3,z4,z9,z5,z6]),(0,[z2,z3,z79,z9,z561,z5])],[(0,[z2,z3,z4,z9,z1008,z6]),(0,[z2,z3,z4,z9,z6,z1009]),(0,[z1,z2,z3,z4,z6,z51]),(0,[z2,z14,z3,z145,z64,z6]),(0,[z2,z4,z9,z53,z836,z6])]],
   [[(0,[z2,z3,z4,z9,z1010,z5]),(0,[z49,z1,z2,z50,z5,z6]),(0,[z11,z898,z3,z4,z9,z6]),(0,[z2,z16,z3,z4,z52,z6])],[(0,[z2,z3,z4,z9,z185,z377]),(0,[z2,z3,z79,z4,z9,z466])],[(0,[z1,z3,z4,z170,z5,z6]),(0,[z2,z14,z3,z536,z5,z6]),(0,[z112,z2,z3,z167,z9,z6])],[(0,[z1,z2,z3,z4,z109,z6]),(0,[z2,z14,z3,z4,z85,z5])],[(0,[z2,z14,z3,z4,z5,z612]),(0,[z175,z3,z4,z9,z555,z26]),(0,[z2,z14,z3,z4,z5,z1011])],[(0,[z3,z4,z9,z5,z22,z6]),(0,[z2,z16,z3,z4,z9,z305])],[(0,[z2,z3,z536,z9,z5,z118]),(0,[z2,z3,z4,z478,z5,z6]),(0,[z2,z16,z4,z251,z9,z6]),(0,[z2,z3,z536,z54,z9,z6])],[(0,[z2,z3,z4,z1012,z5,z6]),(0,[z1,z2,z3,z4,z309,z5]),(0,[z11,z2,z3,z9,z267,z6]),(0,[z574,z2,z3,z9,z63,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z11,z2,z3,z4,z9,z521]),(0,[z2,z14,z3,z4,z326,z6])],[(0,[z2,z393,z161,z3,z4,z6]),(0,[z112,z2,z3,z451,z63,z6])],[(0,[z2,z3,z4,z9,z5,z1013]),(0,[z2,z3,z4,z1014,z5,z6]),(0,[z1,z2,z3,z4,z280,z6]),(0,[z2,z3,z193,z21,z5,z6]),(0,[z501,z2,z3,z4,z9,z377]),(0,[z2,z3,z4,z5,z6,z785])],[(0,[z11,z2,z3,z4,z9,z65]),(0,[z2,z3,z4,z1015,z9,z6])],[(0,[z2,z393,z3,z4,z5,z6]),(0,[z314,z3,z4,z19,z5,z6]),(0,[z1016,z3,z4,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z802]),(0,[z11,z2,z3,z4,z446,z6]),(0,[z2,z3,z4,z1017,z9,z6])],[(0,[z584,z2,z3,z4,z548,z6]),(0,[z2,z44,z4,z9,z5,z143])],[(0,[z0,z8,z4,z9,z5,z6]),(0,[z2,z3,z4,z807,z5,z6]),(0,[z1,z2,z3,z4,z32,z6]),(0,[z2,z3,z4,z1018,z9,z6])],[(0,[z379,z43,z3,z4,z9,z5]),(0,[z2,z3,z4,z9,z1019,z5]),(0,[z224,z2,z3,z4,z180,z6]),(0,[z11,z1,z2,z16,z4,z6]),(0,[z1,z2,z4,z213,z77,z6]),(0,[z11,z2,z4,z469,z173,z6]),(0,[z2,z3,z4,z47,z6,z244])]],
   [[(0,[z1,z2,z4,z568,z5,z6]),(0,[z11,z2,z3,z4,z172,z6])],[(0,[z2,z3,z4,z9,z5,z1020]),(0,[z2,z14,z3,z4,z5,z720])],[(0,[z11,z2,z3,z4,z1021,z6]),(1,[z2,z4,z9,z836,z6])],[(0,[z1,z2,z3,z4,z5,z78]),(0,[z2,z44,z4,z9,z32,z143])],[(0,[z2,z3,z4,z1022,z9,z6]),(0,[z1023,z2,z3,z4,z5,z6]),(0,[z49,z2,z16,z50,z9,z6]),(0,[z2,z3,z252,z9,z64,z6])],[(0,[z0,z11,z8,z4,z9,z6]),(0,[z2,z3,z4,z250,z276,z6])],[(0,[z311,z3,z4,z9,z42,z6])],[(0,[z224,z2,z3,z4,z6,z62]),(0,[z2,z14,z16,z3,z4,z133]),(0,[z2,z3,z4,z9,z6,z764])],[(0,[z2,z3,z4,z5,z6,z1024]),(0,[z2,z3,z4,z1025,z9,z5]),(0,[z11,z2,z3,z4,z827,z6])],[],[(0,[z2,z3,z4,z9,z5,z1026]),(0,[z2,z3,z4,z9,z5,z947]),(0,[z2,z3,z4,z9,z1027,z6]),(0,[z2,z14,z28,z166,z5,z6])],[(0,[z1,z2,z203,z4,z5,z6]),(0,[z2,z14,z4,z5,z6,z475])],[(0,[z2,z3,z1028,z4,z9,z6]),(0,[z2,z3,z4,z592,z9,z5]),(0,[z2,z3,z4,z1029,z9,z5]),(0,[z2,z3,z4,z1030,z5,z6]),(0,[z2,z3,z4,z1031,z9,z6])],[(0,[z183,z2,z282,z3,z5,z6]),(0,[z41,z3,z4,z70,z89,z6]),(0,[z2,z16,z3,z4,z9,z96]),(0,[z2,z16,z4,z9,z6,z666])],[(0,[z2,z7,z3,z467,z4,z9]),(0,[z2,z14,z3,z4,z5,z184])],[(0,[z2,z3,z4,z1032,z5,z6]),(0,[z2,z3,z79,z9,z5,z163])]],
   [[(0,[z183,z2,z3,z467,z9,z5]),(0,[z2,z3,z4,z1033,z5,z6]),(0,[z2,z3,z4,z1034,z5,z6]),(0,[z1035,z2,z3,z4,z5,z6])],[(0,[z183,z169,z3,z9,z5,z6])],[(0,[z183,z301,z2,z3,z9,z5]),(0,[z18,z3,z357,z4,z5,z6]),(0,[z175,z14,z3,z4,z26,z6]),(0,[z1036,z2,z3,z4,z9,z6]),(0,[z11,z86,z2,z3,z9,z29])],[(0,[z33,z16,z169,z4,z9,z6]),(0,[z2,z16,z3,z4,z9,z555]),(0,[z2,z3,z4,z517,z6,z62]),(0,[z2,z3,z4,z1015,z9,z185])],[(0,[z2,z3,z4,z1037,z5,z6]),(0,[z2,z14,z3,z4,z185,z39]),(0,[z2,z3,z4,z54,z321,z6])],[],[(0,[z1,z2,z3,z356,z5,z6]),(0,[z2,z3,z4,z1038,z9,z6]),(0,[z112,z2,z14,z3,z63,z6]),(0,[z30,z2,z3,z4,z9,z492]),(0,[z2,z44,z4,z54,z9,z143]),(0,[z2,z3,z4,z1039,z5,z6])],[(0,[z11,z2,z4,z217,z9,z6])],[(0,[z2,z3,z4,z1040,z5,z6]),(0,[z2,z3,z4,z325,z5,z6]),(0,[z2,z16,z3,z4,z107,z6]),(0,[z2,z3,z4,z1041,z5,z6]),(0,[z2,z3,z4,z1042,z5,z6]),(0,[z2,z3,z4,z40,z38,z390])],[(0,[z2,z14,z3,z4,z5,z448]),(0,[z2,z3,z4,z5,z6,z1043]),(0,[z11,z2,z3,z536,z9,z6]),(0,[z2,z3,z4,z126,z9,z6]),(0,[z192,z3,z207,z4,z9,z6]),(0,[z2,z81,z3,z4,z632,z6]),(0,[z2,z3,z4,z1044,z5,z6])],[(0,[z2,z393,z3,z356,z5,z6]),(0,[z2,z3,z4,z1045,z9,z6])],[(0,[z11,z2,z3,z4,z9,z612]),(0,[z2,z3,z4,z9,z5,z1046]),(0,[z43,z3,z82,z4,z9,z5])],[(0,[z2,z16,z3,z4,z9,z364]),(0,[z346,z3,z4,z9,z26,z6]),(0,[z2,z3,z4,z9,z360,z6])],[(0,[z2,z3,z4,z9,z1047,z6]),(0,[z215,z3,z4,z160,z9,z5])],[(0,[z2,z3,z4,z1048,z5,z6]),(0,[z2,z3,z4,z324,z9,z5]),(0,[z1,z215,z3,z4,z5,z6]),(0,[z1049,z2,z3,z4,z9,z5]),(0,[z2,z3,z4,z9,z5,z1050])],[(0,[z2,z3,z4,z1051,z5,z6]),(0,[z2,z16,z3,z4,z575,z6]),(0,[z2,z3,z4,z9,z5,z1052]),(0,[z318,z2,z3,z125,z9,z6]),(0,[z215,z3,z4,z9,z185,z5]),(0,[z2,z3,z79,z146,z9,z5]),(0,[z2,z3,z4,z1053,z5,z6])]],
   [[(0,[z59,z3,z450,z9,z5,z6]),(0,[z41,z277,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z1054,z6])],[(0,[z2,z3,z4,z213,z9,z6]),(0,[z3,z4,z9,z5,z6,z1055]),(0,[z215,z3,z4,z103,z5,z6]),(0,[z86,z2,z3,z4,z390,z5]),(0,[z2,z3,z4,z206,z6,z62])],[(0,[z2,z3,z4,z1056,z5,z6]),(0,[z2,z3,z4,z275,z6,z62]),(0,[z1057,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z87,z5,z694])],[(0,[z2,z3,z4,z1058,z5,z6]),(0,[z1059,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z1060,z6])],[(0,[z0,z558,z4,z9,z5,z6]),(0,[z2,z16,z3,z4,z9,z1061]),(0,[z2,z3,z1062,z9,z5,z6]),(0,[z2,z1063,z3,z4,z5,z6]),(0,[z112,z2,z3,z9,z309,z63]),(0,[z2,z3,z4,z1064,z9,z6])],[(0,[z18,z3,z4,z19,z5,z6])],[(0,[z2,z14,z3,z4,z6,z51])],[(0,[z2,z1065,z3,z4,z5,z6]),(0,[z2,z3,z4,z1066,z5,z6]),(0,[z2,z14,z16,z4,z53,z6])],[(0,[z2,z3,z4,z1067,z5,z6]),(0,[z11,z186,z2,z3,z4,z6]),(0,[z11,z2,z3,z4,z9,z720]),(0,[z2,z567,z4,z9,z5,z61]),(0,[z2,z3,z4,z9,z1068,z6]),(0,[z2,z3,z4,z454,z6,z62])],[(0,[z11,z1049,z2,z3,z4,z9]),(0,[z3,z9,z5,z267,z22,z6]),(0,[z3,z4,z9,z32,z22,z6]),(0,[z2,z3,z760,z128,z5,z6])],[(0,[z2,z14,z3,z4,z109,z6]),(0,[z2,z3,z4,z1069,z9,z6])],[(0,[z175,z3,z4,z324,z9,z26]),(0,[z2,z14,z3,z4,z788,z6]),(0,[z2,z3,z4,z9,z6,z244]),(0,[z2,z624,z3,z4,z25,z6])],[(0,[z2,z14,z3,z4,z89,z6]),(0,[z11,z2,z557,z4,z9,z6]),(0,[z215,z3,z4,z87,z9,z5])],[(0,[z2,z3,z4,z5,z96,z234]),(0,[z11,z2,z3,z4,z85,z9]),(0,[z2,z3,z4,z1070,z9,z6])],[(0,[z2,z3,z4,z263,z9,z5]),(0,[z2,z14,z3,z4,z309,z5]),(0,[z2,z16,z3,z4,z9,z133])],[(0,[z2,z14,z3,z4,z5,z6]),(0,[z2,z3,z4,z1071,z5,z6]),(0,[z129,z3,z4,z9,z42,z6]),(0,[z2,z16,z3,z4,z390,z6]),(0,[z2,z3,z4,z5,z6,z1072])]],
   [[(0,[z2,z16,z3,z4,z103,z6]),(0,[z2,z44,z4,z623,z9,z5]),(0,[z3,z4,z1073,z9,z5,z6])],[(0,[z11,z2,z28,z166,z9,z6]),(0,[z2,z3,z4,z87,z5,z78])],[(0,[z1074,z2,z3,z9,z5,z6]),(0,[z2,z3,z4,z1075,z5,z6]),(0,[z86,z2,z3,z9,z5,z29]),(0,[z2,z3,z4,z1076,z9,z6])],[(0,[z1,z2,z3,z467,z4,z5])],[(0,[z0,z1,z8,z4,z5,z6]),(0,[z2,z3,z4,z481,z122,z6]),(0,[z2,z3,z4,z1077,z9,z122]),(0,[z2,z3,z4,z9,z1078,z6]),(0,[z1079,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z160,z103,z5]),(0,[z2,z3,z4,z9,z466,z61]),(0,[z2,z3,z4,z9,z1080,z6])],[(0,[z1,z301,z2,z3,z4,z5]),(0,[z11,z2,z3,z4,z9,z184]),(0,[z2,z3,z4,z9,z25,z555]),(0,[z2,z14,z3,z4,z32,z6])],[(0,[z2,z3,z4,z5,z6,z1081]),(0,[z1082,z2,z3,z4,z9,z5]),(1,[z2,z4,z9,z5,z756])],[(0,[z2,z393,z3,z467,z4,z5]),(0,[z2,z3,z4,z87,z509,z5]),(0,[z383,z186,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z1083]),(0,[z1,z2,z3,z4,z54,z6]),(0,[z2,z3,z536,z9,z5,z163]),(0,[z2,z523,z3,z79,z9,z5]),(0,[z2,z3,z9,z5,z712,z6])],[(0,[z2,z282,z3,z4,z5,z6]),(0,[z1,z2,z161,z3,z4,z6]),(0,[z2,z1084,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z961,z6]),(0,[z2,z3,z4,z1085,z5,z6])],[(0,[z2,z3,z839,z9,z5,z6])],[(0,[z2,z3,z4,z34,z5,z6]),(0,[z2,z3,z4,z1086,z5,z6]),(0,[z1087,z3,z4,z9,z5,z6]),(0,[z2,z14,z3,z4,z5,z78]),(0,[z11,z2,z3,z4,z9,z752])],[(1,[z3,z4,z718,z5,z6]),(0,[z2,z16,z3,z4,z9,z844]),(0,[z2,z16,z3,z4,z9,z845])],[(0,[z1,z2,z3,z4,z174,z6])],[(0,[z59,z3,z60,z9,z5,z6]),(1,[z2,z4,z850,z5,z6]),(0,[z11,z2,z3,z4,z9,z1088]),(0,[z2,z3,z1089,z4,z9,z5])],[(0,[z2,z3,z4,z9,z6,z1090]),(0,[z2,z3,z4,z1091,z5,z6]),(0,[z459,z2,z3,z21,z5,z6]),(0,[z2,z3,z4,z160,z47,z466])],[(0,[z2,z3,z4,z1092,z9,z6]),(0,[z1093,z2,z3,z9,z5,z6]),(0,[z12,z3,z80,z400,z5,z6]),(0,[z2,z3,z1094,z9,z5,z6])]],
   [[(0,[z11,z2,z3,z4,z9,z448]),(0,[z2,z3,z4,z1095,z5,z6]),(0,[z3,z536,z9,z5,z22,z6]),(1,[z2,z3,z4,z6,z764])],[(0,[z1,z2,z3,z917,z5,z6]),(0,[z2,z3,z4,z40,z9,z259])],[(0,[z256,z2,z4,z9,z5,z61]),(0,[z2,z3,z4,z1096,z9,z6])],[(0,[z2,z3,z4,z87,z103,z5]),(0,[z395,z2,z3,z9,z5,z29])],[(0,[z2,z3,z4,z9,z185,z419]),(0,[z2,z3,z536,z9,z5,z106]),(0,[z2,z3,z4,z9,z1097,z6]),(0,[z2,z3,z1098,z9,z5,z6]),(0,[z2,z3,z4,z1099,z5,z6])],[(0,[z2,z3,z4,z9,z5,z818]),(0,[z2,z3,z1100,z9,z5,z6]),(0,[z2,z3,z591,z69,z5,z6]),(0,[z2,z14,z3,z4,z823,z6]),(0,[z2,z3,z4,z9,z259,z62])],[],[(0,[z1,z175,z3,z4,z26,z6]),(0,[z383,z3,z4,z263,z9,z5]),(0,[z2,z16,z3,z4,z9,z796])],[(0,[z11,z183,z2,z3,z9,z6]),(0,[z2,z3,z4,z9,z5,z1101]),(0,[z127,z2,z3,z128,z5,z6]),(0,[z2,z3,z4,z9,z1102,z6]),(0,[z112,z2,z3,z9,z868,z6]),(0,[z2,z3,z4,z1103,z5,z6]),(1,[z2,z3,z9,z5,z712])],[(0,[z175,z3,z4,z9,z726,z6]),(0,[z1104,z3,z4,z9,z5,z6]),(0,[z11,z2,z3,z4,z264,z6]),(0,[z127,z2,z3,z128,z174,z6])],[(0,[z11,z2,z393,z3,z4,z6]),(0,[z2,z3,z4,z1077,z9,z5]),(0,[z2,z3,z4,z316,z25,z6]),(0,[z2,z3,z4,z1105,z9,z6])],[(0,[z2,z14,z3,z4,z204,z6]),(0,[z2,z3,z4,z9,z5,z719]),(0,[z2,z3,z4,z397,z25,z6])],[(0,[z2,z1106,z3,z4,z5,z6])],[(0,[z2,z14,z3,z356,z5,z6]),(0,[z2,z3,z1107,z9,z5,z6]),(0,[z2,z1108,z3,z4,z5,z6]),(0,[z2,z1109,z3,z4,z9,z6]),(0,[z43,z254,z3,z4,z9,z5])],[(0,[z2,z3,z4,z9,z5,z1110]),(0,[z2,z3,z1111,z4,z9,z5]),(0,[z1112,z3,z4,z9,z5,z6]),(0,[z2,z3,z79,z4,z390,z5])],[(0,[z49,z2,z14,z50,z5,z6]),(0,[z2,z3,z4,z1113,z9,z5])]],
   [[(0,[z2,z3,z4,z9,z1114,z6]),(0,[z169,z3,z467,z4,z9,z5]),(0,[z2,z1115,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z25,z309])],[(0,[z91,z3,z4,z9,z5,z629]),(0,[z2,z3,z4,z9,z5,z779]),(0,[z2,z16,z3,z4,z9,z1116]),(0,[z127,z2,z3,z760,z5,z6])],[(0,[z11,z2,z4,z488,z9,z6]),(0,[z2,z44,z536,z9,z5,z143])],[(0,[z41,z3,z4,z70,z5,z6]),(0,[z11,z2,z3,z4,z506,z6]),(0,[z2,z3,z4,z9,z726,z6]),(0,[z1,z426,z2,z3,z4,z5]),(0,[z1,z2,z4,z77,z5,z6]),(0,[z86,z2,z16,z3,z9,z29])],[(0,[z186,z2,z3,z4,z249,z6]),(0,[z1,z1117,z3,z4,z5,z6]),(0,[z215,z3,z9,z5,z267,z6])],[(0,[z49,z383,z3,z9,z5,z6]),(0,[z1,z2,z286,z4,z5,z6]),(0,[z2,z3,z4,z6,z221,z234])],[(0,[z2,z282,z3,z356,z5,z6]),(0,[z3,z4,z727,z9,z5,z6]),(0,[z1118,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z1119,z5,z6])],[(0,[z183,z2,z3,z9,z5,z6]),(0,[z2,z3,z1120,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z1121]),(0,[z1,z2,z3,z4,z555,z5]),(0,[z2,z3,z4,z9,z5,z962]),(0,[z2,z16,z3,z9,z267,z6]),(0,[z2,z1122,z3,z4,z9,z6])],[(0,[z2,z16,z3,z4,z9,z521]),(0,[z11,z2,z14,z3,z4,z96]),(0,[z2,z3,z1123,z9,z5,z6]),(0,[z2,z3,z4,z390,z5,z61])],[(0,[z2,z3,z4,z9,z5,z96])],[(0,[z2,z1124,z3,z4,z5,z6]),(0,[z2,z14,z3,z79,z5,z163]),(0,[z2,z3,z4,z1125,z9,z6])],[(0,[z2,z4,z9,z5,z1126,z6]),(0,[z2,z16,z3,z4,z9,z65]),(0,[z1,z1082,z2,z3,z4,z5])],[(0,[z183,z2,z7,z3,z9,z6]),(0,[z2,z3,z9,z64,z868,z6])],[(0,[z2,z3,z4,z1127,z9,z6]),(0,[z1,z2,z3,z4,z5,z418]),(0,[z2,z3,z4,z9,z5,z1128]),(0,[z2,z3,z4,z9,z5,z1129]),(0,[z1130,z2,z3,z4,z5,z6])],[(0,[z91,z16,z3,z4,z9,z106]),(0,[z654,z3,z4,z9,z5,z106]),(0,[z682,z1,z2,z4,z5,z6]),(0,[z2,z3,z4,z9,z868,z6]),(0,[z2,z3,z4,z1131,z5,z6])],[(0,[z2,z3,z4,z986,z405,z5]),(0,[z2,z3,z4,z1132,z5,z6]),(0,[z59,z3,z60,z9,z5,z418]),(0,[z41,z3,z4,z527,z70,z5]),(0,[z2,z16,z3,z4,z1099,z6]),(0,[z2,z16,z4,z9,z6,z279]),(0,[z2,z152,z4,z9,z5,z143]),(0,[z2,z3,z4,z9,z185,z617])]],
   [[(0,[z2,z3,z4,z9,z6,z1133]),(0,[z2,z16,z3,z4,z172,z6])],[(0,[z2,z16,z3,z4,z527,z9]),(0,[z2,z14,z544,z4,z5,z6]),(0,[z11,z2,z3,z4,z9,z78])],[(0,[z11,z2,z3,z4,z592,z9]),(0,[z43,z3,z4,z9,z5,z118]),(0,[z426,z2,z16,z3,z4,z9])],[(0,[z2,z3,z4,z9,z1134,z6]),(0,[z11,z2,z3,z1001,z4,z9]),(1,[z2,z3,z760,z5,z6]),(0,[z1135,z2,z4,z9,z5,z6])],[(0,[z2,z3,z1136,z9,z5,z6])],[(0,[z2,z3,z4,z9,z5,z724]),(0,[z215,z3,z4,z9,z5,z6]),(0,[z2,z14,z4,z15,z6,z51])],[(0,[z2,z3,z4,z1137,z5,z6]),(0,[z2,z3,z4,z5,z6,z1138]),(0,[z2,z3,z4,z1139,z5,z6])],[(0,[z2,z3,z4,z128,z326,z6]),(0,[z2,z3,z4,z9,z1140,z6])],[(0,[z2,z3,z4,z158,z9,z5]),(0,[z2,z3,z4,z1141,z5,z6])],[(0,[z2,z3,z4,z9,z5,z1142]),(0,[z2,z3,z4,z9,z5,z1143]),(0,[z2,z28,z9,z5,z559,z6]),(0,[z2,z3,z4,z321,z5,z6]),(0,[z11,z2,z203,z4,z9,z6])],[(0,[z2,z14,z3,z467,z4,z5])],[(0,[z1,z2,z4,z639,z5,z6]),(0,[z2,z3,z4,z139,z211,z6]),(0,[z11,z2,z4,z9,z836,z6]),(0,[z215,z3,z4,z9,z32,z6])],[(0,[z2,z3,z4,z9,z1144,z6])],[(0,[z2,z3,z4,z575,z58,z6]),(0,[z2,z3,z4,z1145,z5,z6])],[(0,[z2,z3,z79,z9,z5,z305]),(0,[z2,z14,z3,z4,z54,z6]),(0,[z2,z14,z4,z222,z5,z6]),(0,[z2,z3,z4,z9,z1146,z6])],[(0,[z2,z14,z161,z3,z4,z6]),(0,[z2,z28,z166,z9,z5,z6]),(0,[z1,z2,z14,z16,z4,z6]),(0,[z2,z3,z4,z321,z32,z6]),(0,[z2,z3,z4,z139,z272,z6])]],
   [[(0,[z2,z3,z4,z9,z5,z1147]),(0,[z2,z3,z4,z982,z9,z6])],[(0,[z301,z2,z393,z3,z4,z5]),(0,[z2,z3,z4,z1148,z5,z6]),(0,[z2,z16,z3,z4,z9,z309])],[(0,[z2,z1149,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z1150]),(0,[z2,z3,z4,z9,z5,z1151])],[(0,[z2,z282,z3,z467,z4,z5]),(0,[z2,z14,z3,z4,z174,z6])],[(0,[z11,z2,z3,z356,z9,z6]),(0,[z1152,z2,z3,z4,z9,z6]),(0,[z2,z14,z3,z4,z280,z6]),(0,[z2,z3,z4,z1153,z9,z6])],[(0,[z11,z1,z33,z2,z4,z6]),(0,[z468,z92,z3,z4,z9,z6]),(0,[z2,z4,z9,z5,z61,z756])],[(0,[z11,z2,z645,z4,z9,z6]),(0,[z49,z2,z50,z9,z5,z305]),(0,[z2,z3,z4,z1021,z5,z6]),(0,[z2,z16,z3,z4,z1044,z6]),(0,[z2,z3,z145,z9,z64,z6])],[(0,[z2,z3,z1154,z9,z5,z6]),(0,[z2,z3,z4,z9,z209,z6]),(0,[z2,z4,z9,z5,z756,z143])],[(0,[z183,z2,z16,z3,z9,z6]),(0,[z2,z282,z161,z3,z4,z6]),(0,[z2,z3,z4,z1155,z9,z5]),(0,[z2,z3,z4,z9,z1156,z5])],[(0,[z2,z16,z3,z536,z9,z6]),(0,[z2,z3,z485,z9,z63,z6]),(0,[z1157,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z1158,z9,z5]),(0,[z1,z2,z3,z4,z126,z6]),(0,[z1,z112,z2,z3,z63,z6]),(0,[z2,z16,z4,z9,z53,z6]),(0,[z2,z3,z4,z9,z5,z133]),(0,[z2,z3,z4,z40,z54,z9]),(0,[z2,z3,z4,z432,z6,z62])],[(0,[z2,z16,z3,z4,z9,z612]),(0,[z1,z2,z572,z4,z5,z6]),(0,[z2,z3,z4,z982,z9,z78]),(0,[z2,z3,z4,z9,z6,z1159]),(0,[z2,z3,z4,z9,z466,z6])],[],[(0,[z301,z2,z3,z4,z9,z5]),(0,[z1160,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z1161,z9,z6]),(0,[z383,z426,z3,z4,z9,z5]),(0,[z2,z3,z4,z5,z1162,z6]),(0,[z2,z3,z536,z40,z9,z5])],[(0,[z215,z3,z4,z9,z5,z118]),(0,[z215,z3,z4,z54,z9,z6])],[(0,[z0,z3,z467,z4,z9,z5]),(0,[z1,z2,z7,z3,z4,z6]),(0,[z2,z3,z4,z9,z292,z6]),(0,[z1,z2,z4,z621,z5,z6]),(0,[z2,z14,z3,z4,z895,z6]),(0,[z2,z81,z3,z4,z31,z6]),(0,[z2,z523,z4,z9,z5,z143])]],
   [[],[(0,[z11,z2,z3,z79,z9,z163]),(0,[z2,z3,z4,z139,z71,z6])],[(0,[z2,z841,z4,z9,z5,z6]),(0,[z2,z3,z4,z40,z1015,z9])],[(0,[z12,z16,z3,z80,z9,z6]),(0,[z175,z3,z4,z506,z26,z6])],[(0,[z43,z3,z4,z9,z5,z121]),(0,[z2,z3,z4,z9,z5,z305]),(0,[z1,z2,z3,z5,z267,z6])],[(0,[z2,z14,z526,z4,z5,z6])],[],[(0,[z2,z1163,z3,z4,z9,z6]),(0,[z2,z16,z3,z4,z400,z6]),(0,[z1164,z2,z3,z4,z5,z6]),(0,[z1,z91,z3,z4,z5,z106]),(0,[z2,z14,z3,z4,z5,z901]),(0,[z2,z3,z4,z9,z5,z844]),(0,[z2,z3,z4,z9,z5,z845]),(0,[z2,z3,z4,z9,z71,z259])],[(0,[z2,z3,z4,z9,z1165,z6]),(0,[z1,z2,z528,z4,z5,z6]),(0,[z2,z3,z4,z9,z1166,z6]),(0,[z49,z383,z50,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z259]),(0,[z2,z16,z3,z4,z158,z9]),(0,[z3,z4,z1167,z9,z5,z6])],[],[(0,[z2,z1168,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z1169,z6])],[(0,[z1,z2,z336,z4,z5,z6]),(0,[z1,z2,z3,z4,z324,z5]),(0,[z383,z14,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z260,z5]),(0,[z2,z14,z3,z4,z909,z6]),(0,[z2,z3,z4,z1170,z9,z6])],[(0,[z11,z59,z3,z60,z9,z6]),(0,[z2,z3,z4,z1171,z9,z5]),(0,[z2,z3,z4,z9,z5,z1172]),(0,[z2,z3,z4,z5,z6,z1173]),(0,[z2,z3,z4,z1174,z5,z6]),(0,[z2,z3,z4,z900,z5,z133]),(0,[z2,z3,z193,z760,z5,z6])],[(0,[z2,z1175,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z1176])],[(0,[z11,z2,z282,z3,z4,z6]),(0,[z2,z14,z3,z4,z555,z5]),(0,[z2,z3,z4,z9,z5,z1177]),(0,[z3,z4,z9,z5,z6,z1178]),(0,[z229,z2,z4,z9,z5,z61])],[]],
   [[(0,[z2,z3,z4,z9,z5,z1179]),(0,[z1,z2,z3,z4,z1054,z6]),(0,[z278,z2,z14,z4,z5,z6])],[(0,[z2,z3,z4,z160,z5,z234]),(0,[z2,z3,z4,z139,z6,z764])],[],[(0,[z11,z3,z4,z170,z9,z6]),(0,[z3,z4,z249,z170,z9,z6]),(0,[z1,z2,z3,z4,z995,z6]),(0,[z2,z3,z4,z9,z1180,z6]),(0,[z2,z16,z3,z4,z9,z737])],[(0,[z2,z14,z3,z4,z5,z418]),(0,[z2,z4,z9,z850,z5,z6]),(0,[z1181,z2,z3,z4,z5,z6])],[(0,[z0,z16,z8,z4,z9,z6]),(0,[z2,z3,z4,z1182,z5,z6]),(0,[z11,z127,z2,z3,z128,z6]),(0,[z44,z4,z9,z5,z22,z143])],[(0,[z2,z16,z431,z4,z9,z6]),(0,[z634,z3,z4,z9,z5,z118]),(0,[z2,z3,z4,z9,z276,z6]),(0,[z2,z3,z536,z9,z5,z305]),(0,[z3,z4,z263,z170,z9,z5]),(0,[z476,z2,z3,z4,z263,z9]),(0,[z819,z2,z3,z4,z9,z5]),(0,[z285,z2,z3,z4,z25,z6]),(0,[z609,z2,z3,z189,z9,z6]),(0,[z1183,z3,z4,z9,z5,z6])],[(0,[z2,z3,z4,z1184,z5,z6]),(0,[z2,z3,z4,z126,z6,z234])],[(0,[z2,z3,z4,z1185,z9,z6]),(0,[z59,z3,z727,z9,z5,z6])],[(0,[z11,z2,z3,z4,z9,z6]),(0,[z3,z4,z19,z718,z5,z6]),(0,[z771,z2,z3,z4,z9,z5])],[(0,[z169,z4,z135,z9,z5,z6]),(0,[z426,z2,z14,z3,z4,z5]),(0,[z11,z2,z3,z4,z451,z6])],[(0,[z301,z2,z3,z356,z9,z5]),(0,[z2,z3,z4,z9,z1186,z6]),(0,[z2,z3,z4,z9,z6,z1187]),(0,[z540,z3,z4,z9,z26,z6]),(0,[z1,z2,z16,z3,z4,z6])],[(0,[z11,z2,z3,z4,z481,z6]),(0,[z2,z3,z1188,z4,z9,z5])],[(0,[z2,z3,z4,z1015,z9,z39])],[(0,[z2,z1189,z4,z9,z5,z6]),(0,[z236,z2,z3,z9,z63,z6]),(0,[z1,z1190,z2,z3,z4,z5]),(0,[z86,z2,z14,z3,z5,z29]),(0,[z2,z3,z4,z1191,z5,z6])],[(0,[z2,z393,z16,z3,z4,z6]),(0,[z11,z2,z198,z4,z9,z6]),(0,[z2,z3,z4,z249,z263,z9]),(0,[z2,z16,z3,z4,z446,z6]),(0,[z577,z2,z4,z9,z5,z61]),(0,[z2,z3,z4,z390,z5,z6])]],
   [[(0,[z2,z3,z4,z1192,z5,z6]),(0,[z2,z3,z4,z1193,z9,z5]),(0,[z2,z16,z3,z4,z9,z448]),(0,[z2,z3,z4,z506,z5,z6]),(0,[z2,z3,z4,z87,z5,z234]),(0,[z2,z3,z4,z40,z9,z221])],[(0,[z11,z2,z14,z16,z4,z6]),(0,[z2,z3,z4,z1194,z5,z6])],[(0,[z2,z3,z4,z9,z5,z1195]),(0,[z1196,z2,z3,z4,z9,z6]),(0,[z14,z3,z4,z170,z5,z6]),(0,[z2,z3,z1197,z4,z5,z6]),(0,[z2,z3,z4,z1198,z5,z6])],[(0,[z150,z3,z4,z19,z5,z6]),(0,[z3,z4,z1199,z9,z5,z6])],[(0,[z2,z3,z4,z107,z5,z6]),(0,[z461,z2,z3,z167,z9,z6])],[],[(0,[z2,z3,z4,z1200,z5,z6]),(0,[z2,z3,z4,z1201,z5,z6]),(0,[z2,z3,z4,z1202,z9,z6]),(0,[z2,z16,z4,z52,z53,z6]),(0,[z2,z3,z4,z264,z5,z6])],[(0,[z1203,z2,z3,z9,z5,z6]),(0,[z1204,z2,z3,z4,z5,z6])],[(0,[z1205,z2,z3,z4,z9,z5]),(0,[z2,z1206,z3,z4,z5,z6])],[(0,[z2,z3,z4,z481,z109,z6]),(0,[z2,z3,z4,z552,z6,z62])],[(0,[z1207,z2,z3,z4,z9,z6]),(0,[z91,z3,z4,z9,z5,z106]),(0,[z11,z751,z3,z4,z9,z6])],[(0,[z0,z161,z8,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z364]),(0,[z2,z3,z4,z469,z5,z6])],[(0,[z2,z3,z4,z325,z360,z6]),(0,[z11,z2,z526,z4,z9,z6])],[(0,[z2,z3,z9,z5,z1208,z6]),(0,[z2,z3,z4,z9,z733,z6])],[(0,[z2,z7,z14,z3,z4,z6]),(0,[z2,z3,z4,z481,z5,z6]),(0,[z2,z3,z4,z9,z1209,z6]),(0,[z2,z1210,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z1211]),(0,[z229,z1,z2,z4,z5,z61]),(0,[z1190,z2,z3,z4,z9,z5]),(0,[z2,z3,z4,z9,z831,z6]),(0,[z2,z3,z4,z5,z6,z234]),(0,[z2,z3,z54,z9,z267,z6]),(0,[z2,z3,z145,z9,z868,z6]),(0,[z2,z3,z4,z1212,z5,z6])],[(0,[z2,z3,z4,z1213,z5,z6])]],
   [[(0,[z2,z3,z4,z1214,z9,z6]),(0,[z1,z2,z4,z372,z5,z6]),(0,[z1,z2,z44,z4,z5,z143]),(0,[z1215,z2,z3,z4,z5,z6])],[(0,[z3,z4,z718,z70,z5,z6]),(0,[z2,z3,z4,z1216,z5,z6]),(0,[z2,z14,z4,z15,z5,z6]),(0,[z2,z14,z3,z4,z126,z6]),(0,[z2,z3,z4,z1217,z5,z6])],[(0,[z33,z841,z4,z9,z5,z6]),(0,[z1,z33,z169,z4,z5,z6]),(0,[z49,z2,z504,z9,z5,z6]),(0,[z2,z3,z4,z9,z1218,z6]),(0,[z2,z526,z3,z4,z139,z6]),(0,[z1219,z2,z3,z4,z9,z6])],[(0,[z2,z3,z4,z9,z5,z1061]),(0,[z2,z16,z3,z4,z506,z6]),(0,[z49,z476,z2,z50,z9,z6]),(0,[z2,z3,z4,z9,z309,z62])],[(0,[z2,z3,z4,z1220,z5,z6]),(0,[z2,z3,z4,z250,z5,z6]),(0,[z2,z3,z4,z9,z904,z6])],[(0,[z301,z2,z282,z3,z4,z5]),(0,[z2,z3,z4,z9,z5,z1221]),(0,[z11,z2,z4,z9,z686,z6]),(0,[z682,z2,z16,z4,z9,z6]),(0,[z2,z3,z103,z5,z267,z6]),(0,[z2,z3,z4,z1015,z9,z5])],[(0,[z532,z11,z2,z4,z9,z6]),(0,[z2,z3,z9,z5,z29,z305]),(0,[z2,z4,z850,z77,z5,z6])],[(0,[z1,z2,z4,z850,z5,z6]),(0,[z2,z81,z3,z4,z9,z259]),(0,[z2,z3,z4,z1222,z5,z6])],[(0,[z2,z14,z3,z4,z5,z972]),(0,[z2,z3,z4,z9,z1223,z6])],[(0,[z2,z3,z4,z1224,z5,z6]),(0,[z2,z3,z4,z87,z5,z486])],[(0,[z2,z3,z4,z9,z5,z1225]),(0,[z628,z3,z4,z9,z5,z106]),(0,[z2,z16,z3,z4,z9,z1226]),(0,[z215,z3,z536,z9,z5,z6]),(0,[z2,z3,z4,z40,z38,z264])],[(0,[z2,z3,z4,z9,z5,z1227]),(0,[z2,z3,z4,z1228,z5,z6]),(0,[z11,z2,z3,z4,z9,z418]),(0,[z3,z4,z9,z5,z719,z6]),(0,[z426,z2,z3,z4,z249,z9]),(0,[z2,z3,z4,z1229,z9,z6]),(0,[z2,z14,z3,z5,z267,z6]),(0,[z2,z3,z321,z5,z267,z6]),(0,[z1230,z2,z3,z4,z9,z6])],[(0,[z2,z3,z4,z9,z1231,z6]),(0,[z2,z14,z4,z15,z5,z78])],[(0,[z1232,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z1233])],[(0,[z2,z3,z4,z1234,z9,z5]),(0,[z2,z3,z1235,z9,z5,z6]),(0,[z1,z2,z3,z4,z5,z1110]),(0,[z2,z3,z4,z9,z259,z39]),(0,[z2,z3,z536,z321,z5,z6]),(1,[z2,z3,z4,z1015,z9])],[(0,[z2,z3,z4,z9,z1236,z6]),(0,[z2,z3,z4,z765,z400,z5]),(0,[z2,z1237,z3,z4,z9,z6]),(0,[z2,z3,z4,z9,z5,z762]),(0,[z2,z14,z3,z4,z5,z259]),(0,[z2,z3,z4,z9,z904,z78]),(0,[z11,z2,z16,z4,z9,z6]),(0,[z11,z215,z3,z4,z9,z6])]],
   [[(0,[z2,z3,z4,z9,z58,z6]),(0,[z2,z3,z4,z9,z1238,z5]),(0,[z33,z169,z4,z9,z58,z6]),(0,[z2,z3,z4,z9,z5,z1239]),(0,[z11,z2,z3,z4,z250,z6]),(0,[z86,z2,z3,z661,z9,z5])],[(0,[z2,z3,z1240,z4,z5,z6]),(0,[z1,z2,z4,z67,z5,z6]),(0,[z2,z3,z518,z69,z5,z6])],[(0,[z2,z16,z3,z4,z592,z9]),(0,[z2,z14,z3,z4,z324,z5]),(0,[z2,z3,z4,z9,z1241,z6]),(0,[z2,z14,z3,z4,z260,z5]),(0,[z229,z11,z2,z4,z9,z61])],[(0,[z183,z2,z14,z3,z5,z6]),(0,[z91,z3,z4,z9,z5,z719]),(0,[z2,z14,z4,z5,z6,z279]),(0,[z2,z3,z4,z260,z5,z62])],[(0,[z11,z426,z2,z3,z4,z9]),(0,[z2,z16,z3,z4,z9,z814])],[(0,[z11,z2,z3,z4,z1217,z6]),(0,[z2,z3,z4,z38,z1015,z9])],[(0,[z841,z8,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z1242]),(0,[z2,z3,z4,z5,z6,z764])],[(0,[z169,z3,z4,z9,z5,z418])],[(0,[z2,z3,z4,z1243,z5,z6]),(0,[z2,z1244,z3,z4,z5,z6])],[(0,[z11,z2,z3,z4,z321,z6])],[(0,[z2,z3,z4,z9,z1245,z6]),(0,[z2,z3,z4,z955,z5,z133]),(0,[z2,z3,z536,z9,z5,z29]),(0,[z1246,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z5,z1247])],[(0,[z2,z3,z4,z575,z204,z6]),(0,[z2,z3,z4,z9,z122,z6]),(0,[z426,z2,z3,z4,z107,z5]),(0,[z11,z3,z4,z9,z22,z6]),(0,[z2,z16,z4,z9,z836,z6])],[(0,[z2,z3,z4,z1248,z5,z6]),(0,[z585,z3,z4,z70,z5,z6]),(0,[z2,z14,z90,z4,z5,z6]),(0,[z2,z81,z3,z4,z5,z96])],[(0,[z2,z3,z4,z1249,z9,z5]),(0,[z11,z2,z3,z4,z9,z944]),(0,[z2,z3,z79,z36,z9,z5])],[(0,[z2,z3,z4,z9,z5,z1250]),(0,[z2,z3,z4,z9,z5,z934])],[(0,[z2,z3,z4,z9,z1251,z6]),(1,[z3,z4,z9,z5,z719]),(0,[z1,z2,z3,z4,z360,z6]),(0,[z86,z2,z3,z9,z5,z712])]],
   [[(0,[z301,z2,z161,z3,z4,z9]),(0,[z2,z3,z4,z815,z9,z5]),(0,[z2,z16,z3,z4,z85,z9]),(0,[z2,z429,z4,z9,z5,z143]),(0,[z2,z3,z4,z9,z1252,z6])],[(0,[z2,z3,z4,z25,z515,z6]),(0,[z2,z3,z4,z9,z6,z1253])],[(0,[z1,z43,z3,z4,z5,z118]),(0,[z2,z16,z3,z4,z1174,z6])],[(0,[z2,z3,z4,z1254,z9,z6])],[(0,[z41,z3,z4,z592,z70,z5]),(0,[z2,z3,z4,z9,z6,z1255]),(0,[z2,z16,z28,z166,z9,z6]),(0,[z2,z14,z600,z4,z5,z6]),(0,[z11,z2,z3,z4,z6,z234]),(0,[z2,z3,z9,z5,z712,z163]),(0,[z2,z3,z4,z1256,z5,z6])],[(0,[z2,z3,z4,z9,z5,z1257]),(0,[z476,z2,z14,z3,z4,z6]),(0,[z2,z4,z9,z5,z836,z6]),(0,[z2,z16,z3,z4,z900,z6])],[(0,[z2,z3,z4,z9,z5,z796]),(0,[z2,z3,z4,z54,z9,z133])],[(0,[z12,z3,z727,z9,z5,z6]),(0,[z91,z3,z4,z604,z9,z5]),(0,[z1,z2,z3,z4,z263,z5])],[(0,[z2,z3,z4,z9,z5,z1258]),(0,[z2,z16,z3,z4,z9,z184]),(0,[z2,z3,z1259,z4,z5,z6]),(0,[z1,z2,z14,z4,z5,z6]),(0,[z2,z3,z4,z54,z103,z6])],[(0,[z2,z3,z4,z1260,z5,z6]),(0,[z11,z2,z3,z4,z1184,z6])],[(0,[z2,z3,z4,z527,z5,z62]),(0,[z2,z3,z4,z40,z9,z492]),(0,[z215,z44,z4,z9,z5,z143])],[(0,[z2,z282,z16,z3,z4,z6]),(0,[z2,z3,z4,z1261,z9,z6]),(0,[z2,z3,z1262,z9,z5,z6])],[(0,[z49,z2,z50,z9,z5,z65]),(0,[z2,z3,z4,z9,z1263,z6]),(0,[z11,z2,z4,z9,z173,z6]),(0,[z2,z16,z3,z4,z1191,z6])],[(0,[z532,z12,z3,z9,z5,z6]),(0,[z2,z1264,z3,z4,z5,z6]),(0,[z2,z3,z4,z1265,z5,z6]),(0,[z2,z14,z16,z3,z4,z78]),(0,[z2,z3,z4,z85,z9,z5])],[(0,[z2,z3,z4,z9,z1266,z6]),(0,[z1,z2,z3,z4,z6,z244]),(0,[z2,z3,z1267,z9,z5,z6]),(0,[z2,z44,z4,z321,z5,z143])],[(0,[z2,z3,z130,z9,z5,z29]),(0,[z16,z3,z4,z170,z9,z6]),(0,[z2,z3,z4,z47,z5,z785])]],
   [[(0,[z2,z3,z1268,z4,z9,z6]),(0,[z2,z3,z4,z9,z1269,z5]),(0,[z2,z3,z4,z9,z5,z1116])],[(0,[z2,z3,z4,z9,z1270,z6]),(0,[z2,z28,z3,z9,z5,z184]),(0,[z2,z1271,z3,z4,z9,z6]),(0,[z229,z2,z687,z4,z9,z5]),(0,[z2,z16,z3,z79,z9,z163]),(0,[z86,z2,z3,z205,z9,z5])],[(0,[z2,z1272,z3,z4,z5,z6]),(0,[z1273,z2,z3,z4,z9,z5]),(0,[z2,z3,z4,z1155,z250,z5]),(0,[z11,z2,z4,z9,z676,z6])],[(0,[z49,z2,z3,z9,z5,z184]),(0,[z1,z2,z14,z4,z5,z78]),(0,[z177,z2,z3,z4,z5,z486]),(0,[z2,z3,z4,z5,z1274,z6]),(0,[z2,z3,z4,z139,z5,z96])],[(0,[z2,z3,z4,z541,z6,z62])],[(0,[z532,z1,z2,z4,z5,z6]),(0,[z1275,z2,z4,z9,z5,z6]),(0,[z11,z1,z2,z3,z4,z6])],[(0,[z2,z3,z4,z9,z5,z974]),(0,[z2,z3,z769,z9,z5,z6]),(0,[z2,z3,z4,z1276,z5,z6]),(0,[z11,z2,z3,z4,z9,z259]),(0,[z2,z3,z4,z38,z9,z133])],[(0,[z2,z3,z4,z9,z5,z521]),(0,[z11,z2,z3,z467,z4,z9]),(0,[z1,z2,z3,z4,z209,z6]),(0,[z2,z14,z44,z4,z5,z143]),(0,[z224,z2,z3,z4,z320,z6]),(0,[z2,z3,z4,z1277,z5,z6])],[(0,[z2,z1278,z3,z4,z9,z6]),(0,[z2,z3,z4,z1279,z9,z5])],[(0,[z11,z301,z2,z3,z4,z9]),(0,[z2,z3,z4,z9,z1280,z6]),(0,[z2,z3,z4,z1281,z5,z6]),(0,[z12,z220,z3,z9,z5,z6]),(0,[z91,z3,z4,z586,z9,z5]),(0,[z2,z3,z4,z9,z5,z1088]),(0,[z2,z3,z4,z1282,z9,z6]),(0,[z1,z2,z4,z638,z5,z6]),(0,[z11,z2,z162,z4,z9,z6])],[(0,[z1283,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z9,z5,z65]),(0,[z1117,z3,z4,z9,z5,z6]),(0,[z2,z3,z4,z9,z886,z360]),(0,[z1,z2,z3,z4,z40,z38]),(0,[z2,z3,z4,z9,z6,z221])],[(0,[z430,z2,z14,z4,z5,z6]),(0,[z2,z14,z3,z4,z5,z1020])],[(0,[z2,z3,z4,z9,z1284,z6]),(0,[z2,z3,z4,z9,z5,z1285]),(0,[z2,z16,z3,z4,z9,z772]),(0,[z2,z16,z3,z4,z264,z6]),(0,[z2,z4,z9,z5,z6,z1286])],[],[(0,[z1287,z2,z4,z9,z5,z6]),(0,[z2,z81,z3,z4,z340,z6]),(0,[z2,z14,z4,z850,z5,z6])],[(0,[z11,z2,z3,z4,z34,z6]),(0,[z1,z2,z3,z4,z292,z6])]],
   [[],[(0,[z2,z3,z4,z9,z1288,z6])],[(0,[z2,z3,z4,z575,z5,z6]),(0,[z2,z3,z9,z5,z1289,z6]),(0,[z33,z169,z4,z575,z5,z6]),(0,[z2,z3,z4,z894,z9,z360])],[(0,[z2,z3,z227,z9,z5,z163]),(0,[z2,z3,z4,z9,z6,z1290])],[(0,[z1291,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z1292,z9,z5]),(0,[z1,z2,z3,z4,z5,z305]),(0,[z49,z2,z249,z50,z9,z6]),(0,[z2,z14,z3,z4,z5,z1026]),(0,[z584,z2,z3,z4,z139,z6]),(0,[z229,z2,z4,z5,z61,z234])],[(0,[z1293,z3,z4,z9,z5,z6])],[(0,[z0,z3,z4,z9,z5,z418]),(0,[z2,z3,z4,z9,z1294,z6]),(0,[z178,z3,z4,z70,z5,z6]),(0,[z1,z2,z358,z4,z5,z6]),(0,[z2,z16,z3,z4,z955,z133]),(0,[z2,z3,z4,z1295,z9,z5]),(0,[z2,z1296,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1097,z6]),(0,[z2,z3,z4,z1297,z5,z6]),(0,[z2,z3,z4,z5,z6,z1298]),(0,[z1299,z2,z3,z4,z9,z6])],[(0,[z2,z3,z4,z446,z5,z6]),(0,[z443,z2,z3,z4,z31,z6])],[(0,[z2,z16,z3,z4,z9,z6]),(0,[z2,z3,z4,z5,z6,z1300])],[(0,[z11,z41,z3,z4,z70,z6]),(0,[z2,z3,z4,z390,z5,z143]),(0,[z2,z3,z4,z9,z5,z1301])],[(0,[z2,z3,z4,z9,z5,z910])],[(0,[z2,z16,z3,z4,z481,z6]),(0,[z3,z4,z9,z5,z1302,z6]),(0,[z11,z1,z2,z4,z173,z6]),(0,[z11,z2,z3,z4,z260,z9]),(0,[z229,z2,z4,z478,z5,z61]),(0,[z2,z1303,z3,z4,z9,z6]),(0,[z127,z2,z3,z260,z128,z5])],[(0,[z12,z3,z188,z9,z5,z6]),(0,[z2,z3,z4,z1304,z5,z6]),(0,[z1305,z2,z3,z4,z9,z5]),(0,[z2,z3,z4,z1306,z9,z5])],[(0,[z43,z3,z4,z9,z388,z5]),(0,[z2,z3,z4,z1307,z5,z6])],[(0,[z1,z12,z3,z80,z5,z6]),(0,[z348,z1,z2,z4,z5,z6]),(0,[z2,z3,z4,z160,z5,z462]),(0,[z11,z2,z3,z4,z469,z6])]],
   [[(0,[z12,z489,z3,z9,z5,z6]),(0,[z2,z3,z4,z1308,z9,z5]),(0,[z383,z3,z4,z107,z5,z6]),(0,[z2,z3,z4,z837,z9,z5]),(0,[z11,z2,z3,z740,z9,z6]),(0,[z11,z2,z3,z4,z87,z48])],[(0,[z2,z3,z4,z1309,z9,z6]),(0,[z3,z4,z9,z1310,z5,z6]),(0,[z2,z3,z4,z103,z5,z6])],[(0,[z2,z3,z4,z1311,z5,z6]),(0,[z2,z3,z4,z9,z1312,z6]),(0,[z2,z3,z4,z9,z1313,z6]),(0,[z2,z3,z4,z31,z180,z6]),(0,[z2,z3,z4,z9,z1314,z6]),(0,[z215,z3,z4,z9,z5,z163])],[(0,[z2,z3,z4,z1315,z5,z6]),(0,[z2,z16,z3,z4,z9,z808]),(0,[z1316,z2,z3,z4,z9,z6])],[(0,[z2,z3,z4,z1317,z5,z6]),(0,[z2,z3,z4,z1318,z5,z6]),(0,[z2,z16,z3,z4,z9,z78]),(0,[z215,z44,z3,z4,z9,z5]),(0,[z2,z3,z4,z1319,z5,z6])],[(0,[z2,z3,z4,z9,z1320,z6]),(0,[z2,z3,z306,z9,z64,z6]),(0,[z229,z2,z16,z4,z9,z61])],[(1,[z841,z4,z9,z5,z6]),(0,[z2,z3,z4,z1321,z5,z6]),(0,[z2,z3,z4,z855,z400,z5]),(0,[z2,z3,z4,z9,z5,z1322]),(0,[z2,z3,z4,z1323,z5,z6]),(0,[z2,z3,z4,z9,z5,z1226]),(0,[z476,z2,z3,z4,z107,z6]),(0,[z2,z14,z3,z4,z360,z6]),(0,[z333,z2,z3,z4,z5,z462])],[(0,[z127,z2,z3,z210,z5,z6]),(0,[z2,z3,z4,z103,z32,z6])],[(0,[z1,z2,z624,z4,z5,z6]),(0,[z1324,z2,z3,z4,z9,z6]),(0,[z2,z3,z4,z1325,z9,z5])],[(0,[z2,z3,z4,z1326,z5,z6]),(0,[z1327,z2,z3,z9,z5,z6]),(0,[z443,z2,z16,z4,z9,z6]),(0,[z2,z3,z4,z569,z47,z5])],[(0,[z2,z3,z4,z9,z5,z612]),(0,[z1,z2,z3,z4,z527,z5]),(0,[z43,z3,z4,z635,z9,z5]),(0,[z2,z3,z4,z9,z5,z1011]),(0,[z49,z11,z1,z2,z4,z6]),(0,[z2,z16,z4,z9,z53,z259]),(0,[z2,z3,z4,z31,z6,z62])],[(0,[z2,z3,z4,z9,z5,z785])],[(0,[z0,z504,z4,z9,z5,z6]),(0,[z11,z2,z4,z639,z9,z6]),(0,[z2,z3,z4,z19,z209,z6]),(0,[z43,z3,z4,z9,z5,z719]),(0,[z2,z3,z4,z1328,z9,z6]),(0,[z1,z2,z3,z4,z5,z96]),(0,[z2,z3,z4,z103,z5,z78]),(0,[z2,z3,z4,z1329,z5,z6]),(0,[z2,z3,z4,z87,z6,z244])],[(0,[z2,z3,z4,z386,z6,z62])],[(0,[z2,z3,z4,z9,z1330,z6]),(0,[z2,z3,z4,z1331,z5,z6]),(0,[z2,z14,z3,z4,z263,z5]),(0,[z2,z3,z4,z1332,z9,z6]),(0,[z11,z2,z44,z4,z9,z143]),(0,[z2,z16,z4,z9,z669,z6]),(0,[z2,z3,z4,z9,z326,z6])],[(0,[z2,z161,z3,z4,z9,z6]),(0,[z2,z3,z4,z1333,z9,z5]),(0,[z2,z14,z4,z678,z5,z6]),(0,[z215,z3,z4,z9,z5,z106]),(0,[z186,z3,z4,z170,z5,z6]),(0,[z2,z14,z16,z4,z15,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 503) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 503).take 508) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1011).take 419) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1430)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [503, 508, 419] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 161).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 161).take 152).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 313).take 156).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 469).take 43).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [161, 152, 156, 43] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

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

end PEqualNP.Outside.L_meta_81237

theorem PEqualNP.Outside.L_meta_81237 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936938152 * 2 ^ 32 + 3903373440) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936938152 * 2 ^ 32 + 3903373440) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_81237.solve