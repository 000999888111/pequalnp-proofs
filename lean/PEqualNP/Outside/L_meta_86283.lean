import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86283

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
  Nat.testBit (4008241896 * 2 ^ 32 + 4008231040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x80451586cc30de18#64 ++ 0x1008a2b0d9861bc3#64 ++ 0xa8cf3f8fdc71fe3d#64 ++ 0xf519e7f1fb8e3fc7#64 : BitVec 256),
   (0x03124c3145862ae8#64 ++ 0x2062498628b0c55d#64 ++ 0xf733cc71e78e3fff#64 ++ 0xfee6798e3cf1c7ff#64 : BitVec 256),
   (0x3828b05a380b4570#64 ++ 0x4705160b470168ae#64 ++ 0xb83cf07e380fc7fe#64 ++ 0xf7079e0fc701f8ff#64 : BitVec 256),
   (0x1d80fe803ed00781#64 ++ 0x03b01fd007da00f0#64 ++ 0x5fc0ff803ff007c7#64 ++ 0x6bf81ff007fe00f8#64 : BitVec 256),
   (0x7eff0000336db000#64 ++ 0x8fdfe000066db600#64 ++ 0x7fff00003ffff807#64 ++ 0xafffe00007ffff00#64 : BitVec 256),
   (0x5fffeb6d80000002#64 ++ 0x0bfffd6db0000000#64 ++ 0xdfffffffc0000007#64 ++ 0xdbfffffff8000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xf733cc71e78e3fff 0xfee6798e3cf1c7ff

def z1 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z2 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z3 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xdfffffffc0000007 0xdbfffffff8000000

def z4 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x7fff00003ffff807 0xafffe00007ffff00

def z5 : W := mkw 0x80450586c430da18 0x1008a0b0d8861b43 0xa0cf0f8fc471f839 0x9419e1f1f88e3f07

def z6 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0xa8cf3f8fdc71fe3d 0xf519e7f1fb8e3fc7

def z7 : W := mkw 0x0312482101842080 0x2062490420308410 0x4700000003800000 0x08e0000000700000

def z8 : W := mkw 0x81005db7cc924ef8 0x30200bb6f99249df 0x8000ffffc00007f8 0x50001ffff80000ff

def z9 : W := mkw 0x03124831018620e0 0x206249062030c41c 0x5730c070238e01c2 0x0ae6180e0471c038

def z10 : W := mkw 0x804511868830d410 0x1008a230d1061a82 0x08cc338e1871c000 0x01198671c30e3800

def z11 : W := mkw 0x7fffeb6db36db002 0x8ffffd6db66db600 0xfffffffffffff807 0xffffffffffffff00

def z12 : W := mkw 0x46d7000000000000 0x08dae00000000000 0x47c3000000000001 0x08f8600000000000

def z13 : W := mkw 0x0000b05a08024570 0x4000160b410048ae 0xa80cf07e1801c7fc 0xf5019e0fc30038ff

def z14 : W := mkw 0x0000041045862ae8 0x2000008208b0c55d 0x20000000278e3ff8 0x2400000004f1c7ff

def z15 : W := mkw 0x5ceda34c80000002 0x0b9db46990000000 0x08cc338e00000000 0x01198671c0000000

def z16 : W := mkw 0x000014800c100600 0x00000290018200c0 0x08c03f801c700605 0x611807f0038e00c0

def z17 : W := mkw 0x0212003141062868 0x204240062820c50d 0xa0330071c00e3838 0x9406600e3801c707

def z18 : W := mkw 0x3da8feda3edb47f1 0x47b51fdb47db68fe 0xfffcfffe3fffc7ff 0xffff9fffc7fff8ff

def z19 : W := mkw 0x1c80a20032400101 0x0390144006480020 0x0000000000000000 0x0000000000000000

def z20 : W := mkw 0x627f005a012ff070 0xcc4fe00b4025fe0e 0xa03f007e000ff838 0x9407e00fc001ff07

def z21 : W := mkw 0x5fbaea6900000002 0x0bf75d4d20000000 0x5730c07000000002 0x0ae6180e00000000

def z22 : W := mkw 0xdfffffefcc30de1a 0x1bfffffdf9861bc3 0xffffffffdc71fe3f 0xfffffffffb8e3fc7

def z23 : W := mkw 0x83125cb34db6fef8 0x30624b9669b6dfdf 0xf733cc71ffffffff 0xfee6798e3fffffff

def z24 : W := mkw 0x80450106c020d818 0x1008a020d8041b03 0xa00f000fc001f838 0x9401e001f8003f07

def z25 : W := mkw 0x427f017dc106286a 0x284fe02fb820c50d 0xa03f007fc00e3838 0x9407e00ff801c707

def z26 : W := mkw 0x025700000124b000 0x004ae00000249600 0x7fff00003ffff807 0xafffe00007ffff00

def z27 : W := mkw 0xa06d15decc3bde78 0x540da2bbd9877bcf 0xa8ff3fffdc7ffe3d 0xf51fe7fffb8fffc7

def z28 : W := mkw 0x000014803ed00781 0x0000029007da00f0 0x000000003ff007c0 0x2000000007fe00f8

def z29 : W := mkw 0x427f016d80000002 0x084fe02db0000000 0x803f007fc0000000 0x9007e00ff8000000

def z30 : W := mkw 0x1c80000032400000 0x0390000006480000 0x5fc000003ff00007 0x2bf8000007fe0000

def z31 : W := mkw 0xdfffeb6fc020d81a 0x1bfffd6df8041b03 0xffffffffc001f83f 0xdffffffff8003f07

def z32 : W := mkw 0x3da8fe803ed90781 0x07b51fd007db20f0 0x7ffcff803fffc7c7 0xefff9ff007fff8f8

def z33 : W := mkw 0x0045000000209000 0x0008a00000041200 0x28cf00001c71f805 0xa519e000038e3f00

def z34 : W := mkw 0xfeff1586ff7dfe18 0x9fdfe2b0dfefbfc3 0xffff3f8ffffffe3f 0xffffe7f1ffffffc7

def z35 : W := mkw 0x80001586cc104e18 0x100002b0d98209c3 0x80003f8fc0000638 0x500007f1f80000c7

def z36 : W := mkw 0x0212000001042000 0x0042400000208400 0x4703000007803801 0x08e0600000f00700

def z37 : W := mkw 0x03124c2145842a88 0x2062498428b08551 0x47030c01c7803801 0x08e0618038f00700

def z38 : W := mkw 0x3828b04a38094510 0x47051609470128a2 0x080c300e1801c000 0x01018601c3003800

def z39 : W := mkw 0x80450584c4309a08 0x1008a0b098861341 0x00c30f81c4703801 0x001861f0388e0700

def z40 : W := mkw 0x7effa34cb36db002 0x8fdff469966db600 0x7fff338e3ffff807 0xafffe671c7ffff00

def z41 : W := mkw 0x0000040044000a08 0x0000008008800141 0xa0030c01c4003e3d 0xf4006180388007c7

def z42 : W := mkw 0x0100eb6d80000002 0x00201d6db0000000 0x8000ffffc0000000 0x50001ffff8000000

def z43 : W := mkw 0x7a7fb17fb80b4572 0x4f4ff62ff70168ae 0xb83ff07ff80fc7fe 0xf707fe0fff01f8ff

def z44 : W := mkw 0xe27f1586cd3dfe18 0x9c4fe2b0d9a7bfc3 0xa8ff3f8fdc7ffe3d 0xf51fe7f1fb8fffc7

def z45 : W := mkw 0x0000000000000000 0x0000000000000000 0x880c300e00000004 0xd1018601c0000000

def z46 : W := mkw 0x0000a34c80000002 0x0000146990000000 0x0000338e00000000 0x00000671c0000000

def z47 : W := mkw 0x1d80ea0000000000 0x03b01d4000000000 0x5700c00000000002 0x0ae0180000000000

def z48 : W := mkw 0x0000b05a08024570 0x4000160b410048ae 0x8000f07e000007f8 0x50001e0fc00000ff

def z49 : W := mkw 0x1800b4803c100700 0x03001690078200e0 0x18c0ff803c7007c7 0x63181ff0078e00f8

def z50 : W := mkw 0x7eba0000334d2000 0x8fd740000669a400 0x57300000238e0002 0x0ae600000471c000

def z51 : W := mkw 0x01004c0004800280 0x0020098000900050 0x5700cc00278007c7 0x6ae0198004f000f8

def z52 : W := mkw 0x825715b7cd36fe78 0x304ae2b6f9a6dfcf 0xa8ff3fffdc7ffe3d 0xf51fe7fffb8fffc7

def z53 : W := mkw 0x0212000001042000 0x0042400000208400 0x77330000278e3807 0xaee6600004f1c700

def z54 : W := mkw 0x7fff4c3177efbae8 0xafffe9862efdf75d 0xffffcc71ffffffff 0xfffff98e3fffffff

def z55 : W := mkw 0x80450104c0209808 0x1008a02098041301 0x00030001c0003800 0x0000600038000700

def z56 : W := mkw 0x1d80ea0032c00181 0x03b01d4006580030 0x5700c000238001c2 0x0ae0180004700038

def z57 : W := mkw 0x1d80fa003ac00581 0x03b01f40075800b0 0x5f00f0003b8007c6 0x6be01e00077000f8

def z58 : W := mkw 0x0000000000000000 0x0000000000000000 0x1000c000200007c6 0x62001800040000f8

def z59 : W := mkw 0x05805e800ed00681 0x00b00bd001da00d0 0x4fc03f801ff00605 0x69f807f003fe00c0

def z60 : W := mkw 0x800014824c30de18 0x1000029049861bc3 0x200000001c71fe38 0x24000000038e3fc7

def z61 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xc703cc71c7803ff9 0x58e0798e38f007ff

def z62 : W := mkw 0x7ced000032699000 0x8f9da000064d3200 0x08cc00001871c000 0x01198000030e3800

def z63 : W := mkw 0xb86db5cefc39df18 0x570db6b9df873be3 0xa8cf3f8fdc71fe3d 0xf519e7f1fb8e3fc7

def z64 : W := mkw 0x0100fe800c900781 0x00201fd0019200f0 0x0000ff80000007c0 0x40001ff0000000f8

def z65 : W := mkw 0x0312483100020060 0x006249062000400c 0xf733cc71e00e07ff 0xfee6798e3c01c0ff

def z66 : W := mkw 0x0145eb6d80000002 0x0028bd6db0000000 0x88cfffffc0000005 0xd119fffff8000000

def z67 : W := mkw 0x80450506c420da18 0x1008a0a0d8841b43 0xa00f0c0fc401fe3d 0xf401e181f8803fc7

def z68 : W := mkw 0x800014824c30de18 0x1000029049861bc3 0xa0030c01dc71fe3d 0xf40061803b8e3fc7

def z69 : W := mkw 0x20001012380b4570 0x44000202470168ae 0x20000000380fc7f8 0x240000000701f8ff

def z70 : W := mkw 0x47d74b2580000002 0x08fae964b0000000 0x47c30f81c0000001 0x08f861f038000000

def z71 : W := mkw 0x20000000336db000 0x84000000066db600 0x200000003ffff800 0x2400000007ffff00

def z72 : W := mkw 0x7effb05a3b6ff570 0xcfdff60b476dfeae 0xfffff07e3fffffff 0xfffffe0fc7ffffff

def z73 : W := mkw 0x0212041045862ae8 0x2042408208b0c55d 0x77330000278e3fff 0xaee6600004f1c7ff

def z74 : W := mkw 0x0045010480000000 0x0008a02090000000 0x88cf3f8fc0000005 0xd119e7f1f8000000

def z75 : W := mkw 0x7eba0000336db000 0x8fd74000066db600 0x773000003ffff802 0x2ee6000007ffff00

def z76 : W := mkw 0x7fffeb6db34d2002 0x8ffffd6db669a400 0xdfffffffe38e0007 0xdbfffffffc71c000

def z77 : W := mkw 0x3828005a300b4070 0x4705000b4601680e 0xb83c007e380fc03e 0xb707800fc701f807

def z78 : W := mkw 0xa0451596fc3bdf78 0x5408a2b2df877bef 0xa8cf3f8ffc7ffffd 0xf519e7f1ff8fffff

def z79 : W := mkw 0x8145ffefcc30de1a 0x1028bffdf9861bc3 0xa8cfffffdc71fe3d 0xf519fffffb8e3fc7

def z80 : W := mkw 0x3828a058300b0160 0x4705140b0601602c 0x983cf07e200e01c6 0xd3079e0fc401c038

def z81 : W := mkw 0x9d80ff86fed04f99 0x13b01ff0dfda09f3 0xdfc0ff8ffff007ff 0x7bf81ff1fffe00ff

def z82 : W := mkw 0x2028005a000b4070 0x4405000b4001680e 0xa03c007e000fc038 0x9407800fc001f807

def z83 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xd73fc07fc0000002 0x9ae7f80ff8000000

def z84 : W := mkw 0x7ceda34cb2699002 0x8f9db469964d3200 0x08cc338e1871c000 0x01198671c30e3800

def z85 : W := mkw 0xc27f016fc020d81a 0x184fe02df8041b03 0xa03f007fc001f838 0x9407e00ff8003f07

def z86 : W := mkw 0x0212040045042a08 0x0042408008a08541 0xf7330c01e78e3e3f 0xfee661803cf1c7c7

def z87 : W := mkw 0x0212002100000000 0x0042400420000000 0x80330071c0000000 0x9006600e38000000

def z88 : W := mkw 0x1800b00038000500 0x03001600070000a0 0x0800300018000000 0x0100060003000000

def z89 : W := mkw 0x804514824c30de18 0x1008a29049861bc3 0x28cf00001c71fe3d 0xa519e000038e3fc7

def z90 : W := mkw 0x000014800c900781 0x00000290019200f0 0x00000000000007c0 0x00000000000000f8

def z91 : W := mkw 0x0000100208004410 0x0000020041000882 0xa80c300e1801c63c 0xf5018601c30038c7

def z92 : W := mkw 0x1d80fe823ed04791 0x03b01fd047da08f2 0xffccff8e3ff1c7ff 0xfff99ff1c7fe38ff

def z93 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0x08cf3f8fdc71f801 0x0119e7f1fb8e3f00

def z94 : W := mkw 0x1800b00038000500 0x03001600070000a0 0x1800f000380007c6 0x63001e00070000f8

def z95 : W := mkw 0x0212003141062868 0x204240062820c50d 0xb033c071e00e3ffe 0xf606780e3c01c7ff

def z96 : W := mkw 0x05804e8006d00281 0x00b009d000da0050 0x47c00f8007f00001 0x08f801f000fe0000

def z97 : W := mkw 0x1828a04800000000 0x0305140900000000 0x983cf07e00000006 0xd3079e0fc0000000

def z98 : W := mkw 0x7ffffb7fb80b4572 0x4fffff6ff70168ae 0xfffffffff80fc7ff 0xffffffffff01f8ff

def z99 : W := mkw 0x0000000000000000 0x0000000000000000 0x280c00001801c004 0xa501800003003800

def z100 : W := mkw 0x46d700000364b000 0x88dae000006c9600 0x47c3000007f03801 0x08f8600000fe0700

def z101 : W := mkw 0x186da14c80000000 0x030db42990000000 0x98ffffffc0000007 0xd31ffffff8000000

def z102 : W := mkw 0xfeff0584f77dba08 0x9fdfe0b09eefb741 0x7fff0f81fffff807 0xafffe1f03fffff00

def z103 : W := mkw 0x200014127d8f6ff8 0x640002824fb1edff 0x200000003f8ffff8 0x2400000007f1ffff

def z104 : W := mkw 0x000014024c004e18 0x00000280498009c3 0xa80f3c0fdc01fe3d 0xf501e781fb803fc7

def z105 : W := mkw 0x0000000001042000 0x0000000000208400 0x20000000278e3800 0x2400000004f1c700

def z106 : W := mkw 0x0000b05a08024570 0x4000160b410048ae 0xb030f07e200e07fe 0xf6061e0fc401c0ff

def z107 : W := mkw 0x83575db7cdb6fef8 0x306aebb6f9b6dfdf 0xffffffffffffffff 0xffffffffffffffff

def z108 : W := mkw 0x7effb2803b7db501 0x8fdff650076fb6a0 0x7fff33803ffff807 0xafffe67007ffff00

def z109 : W := mkw 0x7fff4c2177edba88 0xafffe9842efdb751 0x7fff0c01fffff807 0xafffe1803fffff00

def z110 : W := mkw 0x9dc5ff86fef0df99 0x13b8bff0dfde1bf3 0xffcfff8ffff1ffff 0xfff9fff1fffe3fff

def z111 : W := mkw 0x437feb6d80000002 0x086ffd6db0000000 0x803fffffc0000000 0xd007fffff8000000

def z112 : W := mkw 0x3d80fe923edb47f1 0x47b01fd247db68fe 0x7fc0ff803fffc7ff 0x6ff81ff007fff8ff

def z113 : W := mkw 0x3828000030090000 0x0705000006012000 0x383c0000380fc006 0xa70780000701f800

def z114 : W := mkw 0xb86d1586fc39de18 0x170da2b0df873bc3 0xb8ff3f8ffc7ffe3f 0xf71fe7f1ff8fffc7

def z115 : W := mkw 0x7ffffb7fbb6ff572 0xcfffff6ff76dfeae 0xffffffffffffffff 0xffffffffffffffff

def z116 : W := mkw 0x2028004a00094010 0x4405000940012802 0x000c000e0001c000 0x00018001c0003800

def z117 : W := mkw 0x0000001000020060 0x000000020000400c 0xb030c070200e07fe 0xf606180e0401c0ff

def z118 : W := mkw 0x83575da7cdb4fe98 0x306aebb4f9b69fd3 0xefcf3f8fdff1fe3d 0xfdf9e7f1fbfe3fc7

def z119 : W := mkw 0x05804e8006d00281 0x00b009d000da0050 0x57c0cf8027f007c7 0x6af819f004fe00f8

def z120 : W := mkw 0x7fffef7df7efbaea 0xaffffdefbefdf75d 0xffffffffffffffff 0xffffffffffffffff

def z121 : W := mkw 0x01004c3144820ae8 0x202009862890415d 0x8000cc71c00007f8 0x5000198e380000ff

def z122 : W := mkw 0x83125db7cd966ef8 0x30624bb6f9b2cddf 0xf733ffffe78e3fff 0xfee67ffffcf1c7ff

def z123 : W := mkw 0xb86db5defc3bdf78 0x570db6bbdf877bef 0xb8fffffffc7fffff 0xf71fffffff8fffff

def z124 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z125 : W := mkw 0x7fffeb6db2699002 0x8ffffd6db64d3200 0xdfffffffd871c007 0xdbfffffffb0e3800

def z126 : W := mkw 0x800014827ef0df99 0x100002904fde1bf3 0x200000003ff1fff8 0x2400000007fe3fff

def z127 : W := mkw 0x427f016d80000002 0x084fe02db0000000 0x88ff3fffc0000005 0xd11fe7fff8000000

def z128 : W := mkw 0x01004c3145862ae8 0x2020098628b0c55d 0xa000cc71e78e3ff8 0x7400198e3cf1c7ff

def z129 : W := mkw 0x1b3ae86900000000 0x03675d0d20000000 0xdf3ffc7fc0000007 0xdbe7ff8ff8000000

def z130 : W := mkw 0x5fffffedbed00783 0x0bfffffdb7da00f0 0xdffffffffff007c7 0xfbfffffffffe00f8

def z131 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0x57f3cff1c0000003 0x0afe79fe38000000

def z132 : W := mkw 0x05805e803ed00781 0x00b00bd007da00f0 0x47c00f803ff007c1 0x28f801f007fe00f8

def z133 : W := mkw 0x0312482100000000 0x0062490420000000 0xd733cc71c0000007 0xdae6798e38000000

def z134 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0x20c30f81dc71fe39 0x241861f03b8e3fc7

def z135 : W := mkw 0x0045010480209000 0x0008a02090041200 0xa8cf3f8fdc71f805 0xf519e7f1fb8e3f00

def z136 : W := mkw 0x38281012380b4570 0x47050202470168ae 0x383c0000380fc7fe 0xa70780000701f8ff

def z137 : W := mkw 0x1828b05a08024570 0x4305160b410048ae 0x983cf07e000007fe 0xd3079e0fc00000ff

def z138 : W := mkw 0x01004c0004800280 0x0020098000900050 0x47000c0007800001 0x08e0018000f00000

def z139 : W := mkw 0x5ffffffdffd62feb 0x2bffffffbffac5fd 0xfffffffffffe3fff 0xffffffffffffc7ff

def z140 : W := mkw 0x22120000336db000 0x84424000066db600 0x773300003ffff807 0xaee6600007ffff00

def z141 : W := mkw 0x1800a00030000100 0x0300140006000020 0x1000c000200001c2 0x0200180004000038

def z142 : W := mkw 0x2028000000090000 0x0405000000012000 0x203c0000000fc000 0x840780000001f800

def z143 : W := mkw 0x7eff016db36db002 0x8fdfe02db66db600 0xffff007ffffff807 0xbfffe00fffffff00

def z144 : W := mkw 0x004514800c309600 0x0008a290018612c0 0x28cf3f801c71fe05 0xe519e7f0038e3fc0

def z145 : W := mkw 0x8045018480309000 0x1008a03090061200 0x00c0038000700000 0x00180070000e0000

def z146 : W := mkw 0x00000010018620e0 0x200000020030c41c 0x00000000238e01c0 0x000000000471c038

def z147 : W := mkw 0x1da8ea4800000000 0x03b51d4900000000 0xdffcfffe00000007 0xdbff9fffc0000000

def z148 : W := mkw 0x2028b05a080b4570 0x4405160b410168ae 0xa03cf07e000fc7f8 0xd4079e0fc001f8ff

def z149 : W := mkw 0x627f016d812db002 0x8c4fe02db025b600 0xa03f007fc00ff800 0x9407e00ff801ff00

def z150 : W := mkw 0x0480000002400000 0x0090000000480000 0x47c0000007f00001 0x08f8000000fe0000

def z151 : W := mkw 0x5ceda34c80000002 0x0b9db46990000000 0x88cf3f8fc0000005 0xd119e7f1f8000000

def z152 : W := mkw 0x7eba0000334d2000 0x8fd740000669a400 0x5ff000003ffe0007 0x2bfe000007ffc000

def z153 : W := mkw 0x80451586cc104e18 0x1008a2b0d98209c3 0x88cf3f8fc000063d 0xd119e7f1f80000c7

def z154 : W := mkw 0x5fffef7dc5862aea 0x2bfffdefb8b0c55d 0xffffffffe78e3fff 0xfffffffffcf1c7ff

def z155 : W := mkw 0x01004831008200e0 0x202009062010401c 0x0000c070000001c0 0x0000180e00000038

def z156 : W := mkw 0x1f92ee3145862ae8 0x23f25dc628b0c55d 0xfff3fff1e78e3fff 0xfffe7ffe3cf1c7ff

def z157 : W := mkw 0xdfffefedc4309a0a 0x1bfffdfdb8861341 0xdfffffffc4703807 0xdbfffffff88e0700

def z158 : W := mkw 0x23124c3177efbae8 0xa46249862efdf75d 0xf733cc71ffffffff 0xfee6798e3fffffff

def z159 : W := mkw 0x1c80b2803a500501 0x03901650074a00a0 0x08c0338018700000 0x01180670030e0000

def z160 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0x183cf07e380fc1c2 0x03079e0fc701f838

def z161 : W := mkw 0x1d80ee0036c00381 0x03b01dc006d80070 0x5700cc00278007c7 0x6ae0198004f000f8

def z162 : W := mkw 0x03124c2145842a88 0x2062498428b08551 0xd733cc71c7803807 0xdae6798e38f00700

def z163 : W := mkw 0x627f0000012db000 0x8c4fe0000025b600 0x773f0000278ff807 0xaee7e00004f1ff00

def z164 : W := mkw 0x0100482100000000 0x0020090420000000 0x8000cc71c0000000 0x5000198e38000000

def z165 : W := mkw 0x1c8014803e500600 0x0390029007ca00c0 0x5fc03f803ff00607 0x6bf807f007fe00c0

def z166 : W := mkw 0x7eff041077efbae8 0xafdfe0820efdf75d 0x7fff00003fffffff 0xafffe00007ffffff

def z167 : W := mkw 0xa00014927c3bdf78 0x540002924f877bef 0x200000003c7ffff8 0x24000000078fffff

def z168 : W := mkw 0x3fbafefb7fdf6ff9 0x67f75fdf6ffbedff 0xffffffffffffffff 0xffffffffffffffff

def z169 : W := mkw 0x5fffeb6db2400002 0x0bfffd6db6480000 0xdffffffffff00007 0xfbfffffffffe0000

def z170 : W := mkw 0x7cedb04a3a69d510 0xcf9db609474d3aa2 0x08cc300e1871c000 0x01198601c30e3800

def z171 : W := mkw 0x1d80ee8036d00381 0x03b01dd006da0070 0x57c0cf8027f001c3 0x0af819f004fe0038

def z172 : W := mkw 0x5eff000000000000 0x0bdfe00000000000 0x5fff000000000007 0x8bffe00000000000

def z173 : W := mkw 0x0000000000000000 0x0000000000000000 0x30300000200e0006 0xa60600000401c000

def z174 : W := mkw 0x3b3afc7b7d8f6ff8 0x67675f8f6fb1edff 0xff3ffc7fff8fffff 0xffe7ff8ffff1ffff

def z175 : W := mkw 0x47d74b2580000002 0x08fae964b0000000 0xd7f3cff1c0000007 0xdafe79fe38000000

def z176 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xe7330c71c78e3839 0x9ce6618e38f1c707

def z177 : W := mkw 0x627f0031412fb868 0xac4fe0062825f70d 0xa03f0071c00ff838 0x9407e00e3801ff07

def z178 : W := mkw 0x0000100038000500 0x00000200070000a0 0x00000000380007c0 0x20000000070000f8

def z179 : W := mkw 0x3b3a4c31758f2ae8 0x276749862eb1e55d 0xff3fcc71ff8fffff 0xffe7f98e3ff1ffff

def z180 : W := mkw 0x3828a058300b0160 0x4705140b0601602c 0x1030c070200e01c2 0x0206180e0401c038

def z181 : W := mkw 0x0000016d80000002 0x0000002db0000000 0x8000007fc0000000 0x1000000ff8000000

def z182 : W := mkw 0xfced1186ba79d410 0x9f9da230d74f3a82 0x08cc338e1871c000 0x01198671c30e3800

def z183 : W := mkw 0x7a7f0000312db000 0x8f4fe0000625b600 0x383f0000380ff806 0xa707e0000701ff00

def z184 : W := mkw 0x0000010480000000 0x0000002090000000 0x80003f8fc0000000 0x500007f1f8000000

def z185 : W := mkw 0x3828a04830090000 0x0705140906012000 0xb83cf07e380fc006 0xf7079e0fc701f800

def z186 : W := mkw 0x800014824c30de18 0x1000029049861bc3 0xa80c300e1c71fe3c 0xf5018601c38e3fc7

def z187 : W := mkw 0x01004c3144820ae8 0x202009862890415d 0xb030cc71e00e07fe 0xf606198e3c01c0ff

def z188 : W := mkw 0x1d80ffedbed00783 0x03b01ffdb7da00f0 0xdfc0fffffff007c7 0x7bf81ffffffe00f8

def z189 : W := mkw 0x1d80fe807ed00f89 0x03b01fd00fda01f1 0xffc3ff81fff03fff 0xfff87ff03ffe07ff

def z190 : W := mkw 0x83574da5c5b4ba88 0x306ae9b4b8b69751 0x47c30f81c7f03801 0x08f861f038fe0700

def z191 : W := mkw 0x47d74b2580000002 0x08fae964b0000000 0xcfcf3f8fc0000005 0xd9f9e7f1f8000000

def z192 : W := mkw 0x7ffffeda3ffff7f1 0xcfffffdb47fffefe 0xfffffffe3fffffff 0xffffffffc7ffffff

def z193 : W := mkw 0x1d80ea0000000000 0x03b01d4000000000 0x5fc0ff8000000007 0x4bf81ff000000000

def z194 : W := mkw 0x5fffea0000000000 0x0bfffd4000000000 0x5fffff8000000007 0xcbfffff000000000

def z195 : W := mkw 0x03574d35c5862ae8 0x206ae9a6b8b0c55d 0xffffffffe78e3fff 0xfffffffffcf1c7ff

def z196 : W := mkw 0x1b3aec7945862ae8 0x23675d8f28b0c55d 0xff3ffc7fe78e3fff 0xffe7ff8ffcf1c7ff

def z197 : W := mkw 0x1900fc003c800780 0x03201f80079000f0 0x5f00fc003f8007c7 0x6be01f8007f000f8

def z198 : W := mkw 0xdfffffffcdb6fefa 0x3bfffffff9b6dfdf 0xffffffffffffffff 0xffffffffffffffff

def z199 : W := mkw 0x3828b04a38094510 0x47051609470128a2 0x383c300e380fc006 0xa7078601c701f800

def z200 : W := mkw 0x47d74f35c5862aea 0x28fae9e6b8b0c55d 0xf7f3cff1e78e3fff 0xfefe79fe3cf1c7ff

def z201 : W := mkw 0x5fbaea6900000002 0x0bf75d4d20000000 0xdf3cf07e00000006 0xdbe79e0fc0000000

def z202 : W := mkw 0x7ffffe803ffdb781 0x8fffffd007ffb6f0 0x7fffff803fffffc7 0xeffffff007fffff8

def z203 : W := mkw 0x1dc5eb0480000000 0x03b8bd6090000000 0xdfcfff8fc0000007 0xdbf9fff1f8000000

def z204 : W := mkw 0x0580fe800ed00781 0x00b01fd001da00f0 0x47c0ff8007f007c1 0x48f81ff000fe00f8

def z205 : W := mkw 0xdfffffefcc104e1a 0x1bfffffdf98209c3 0xdfffffffc000063f 0xdbfffffff80000c7

def z206 : W := mkw 0x0000108008100400 0x0000021001020080 0x08c0338018700000 0x01180670030e0000

def z207 : W := mkw 0x0000001000020060 0x000000020000400c 0x8000c070000007f8 0x5000180e000000ff

def z208 : W := mkw 0x5fbaea79018620e2 0x2bf75d4f2030c41c 0x5730c070238e01c2 0x0ae6180e0471c038

def z209 : W := mkw 0x0357492580000000 0x006ae924b0000000 0xdfffffffc0000007 0xdbfffffff8000000

def z210 : W := mkw 0x0000b00008000500 0x00001600010000a0 0x0000f000000007c0 0x40001e00000000f8

def z211 : W := mkw 0xfeffb5deff7fff78 0xdfdff6bbdfefffef 0xffffffffffffffff 0xffffffffffffffff

def z212 : W := mkw 0x1dc5fe803ef09781 0x03b8bfd007de12f0 0x7fcfff803ff1ffc7 0xeff9fff007fe3ff8

def z213 : W := mkw 0x0212003101062060 0x204240062020c40c 0x00300070000e0000 0x0006000e0001c000

def z214 : W := mkw 0x0000a05800020160 0x4000140b0000402c 0x0000c070000001c0 0x0000180e00000038

def z215 : W := mkw 0x3ca8b2da3a5b4571 0x4795165b474b68ae 0xb8fcf3fe387fc7fe 0xf71f9e7fc70ff8ff

def z216 : W := mkw 0x0045000000209000 0x0008a00000041200 0x200f00000001f800 0x8401e00000003f00

def z217 : W := mkw 0x01004c0004800280 0x0020098000900050 0x0000cc00000007c0 0x40001980000000f8

def z218 : W := mkw 0x5effa04800000000 0x0bdff40900000000 0xdffff07e00000007 0xdbfffe0fc0000000

def z219 : W := mkw 0xffffffefff7dfe1a 0x9ffffffdffefbfc3 0xfffffffffffffe3f 0xffffffffffffffc7

def z220 : W := mkw 0x804515868c30d610 0x1008a2b0d1861ac2 0x08cc3f8e1c71c605 0x611987f1c38e38c0

def z221 : W := mkw 0x0000000000000000 0x0000000000000000 0x08c000001c700005 0x21180000038e0000

def z222 : W := mkw 0x1d80fa0038000500 0x03b01f40070000a0 0x5fc0ff80380007c7 0x6bf81ff0070000f8

def z223 : W := mkw 0x0000a04800000000 0x0000140900000000 0x8000f07e00000000 0x50001e0fc0000000

def z224 : W := mkw 0x1f92ea3133c621e1 0x23f25d462678c43c 0x5730c070238e01c2 0x0ae6180e0471c038

def z225 : W := mkw 0x0000040004800280 0x0000008000900050 0x00000000278007c0 0x2000000004f000f8

def z226 : W := mkw 0x3828b45a7d8f6ff8 0x6705168b4fb1edff 0xb83cf07e3f8ffffe 0xf7079e0fc7f1ffff

def z227 : W := mkw 0x5dedeb6d80000002 0x0bbdbd6db0000000 0x88ccffffc0000000 0x51199ffff8000000

def z228 : W := mkw 0x3928fc7b7c8b4ff8 0x67251f8f6f9169ff 0xb83cfc7ff80fc7fe 0xf7079f8fff01f8ff

def z229 : W := mkw 0x81455db7ccb2def8 0x3028abb6f9965bdf 0xa8cfffffdc71fffd 0xf519fffffb8e3fff

def z230 : W := mkw 0x1f924c3177c62ae8 0x23f249862ef8c55d 0xfff3cc71fffe3fff 0xfffe798e3fffc7ff

def z231 : W := mkw 0xb86db15ef82bdd78 0x570db62bdf057baf 0xb83ff07ff80ffffe 0xf707fe0fff01ffff

def z232 : W := mkw 0x3da8fed83edb07e1 0x47b51fdb07db60fc 0x5ff0fff03ffe07c7 0x6bfe1ffe07ffc0f8

def z233 : W := mkw 0x7fbaea69334d2002 0x8ff75d4d2669a400 0x5730c070238e0002 0x0ae6180e0471c000

def z234 : W := mkw 0x44c5000002609000 0x8898a000004c1200 0x00c0000000700000 0x00180000000e0000

def z235 : W := mkw 0x7eff0000012db000 0x8fdfe0000025b600 0x7fff0000000ff807 0x8fffe0000001ff00

def z236 : W := mkw 0x5fbafee93ed00783 0x0bf75fdd27da00f0 0x5ff0fff03ff007c7 0x6bfe1ffe07fe00f8

def z237 : W := mkw 0x0212000001042000 0x0042400000208400 0x20330000000e3800 0x840660000001c700

def z238 : W := mkw 0x8145ff86ccb0df99 0x1028bff0d9961bf3 0xa8cfff8fdc71fffd 0xf519fff1fb8e3fff

def z239 : W := mkw 0x7eff000030090000 0x0fdfe00006012000 0x7fff0000380fc007 0xafffe0000701f800

def z240 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0x5733cc71e78e39c3 0x0ae6798e3cf1c738

def z241 : W := mkw 0x1d80ea0032c00181 0x03b01d4006580030 0x5fc0ff80238001c7 0x4bf81ff004700038

def z242 : W := mkw 0x9dc5ff84fef09f89 0x13b8bff09fde13f1 0x5fc3ff81fff03fc7 0x6bf87ff03ffe07f8

def z243 : W := mkw 0x7eff0104b36db000 0x8fdfe020966db600 0xffff3f8ffffff807 0xffffe7f1ffffff00

def z244 : W := mkw 0x437f496d80000002 0x086fe92db0000000 0xd73fcc7fc0000007 0xdae7f98ff8000000

def z245 : W := mkw 0xfced1586fe79de18 0x9f9da2b0dfcf3bc3 0xa8cf3f8fdc71fe3d 0xf519e7f1fb8e3fc7

def z246 : W := mkw 0x5ffffb6db8000502 0x0bffff6db70000a0 0xdffffffff80007c7 0xfbffffffff0000f8

def z247 : W := mkw 0x5fbaea6900000002 0x0bf75d4d20000000 0x5ff0fff000000007 0x4bfe1ffe00000000

def z248 : W := mkw 0x5eff00000364b000 0x8bdfe000006c9600 0x5fff000007f03807 0x8bffe00000fe0700

def z249 : W := mkw 0x8100ffefcc104e1a 0x10201ffdf98209c3 0x8000ffffc0000638 0x50001ffff80000c7

def z250 : W := mkw 0x1c80b2803a500501 0x03901650074a00a0 0x5fc033803ff00007 0x2bf8067007fe0000

def z251 : W := mkw 0x5cedb3ccba500503 0x0b9db679974a00a0 0x08cc338e18700000 0x01198671c30e0000

def z252 : W := mkw 0x7fffff7ffd8f6ffa 0x6fffffefffb1edff 0xffffffffff8fffff 0xfffffffffff1ffff

def z253 : W := mkw 0x83575da7cc30de18 0x106aebb4f9861bc3 0xffffffffdc71fe3f 0xfffffffffb8e3fc7

def z254 : W := mkw 0x7fba483133cf20e0 0xaff749062679e41c 0x5730c070238e01c2 0x0ae6180e0471c038

def z255 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xa033cc71c00e3ff8 0xd406798e3801c7ff

def z256 : W := mkw 0x80000106c0004818 0x10000020d8000903 0x8000000fc0000038 0x10000001f8000007

def z257 : W := mkw 0xdeff1586cc30de18 0x1bdfe2b0d9861bc3 0xffff3f8fdc71fe3f 0xffffe7f1fb8e3fc7

def z258 : W := mkw 0x3928fb7fb80b4572 0x47251f6ff70168ae 0xb83cfffff80fc7fe 0xf7079fffff01f8ff

def z259 : W := mkw 0x07924ea147d42a89 0x20f249d428fa8551 0x47c30f81c7f03801 0x08f861f038fe0700

def z260 : W := mkw 0x627f0000012db000 0x8c4fe0000025b600 0x28ff00001c7ff805 0xa51fe000038fff00

def z261 : W := mkw 0x9cc5b786fe70df19 0x1398b6f0dfce1be3 0xa8cf3f8fdc71fe3d 0xf519e7f1fb8e3fc7

def z262 : W := mkw 0x5dedffccbed00783 0x0bbdbff997da00f0 0x5fccff8e3ff007c7 0x6bf99ff1c7fe00f8

def z263 : W := mkw 0x1c8014803ed00781 0x0390029007da00f0 0x5fc000003ff007c7 0x2bf8000007fe00f8

def z264 : W := mkw 0x7ffffb6fb8094512 0x4fffff6df70128a2 0xdfffffffd801c007 0xdbfffffffb003800

def z265 : W := mkw 0x46d700000364b000 0x88dae000006c9600 0x77f3000027fe3807 0xaefe600004ffc700

def z266 : W := mkw 0x800014924db6fef8 0x3000029249b6dfdf 0x200000003ffffff8 0x2400000007ffffff

def z267 : W := mkw 0x7effa058336fb160 0xcfdff40b066df62c 0x7fffc0703ffff9c7 0xaffff80e07ffff38

def z268 : W := mkw 0x5eff010480000000 0x0bdfe02090000000 0xdfff3f8fc0000007 0xdbffe7f1f8000000

def z269 : W := mkw 0x0212043145862ae8 0x2042408628b0c55d 0xa0330071e78e3ff8 0xb406600e3cf1c7ff

def z270 : W := mkw 0x7eba0000334d2000 0x8fd740000669a400 0x7f3c00003b8fc006 0xafe780000771f800

def z271 : W := mkw 0x5dedeb4c80000002 0x0bbdbd6990000000 0x5fccff8e00000007 0x4bf99ff1c0000000

def z272 : W := mkw 0x47d74fa586d00283 0x08fae9f4b0da0050 0x47c30f81c7f00001 0x08f861f038fe0000

def z273 : W := mkw 0x386db15eb80b4570 0x470db62bd70168ae 0xb8fffffff80fc7ff 0xf71fffffff01f8ff

def z274 : W := mkw 0x437f4d7dc5862aea 0x286fe9afb8b0c55d 0xf73fcc7fe78e3fff 0xfee7f98ffcf1c7ff

def z275 : W := mkw 0x3c800000336db000 0x87900000066db600 0x7fc000003ffff807 0x2ff8000007ffff00

def z276 : W := mkw 0x1900fe803c900781 0x03201fd0079200f0 0x1800ff80380007c6 0x63001ff0070000f8

def z277 : W := mkw 0xfeff1186bb7df410 0x9fdfe230d76fbe82 0x7fff338e3ffff807 0xafffe671c7ffff00

def z278 : W := mkw 0x1d80eb6d80000002 0x03b01d6db0000000 0xdfc0ffffc0000007 0x5bf81ffff8000000

def z279 : W := mkw 0x1928eb6d80000002 0x03251d6db0000000 0x983cffffc0000006 0xd3079ffff8000000

def z280 : W := mkw 0x1f92feb17fd62fe9 0x23f25fd62ffac5fd 0xfff3fff1fffe3fff 0xfffe7ffe3fffc7ff

def z281 : W := mkw 0x0000040044000a08 0x0000008008800141 0x00030c01c4003801 0x0000618038800700

def z282 : W := mkw 0x1828a04800000000 0x0305140900000000 0x080c300e00000000 0x01018601c0000000

def z283 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x08c0ff80187007c0 0x41181ff0030e00f8

def z284 : W := mkw 0x1800a00000000000 0x0300140000000000 0x1800f00000000006 0x43001e0000000000

def z285 : W := mkw 0x000014800c100600 0x00000290018200c0 0x000000001c700600 0x20000000038e00c0

def z286 : W := mkw 0x0100fe800c900781 0x00201fd0019200f0 0x08c0ff801c7007c5 0x61181ff0038e00f8

def z287 : W := mkw 0x5ffffb7f88024572 0x4bffff6ff10048ae 0xdfffffffc00007ff 0xdbfffffff80000ff

def z288 : W := mkw 0x5fffeb6d8364b002 0x8bfffd6db06c9600 0xdfffffffc7f03807 0xdbfffffff8fe0700

def z289 : W := mkw 0x0045010480000000 0x0008a02090000000 0x08cc338e00000000 0x01198671c0000000

def z290 : W := mkw 0x7eba0000334d2000 0x8fd740000669a400 0x77330000278e3807 0xaee6600004f1c700

def z291 : W := mkw 0x3da8ea5832cb01e1 0x47b51d4b0659603c 0x5730c070238e01c2 0x0ae6180e0471c038

def z292 : W := mkw 0x004515848c100600 0x0008a2b0918200c0 0x88cf3f8fdc700605 0xf119e7f1fb8e00c0

def z293 : W := mkw 0x5fbaea6932c00183 0x0bf75d4d26580030 0x5730c070238001c2 0x0ae6180e04700038

def z294 : W := mkw 0x0312feb14d962fe9 0x20625fd629b2c5fd 0xf733fff1e78e3fff 0xfee67ffe3cf1c7ff

def z295 : W := mkw 0x83574db5c5b6bae8 0x306ae9b6b8b6d75d 0xf7f3cff1e7fe3fff 0xfefe79fe3cffc7ff

def z296 : W := mkw 0x7fff4821336db000 0x8fffe904266db600 0xffffcc71fffff807 0xfffff98e3fffff00

def z297 : W := mkw 0x7cedb2803a799501 0x8f9db650074f32a0 0x08cc33801871c000 0x01198670030e3800

def z298 : W := mkw 0x0000101208024570 0x40000202410048ae 0x00000000000007f8 0x00000000000000ff

def z299 : W := mkw 0x386d000030299000 0x070da00006053200 0x38ff00003c7ff807 0xa71fe000078fff00

def z300 : W := mkw 0x7cedb35eb80b4572 0x4f9db66bd70168ae 0xb8fcf3fe380fc7fe 0xf71f9e7fc701f8ff

def z301 : W := mkw 0x1800000030000000 0x0300000006000000 0x1800000038000006 0x2300000007000000

def z302 : W := mkw 0x0045000000209000 0x0008a00000041200 0x08cc00001871c000 0x01198000030e3800

def z303 : W := mkw 0x05804a0000000000 0x00b0094000000000 0x47c00f8000000001 0x08f801f000000000

def z304 : W := mkw 0x623a0000010d2000 0x8c4740000021a400 0x00300000000e0000 0x000600000001c000

def z305 : W := mkw 0x03124831018620e0 0x206249062030c41c 0x7733c070278e39c7 0xaee6780e04f1c738

def z306 : W := mkw 0x0312ef7dc5862aea 0x20625defb8b0c55d 0xf733ffffe78e3fff 0xfee67ffffcf1c7ff

def z307 : W := mkw 0x0000000000000000 0x0000000000000000 0x08c03f8000000005 0x411807f000000000

def z308 : W := mkw 0x800000024020d818 0x1000000048041b03 0x200000000001f838 0x0400000000003f07

def z309 : W := mkw 0x47d7eb6d80000002 0x08fafd6db0000000 0xc7c3ffffc0000001 0x58f87ffff8000000

def z310 : W := mkw 0x5eba000000000000 0x0bd7400000000000 0x5730000000000002 0x0ae6000000000000

def z311 : W := mkw 0x386db05a382bd570 0x470db60b47057aae 0xb8fff07e3c7fffff 0xf71ffe0fc78fffff

def z312 : W := mkw 0x0000001000020060 0x000000020000400c 0xa0300070000e0038 0x9406000e0001c007

def z313 : W := mkw 0x1c80000032400000 0x0390000006480000 0x08c0000018700000 0x01180000030e0000

def z314 : W := mkw 0x0312482101042000 0x0062490420208400 0xf733cc71e78e3807 0xfee6798e3cf1c700

def z315 : W := mkw 0x3828b45a7c0b4f78 0x4705168b4f8169ef 0xb83ffc7ffc0fffff 0xf707ff8fff81ffff

def z316 : W := mkw 0x627f0000012db000 0x8c4fe0000025b600 0x203f0000000ff800 0x8407e0000001ff00

def z317 : W := mkw 0x000014803ed00781 0x0000029007da00f0 0x08c03f803ff007c5 0x611807f007fe00f8

def z318 : W := mkw 0x0312fc7b4d866ff8 0x60625f8f69b0cdff 0xf733fc7fe78e3fff 0xfee67f8ffcf1c7ff

def z319 : W := mkw 0x804511868830d410 0x1008a230d1061a82 0x88cf3f8fd871c005 0xd119e7f1fb0e3800

def z320 : W := mkw 0x427f000000000000 0x084fe00000000000 0x003f000000000000 0x8007e00000000000

def z321 : W := mkw 0x1c80a20000000000 0x0390144000000000 0x08c0338000000000 0x0118067000000000

def z322 : W := mkw 0x3b3ae879318f21e0 0x67675d0f2631e43c 0x5730c070238e01c2 0x0ae6180e0471c038

def z323 : W := mkw 0x200014803ffdb781 0x8400029007ffb6f0 0x200000003fffffc0 0x2400000007fffff8

def z324 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0x67030c01e78e3ff9 0x2ce061803cf1c7ff

def z325 : W := mkw 0x3828b04a38094510 0x47051609470128a2 0x180cf00e3801c7c6 0x63019e01c70038f8

def z326 : W := mkw 0x7fff4e8037fdb281 0x8fffe9d006ffb650 0x7fff0f803ffff807 0xafffe1f007ffff00

def z327 : W := mkw 0x0045000000209000 0x0008a00000041200 0x00c3000004703801 0x00186000008e0700

def z328 : W := mkw 0x0100ea6900000002 0x00201d4d20000000 0x0000c07000000000 0x0000180e00000000

def z329 : W := mkw 0x5ffffbedba500503 0x0bffff7db74a00a0 0xdfffffffd8700007 0xdbfffffffb0e0000

def z330 : W := mkw 0x83574d37c5a6faf8 0x306ae9a6f8b4df5f 0xf73fcc7fe78fffff 0xfee7f98ffcf1ffff

def z331 : W := mkw 0x80450584c4309a08 0x1008a0b098861341 0x28cf0f81dc71f805 0xa519e1f03b8e3f00

def z332 : W := mkw 0x80451596cdb6fef8 0x3008a2b2d9b6dfdf 0xa8cf3f8ffffffffd 0xf519e7f1ffffffff

def z333 : W := mkw 0x0000000000000000 0x0000000000000000 0x2003000004003805 0xa400600000800700

def z334 : W := mkw 0x03124c31058622e0 0x2062498620b0c45c 0x5730cc70278e07c7 0x6ae6198e04f1c0f8

def z335 : W := mkw 0x20000000334d2000 0x840000000669a400 0x00000000238e0000 0x000000000471c000

def z336 : W := mkw 0x1800b01038020560 0x03001602070040ac 0xb830f070380e07fe 0xf7061e0e0701c0ff

def z337 : W := mkw 0x7eff0010336fb060 0x8fdfe002066df60c 0xffffc0703fffffff 0xfffff80e07ffffff

def z338 : W := mkw 0x804511868830d410 0x1008a230d1061a82 0x28cf338e1c71f805 0xa519e671c38e3f00

def z339 : W := mkw 0x5fd7ffa5bed00783 0x0bfafff4b7da00f0 0x5fc3ff81fff007c7 0x6bf87ff03ffe00f8

def z340 : W := mkw 0x7fffffedbffdb783 0x8ffffffdb7ffb6f0 0xffffffffffffffc7 0xfffffffffffffff8

def z341 : W := mkw 0x7fbafe803fdd2781 0x8ff75fd007fba4f0 0x5ff0ff803ffe07c7 0x6bfe1ff007ffc0f8

def z342 : W := mkw 0x7a7fb05a392ff570 0xcf4ff60b4725feae 0xb83ff07e380ffffe 0xf707fe0fc701ffff

def z343 : W := mkw 0x3828b04a38094510 0x47051609470128a2 0x983cf07e1801c006 0xd3079e0fc3003800

def z344 : W := mkw 0x05804a0002c00081 0x00b0094000580010 0x4700000003800000 0x08e0000000700000

def z345 : W := mkw 0x3828b00038090500 0x07051600070120a0 0x383cf000380fc7c6 0xe7079e000701f8f8

def z346 : W := mkw 0x7fbafa7b380b4572 0x4ff75f4f670168ae 0xff3cf07e380fc7fe 0xffe79e0fc701f8ff

def z347 : W := mkw 0x5fffeb6d81042002 0x0bfffd6db0208400 0xffffffffe78e3807 0xfffffffffcf1c700

def z348 : W := mkw 0x82570137c126f878 0x304ae026f824df0f 0xa03f007fc00ff838 0x9407e00ff801ff07

def z349 : W := mkw 0x5fd7eb2580000002 0x0bfafd64b0000000 0x5fc3ff81c0000007 0x4bf87ff038000000

def z350 : W := mkw 0x0100ea0000800181 0x00201d4000100030 0x0000c000000001c0 0x0000180000000038

def z351 : W := mkw 0x01004c3144820ae8 0x202009862890415d 0xa003cc71c4003ffd 0xf400798e388007ff

def z352 : W := mkw 0xb828b5defc1b4f78 0x570516bbdf8369ef 0xb83cfffff80fc7fe 0xf7079fffff01f8ff

def z353 : W := mkw 0x0312482100000000 0x0062490420000000 0x47030c01c0000001 0x08e0618038000000

def z354 : W := mkw 0x0100ef7dc4820aea 0x20201defb890415d 0x8000ffffc00007f8 0x50001ffff80000ff

def z355 : W := mkw 0x47d74c2147e4ba88 0xa8fae98428fc9751 0x47c30c01c7f03801 0x08f8618038fe0700

def z356 : W := mkw 0x0000101208024470 0x000002024100488e 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z357 : W := mkw 0x0045010480000000 0x0008a02090000000 0x800f000fc0000000 0x9001e001f8000000

def z358 : W := mkw 0x1d80fa803a500501 0x03b01f50074a00a0 0x5fc0ff8018700007 0x4bf81ff0030e0000

def z359 : W := mkw 0x5ed700003364b000 0x8bdae000066c9600 0x5fc300003ff03807 0x2bf8600007fe0700

def z360 : W := mkw 0x000014800c100600 0x00000290018200c0 0x00003f8000000600 0x400007f0000000c0

def z361 : W := mkw 0x004510020820d410 0x0008a20041041a82 0xa8cf300e1c71fe3d 0xf519e601c38e3fc7

def z362 : W := mkw 0x5fff4c3145862ae8 0x2bffe98628b0c55d 0xffffcc71e78e3fff 0xfffff98e3cf1c7ff

def z363 : W := mkw 0x7fffeb6db0090002 0x0ffffd6db6012000 0xfffffffff80fc007 0xffffffffff01f800

def z364 : W := mkw 0x1828b04a08004410 0x0305160941000882 0xb83cf07e1801c63e 0xf7079e0fc30038c7

def z365 : W := mkw 0x7fffea0033edb181 0x8ffffd40067db630 0x7fffc0003ffff9c7 0xaffff80007ffff38

def z366 : W := mkw 0x2000000030090000 0x0400000006012000 0x20000000380fc000 0x240000000701f800

def z367 : W := mkw 0x5eff000000209000 0x0bdfe00000041200 0x7fff00001c71f807 0xafffe000038e3f00

def z368 : W := mkw 0x20450000336db000 0x8408a000066db600 0x28cf00003ffff805 0xa519e00007ffff00

def z369 : W := mkw 0x5effa36d80000002 0x0bdff46db0000000 0x88ff33ffc0000000 0x911fe67ff8000000

def z370 : W := mkw 0x0000040004000200 0x0000008000800040 0x00000c0004000605 0x60000180008000c0

def z371 : W := mkw 0x2000041077efbae8 0xa40000820efdf75d 0x200000003ffffff8 0x2400000007ffffff

def z372 : W := mkw 0x0000000000000000 0x0000000000000000 0x80030c01c0000005 0xd000618038000000

def z373 : W := mkw 0x80001586cc104e18 0x100002b0d98209c3 0xa0033f8fc4003e3d 0xf40067f1f88007c7

def z374 : W := mkw 0x80450584c4309a08 0x1008a0b098861341 0x88cf3f8fc4703805 0xd119e7f1f88e0700

def z375 : W := mkw 0x47d74b258364b002 0x88fae964b06c9600 0x47c30f81c7f03801 0x08f861f038fe0700

def z376 : W := mkw 0xdcedb3ce8830d412 0x1b9db679d1061a82 0x08cc338e1871c000 0x01198671c30e3800

def z377 : W := mkw 0x3a3ab07b790f6d78 0x6747560f6f21edaf 0xb83ff07ff80ffffe 0xf707fe0fff01ffff

def z378 : W := mkw 0x0212002141042808 0x2042400428208501 0x00030001c0003800 0x0000600038000700

def z379 : W := mkw 0x1f92ee3177c62be9 0x23f25dc62ef8c57d 0xf733cc71e78e3fff 0xfee6798e3cf1c7ff

def z380 : W := mkw 0x0000000032c00181 0x0000000006580030 0x00000000238001c0 0x0000000004700038

def z381 : W := mkw 0x7fffeb6d812db002 0x8ffffd6db025b600 0xffffffffc00ff807 0xdffffffff801ff00

def z382 : W := mkw 0x0000100208004410 0x0000020041000882 0x8000300e00000638 0x50000601c00000c7

def z383 : W := mkw 0x3928fc5a3c8b47f0 0x47251f8b479168fe 0xff3cfc7e3f8fc7ff 0xffe79f8fc7f1f8ff

def z384 : W := mkw 0x0000b04a08004510 0x40001609410008a2 0x0000300e00000000 0x00000601c0000000

def z385 : W := mkw 0x0000005a00024070 0x4000000b4000480e 0x8000007e00000038 0x1000000fc0000007

def z386 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0x80c33f8fc4703e39 0x501867f1f88e07c7

def z387 : W := mkw 0x03125c334d866ef8 0x20624b8669b0cddf 0xff3ffc7fff8fffff 0xffe7ff8ffff1ffff

def z388 : W := mkw 0x5fffeb6d80209002 0x0bfffd6db0041200 0xffffffffdc71f807 0xfffffffffb8e3f00

def z389 : W := mkw 0x1d80fe800c900781 0x03b01fd0019200f0 0x5fc0ff80000007c7 0x4bf81ff0000000f8

def z390 : W := mkw 0x1da8fec83ed00781 0x03b51fd907da00f0 0xdffcfffe3ff007c7 0xfbff9fffc7fe00f8

def z391 : W := mkw 0x5fffef6d84800282 0x0bfffdedb0900050 0xdfffffffe78007c7 0xfbfffffffcf000f8

def z392 : W := mkw 0x0100fc7b4c824ff8 0x60201f8f699049ff 0x8000fc7fc00007f8 0x50001f8ff80000ff

def z393 : W := mkw 0x5fffef7dc4820aea 0x2bfffdefb890415d 0xdfffffffc00007ff 0xdbfffffff80000ff

def z394 : W := mkw 0x7effa048336db000 0x8fdff409066db600 0xfffff07e3ffff807 0xfffffe0fc7ffff00

def z395 : W := mkw 0x000014804c100e08 0x00000290098201c1 0xa8c33f81dc703e3d 0xf51867f03b8e07c7

def z396 : W := mkw 0x7eff14803f7db600 0x8fdfe29007efb6c0 0x7fff3f803ffffe07 0xefffe7f007ffffc0

def z397 : W := mkw 0xbb7ffdfffdbffff8 0x776fffbfffb7ffff 0xffffffffffffffff 0xffffffffffffffff

def z398 : W := mkw 0x7ced000032699000 0x8f9da000064d3200 0x38fc0000387fc006 0xa71f8000070ff800

def z399 : W := mkw 0x0212043145062a68 0x2042408628a0c54d 0xa0330c71c40e3e3d 0xf406618e3881c7c7

def z400 : W := mkw 0x80001586cc104e18 0x100002b0d98209c3 0xa80c3f8fd801c63c 0xf50187f1fb0038c7

def z401 : W := mkw 0x5fbaeb6d80000002 0x0bf75d6db0000000 0xd730ffffc0000002 0x5ae61ffff8000000

def z402 : W := mkw 0x80450584c4309a08 0x1008a0b098861341 0xa0c30f81c4703e3d 0xf41861f0388e07c7

def z403 : W := mkw 0x5effa34c80000002 0x0bdff46990000000 0x5fff338e00000007 0x8bffe671c0000000

def z404 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x5700ff80238007c2 0x4ae01ff0047000f8

def z405 : W := mkw 0x2000000032699000 0x84000000064d3200 0x000000001871c000 0x00000000030e3800

def z406 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0x88cc3f8fd871c638 0x511987f1fb0e38c7

def z407 : W := mkw 0x1c80000000000000 0x0390000000000000 0x5fc0000000000007 0x0bf8000000000000

def z408 : W := mkw 0x800014824c104e18 0x10000290498209c3 0x0000000000000638 0x00000000000000c7

def z409 : W := mkw 0x233a4c7b458f6af8 0x6467498f68b1ed5f 0xf73fcc7fe78fffff 0xfee7f98ffcf1ffff

def z410 : W := mkw 0x03124c2104800280 0x0062498420900050 0xd733cc71e78007c7 0xfae6798e3cf000f8

def z411 : W := mkw 0x3da8fa5a3acb45f1 0x47b51f4b475968be 0xff3cf07e3b8fc7fe 0xffe79e0fc771f8ff

def z412 : W := mkw 0x03574c3145a6bae8 0x206ae98628b4d75d 0xffffcc71ffffffff 0xfffff98e3fffffff

def z413 : W := mkw 0x7ebab05a3b4f6570 0xcfd7560b4769ecae 0xff3cf07e3b8fc7fe 0xffe79e0fc771f8ff

def z414 : W := mkw 0xc7d75fa7cc30de1a 0x18faebf4f9861bc3 0xefcf3f8fdc71fe3d 0xfdf9e7f1fb8e3fc7

def z415 : W := mkw 0x000010803a500501 0x00000210074a00a0 0x0000000018700000 0x00000000030e0000

def z416 : W := mkw 0x38280010300b0060 0x070500020601600c 0xb83cc070380fc7fe 0xf707980e0701f8ff

def z417 : W := mkw 0x8045b5decc32df78 0x5008b6bbd9865bef 0xa8cfffffdc71fffd 0xf519fffffb8e3fff

def z418 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0x7730c070278e3ffa 0x2ee6180e04f1c7ff

def z419 : W := mkw 0x3ca8b05a3a4b4570 0x4795160b474968ae 0xfffcf07e3fffc7ff 0xffff9e0fc7fff8ff

def z420 : W := mkw 0x1c80000032400000 0x0390000006480000 0x5700000023800002 0x0ae0000004700000

def z421 : W := mkw 0x5fffffed8c900783 0x0bfffffdb19200f0 0xdfffffffc00007c7 0xdbfffffff80000f8

def z422 : W := mkw 0x5fbaee7945862aea 0x2bf75dcf28b0c55d 0xf733cc71e78e3fff 0xfee6798e3cf1c7ff

def z423 : W := mkw 0x3da8feca3ed94791 0x47b51fd947db28f2 0x5fccff8e3ff1c7c7 0x6bf99ff1c7fe38f8

def z424 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0x28cc338e1c71fe38 0x25198671c38e3fc7

def z425 : W := mkw 0x3828a05a000b4070 0x4705140b4001680e 0xb83cf07e000fc03e 0xd7079e0fc001f807

def z426 : W := mkw 0x8000048044309a08 0x1000009008861341 0x0000000004703800 0x00000000008e0700

def z427 : W := mkw 0x7fff4b25b36db002 0x8fffe964b66db600 0x7fff0f81fffff807 0xafffe1f03fffff00

def z428 : W := mkw 0x0100feda0c9247f1 0x40201fdb419248fe 0x8000fffe000007f8 0x50001fffc00000ff

def z429 : W := mkw 0x03124c2145842a88 0x2062498428b08551 0xe7030c01c7803e3d 0xfce0618038f007c7

def z430 : W := mkw 0x3800b012380b4570 0x47001602470168ae 0x3800f000380fc7fe 0x67001e000701f8ff

def z431 : W := mkw 0x0000003140020868 0x200000062800410d 0x80000071c0000038 0x1000000e38000007

def z432 : W := mkw 0x7effb0003b6db500 0x8fdff600076db6a0 0x7ffff0003fffffc7 0xeffffe0007fffff8

def z433 : W := mkw 0x7cedb34eb8094512 0x4f9db669d70128a2 0x08cc338e1801c000 0x01198671c3003800

def z434 : W := mkw 0x23125c337d8f6ff8 0x64624b866fb1edff 0xf733cc71ff8fffff 0xfee6798e3ff1ffff

def z435 : W := mkw 0x3b3af87b398f65f0 0x67675f0f6731ecbe 0xff3cf07e3b8fc7fe 0xffe79e0fc771f8ff

def z436 : W := mkw 0x5fffeb7d818620e2 0x2bfffd6fb030c41c 0xdfffffffe38e01c7 0xdbfffffffc71c038

def z437 : W := mkw 0x7fffea69336db002 0x8ffffd4d266db600 0x7fffc0703ffff807 0xaffff80e07ffff00

def z438 : W := mkw 0x7fff4c0037edb280 0x8fffe98006fdb650 0x7fffcc003fffffc7 0xeffff98007fffff8

def z439 : W := mkw 0x01004c2144800a88 0x2020098428900151 0x00000c01c0000000 0x0000018038000000

def z440 : W := mkw 0x3828a05a300b4170 0x4705140b4601682e 0xb03cc07e200fc1fa 0x9607980fc401f83f

def z441 : W := mkw 0x986db5cecc30de18 0x130db6b9d9861bc3 0xb8ffffffdc71fe3f 0xf71ffffffb8e3fc7

def z442 : W := mkw 0x3928feda3c9b47f1 0x47251fdb479368fe 0xb83cfffe380fc7fe 0xf7079fffc701f8ff

def z443 : W := mkw 0x1f92feb13fd627e1 0x23f25fd627fac4fc 0x5ff0fff03ffe07c7 0x6bfe1ffe07ffc0f8

def z444 : W := mkw 0x5fffeb6db2c00183 0x0bfffd6db6580030 0xdfffffffe38001c7 0xdbfffffffc700038

def z445 : W := mkw 0x4692000003442000 0x88d2400000688400 0x4700000003800000 0x08e0000000700000

def z446 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x5700c0003ff007c2 0x2ae0180007fe00f8

def z447 : W := mkw 0x7effb04a3b6df510 0xcfdff609476dbea2 0x7fff300e3ffff807 0xafffe601c7ffff00

def z448 : W := mkw 0x0312482100000000 0x0062490420000000 0x5730c07000000002 0x0ae6180e00000000

def z449 : W := mkw 0x80451584cc309e08 0x1008a2b0998613c1 0x08c33f81dc703e05 0x611867f03b8e07c0

def z450 : W := mkw 0x5fd7fe803ff4b781 0x8bfaffd007fe96f0 0x5fc3ff803ff03fc7 0x6bf87ff007fe07f8

def z451 : W := mkw 0x0000040044000a08 0x0000008008800141 0x2000000004003e38 0x24000000008007c7

def z452 : W := mkw 0x03125cb17fd62fe9 0x20624b962ffac5fd 0xf733cc71fffe3fff 0xfee6798e3fffc7ff

def z453 : W := mkw 0x1828a04800000000 0x0305140900000000 0x1030c07000000002 0x0206180e00000000

def z454 : W := mkw 0x0000000040000808 0x0000000008000101 0xa0030001c0003838 0x9400600038000707

def z455 : W := mkw 0x4257012580000002 0x084ae024b0000000 0x00030001c0000000 0x0000600038000000

def z456 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xa83c307e180fc038 0x9507860fc301f807

def z457 : W := mkw 0x7fff483133efb0e0 0xafffe906267df61c 0x7fffc0703ffff9c7 0xaffff80e07ffff38

def z458 : W := mkw 0x85c55f86cef0de99 0x10b8abf0d9de1bd3 0xefcf3f8fdff1fe3d 0xfdf9e7f1fbfe3fc7

def z459 : W := mkw 0x00450504c4000a08 0x0008a0a098800141 0xa8cf3f8fc4003e3d 0xf519e7f1f88007c7

def z460 : W := mkw 0x5fffefed86d00283 0x0bfffdfdb0da0050 0xdfffffffc7f00007 0xdbfffffff8fe0000

def z461 : W := mkw 0x1d80fa803ad00581 0x03b01f50075a00b0 0x5fc0f3803bf001c2 0x0bf81e70077e0038

def z462 : W := mkw 0x0000048006d00281 0x0000009000da0050 0x0000000007f00000 0x0000000000fe0000

def z463 : W := mkw 0x01004b2580000002 0x00200964b0000000 0x00000f81c0000000 0x000001f038000000

def z464 : W := mkw 0x7ced000032699000 0x8f9da000064d3200 0x5fcc00003ff1c007 0x2bf9800007fe3800

def z465 : W := mkw 0x5fffef6dc5842a8a 0x2bfffdedb8b08551 0xdfffffffc7803807 0xdbfffffff8f00700

def z466 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0x5ffcf3fe00000002 0x0bff9e7fc0000000

def z467 : W := mkw 0x0000000000000000 0x0000000000000000 0x9030c07000000006 0xd206180e00000000

def z468 : W := mkw 0x9845b586fc30df18 0x1308b6b0df861be3 0xb8cfff8ffc71ffff 0xf719fff1ff8e3fff

def z469 : W := mkw 0x3ca8b2ca3a594511 0x47951659474b28a2 0x08cc338e1871c000 0x01198671c30e3800

def z470 : W := mkw 0x1d80ea0032c00181 0x03b01d4006580030 0x5fc0c0003ff001c7 0x2bf8180007fe0038

def z471 : W := mkw 0x5fffea6900000002 0x0bfffd4d20000000 0x5fffc07000000007 0x8bfff80e00000000

def z472 : W := mkw 0x0045040044209a08 0x0008a08008841341 0xa8cf0c01dc71fe3d 0xf519e1803b8e3fc7

def z473 : W := mkw 0x0000b28008100501 0x00001650010200a0 0x0000338000000000 0x0000067000000000

def z474 : W := mkw 0xc7d74fa5c4309a0a 0x18fae9f4b8861341 0x47c30f81c4703801 0x08f861f0388e0700

def z475 : W := mkw 0x3828a058300b0160 0x4705140b0601602c 0xb030c070200e07fe 0xf606180e0401c0ff

def z476 : W := mkw 0x3828100238094410 0x0705020047012882 0xb83c300e380fc63e 0xf7078601c701f8c7

def z477 : W := mkw 0x0000041044820ae8 0x200000820890415d 0x00000000000007f8 0x00000000000000ff

def z478 : W := mkw 0x01004e8004900281 0x002009d000920050 0x00000f8000000000 0x000001f000000000

def z479 : W := mkw 0x03124c2145842a88 0x2062498428b08551 0x5703cc01e7803fc7 0x6ae079803cf007f8

def z480 : W := mkw 0x0028004800000000 0x0005000900000000 0x803c007e00000000 0x9007800fc0000000

def z481 : W := mkw 0x637f4c3145afbae8 0xac6fe98628b5f75d 0xf73fcc71e78fffff 0xfee7f98e3cf1ffff

def z482 : W := mkw 0xfeff14827f7dfe18 0x9fdfe2904fefbfc3 0x7fff00003ffffe3f 0xafffe00007ffffc7

def z483 : W := mkw 0x0100feb14c920fe9 0x20201fd6299241fd 0x8000fff1c00007f8 0x50001ffe380000ff

def z484 : W := mkw 0x1f92fea13ed00781 0x03f25fd427da00f0 0xdff3fff1fff007c7 0xfbfe7ffe3ffe00f8

def z485 : W := mkw 0x0000040044000a08 0x0000008008800141 0x80000c01c0000638 0x50000180380000c7

def z486 : W := mkw 0x9dc5ff86cc30de18 0x13b8bff0d9861bc3 0xffcfff8fdc71fe3f 0xfff9fff1fb8e3fc7

def z487 : W := mkw 0x7fba4c3177cf2ae8 0xaff749862ef9e55d 0xf733cc71e78e3fff 0xfee6798e3cf1c7ff

def z488 : W := mkw 0x1f92fea17fd42f89 0x23f25fd42ffa85f1 0x5fc3ff81fff03fc7 0x6bf87ff03ffe07f8

def z489 : W := mkw 0x0100ffed8c900783 0x00201ffdb19200f0 0x8000ffffc00007c0 0x50001ffff80000f8

def z490 : W := mkw 0x2028005a000b4070 0x4405000b4001680e 0xb03cc07e200fc7fe 0xf607980fc401f8ff

def z491 : W := mkw 0xdfffffeffef0df9b 0x1bfffffdffde1bf3 0xfffffffffff1ffff 0xfffffffffffe3fff

def z492 : W := mkw 0x44c5030480000002 0x0898a06090000000 0x00c0038000000000 0x0018007000000000

def z493 : W := mkw 0x38280000336db000 0x87050000066db600 0x383c00003ffff806 0xa707800007ffff00

def z494 : W := mkw 0x3828000030090000 0x0705000006012000 0x10300000200e0002 0x020600000401c000

def z495 : W := mkw 0x5ffffb6f88004412 0x0bffff6df1000882 0xffffffffd801c63f 0xfffffffffb0038c7

def z496 : W := mkw 0x3a3a0000310d2000 0x074740000621a400 0x7f3f00003f8ff807 0xafe7e00007f1ff00

def z497 : W := mkw 0x1800b05a38024570 0x4300160b470048ae 0x9800f07e380007fe 0x73001e0fc70000ff

def z498 : W := mkw 0x0100ea0000000000 0x00201d4000000000 0x0000ff8000000000 0x40001ff000000000

def z499 : W := mkw 0x01005c800c900680 0x00200b90019200d0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z500 : W := mkw 0x200010123b6ff570 0xc4000202476dfeae 0x200000003ffffff8 0x2400000007ffffff

def z501 : W := mkw 0x627f017f800b4072 0x4c4fe02ff001680e 0xa03f007fc00fc038 0x9407e00ff801f807

def z502 : W := mkw 0x46d700000364b000 0x88dae000006c9600 0x6fcf00001ff1f805 0xadf9e00003fe3f00

def z503 : W := mkw 0x80451186c830dc18 0x1008a230d9061b83 0xa8cf338fd871f838 0x9519e671fb0e3f07

def z504 : W := mkw 0x3b3af87b380b4570 0x47675f0f670168ae 0xff3ffc7ff80fc7ff 0xffe7ff8fff01f8ff

def z505 : W := mkw 0x1f92fe803fd42781 0x03f25fd007fa84f0 0x7ff3ff803ffe3fc7 0xeffe7ff007ffc7f8

def z506 : W := mkw 0x5fff482100000000 0x0bffe90420000000 0xdfffcc71c0000007 0xdbfff98e38000000

def z507 : W := mkw 0x2028105a080b4470 0x4405020b4101688e 0xa83c307e180fc63c 0xf507860fc301f8c7

def z508 : W := mkw 0x7fffeb7db00b0162 0x4ffffd6fb601602c 0xdfffffffe00e01c7 0xdbfffffffc01c038

def z509 : W := mkw 0x03124831018620e0 0x206249062030c41c 0xd733cc71e38e01c7 0xdae6798e3c71c038

def z510 : W := mkw 0xa06d015ec02bd878 0x540da02bd8057b0f 0xa03f007fc00ff838 0x9407e00ff801ff07

def z511 : W := mkw 0x0000041045862ae8 0x2000008208b0c55d 0xa0030c01e78e3ffd 0xf40061803cf1c7ff

def z512 : W := mkw 0x0312eb6d80000002 0x00625d6db0000000 0xd733ffffc0000007 0xdae67ffff8000000

def z513 : W := mkw 0x1c80b6803e500701 0x039016d007ca00e0 0x08c03f801c700605 0x611807f0038e00c0

def z514 : W := mkw 0xe27f0106c12df818 0x9c4fe020d825bf03 0xa03f000fc00ff838 0x9407e001f801ff07

def z515 : W := mkw 0x1828b04838000500 0x03051609070000a0 0x983cf07e380007c6 0xf3079e0fc70000f8

def z516 : W := mkw 0x3d80fe803ffdb781 0x87b01fd007ffb6f0 0x7fc0ff803fffffc7 0x6ff81ff007fffff8

def z517 : W := mkw 0xa0451586ff7dfe18 0x9408a2b0dfefbfc3 0xa8cf3f8ffffffe3d 0xf519e7f1ffffffc7

def z518 : W := mkw 0x0100480000000000 0x0020090000000000 0x5700cc0000000007 0x4ae0198000000000

def z519 : W := mkw 0x85c54f84c6f09a89 0x10b8a9f098de1351 0x47c30f81c7f03801 0x08f861f038fe0700

def z520 : W := mkw 0x0212001001062060 0x004240020020c40c 0xf733c070278e3fff 0xfee6780e04f1c7ff

def z521 : W := mkw 0x3b3aec79758f2be8 0x67675d8f2eb1e57d 0xf733cc71e78e3fff 0xfee6798e3cf1c7ff

def z522 : W := mkw 0x20001012380b4570 0x44000202470168ae 0xb030c070380fc7fe 0xf606180e0701f8ff

def z523 : W := mkw 0x1d80fe800c100600 0x03b01fd0018200c0 0x5fc0ff801c700607 0x6bf81ff0038e00c0

def z524 : W := mkw 0x1e92000033442000 0x03d2400006688400 0x7ff300003ffe3807 0xaffe600007ffc700

def z525 : W := mkw 0x82571586cd34fe18 0x104ae2b0d9a69fc3 0xffff3f8ffffffe3f 0xffffe7f1ffffffc7

def z526 : W := mkw 0x7eff005a336ff070 0xcfdfe00b466dfe0e 0xffff007e3ffff83f 0xbfffe00fc7ffff07

def z527 : W := mkw 0x20280058000b0060 0x4405000b0001600c 0x00300070000e0000 0x0006000e0001c000

def z528 : W := mkw 0x0000000032400000 0x0000000006480000 0x000000003ff00000 0x2000000007fe0000

def z529 : W := mkw 0x03124c0005842280 0x0062498000b08450 0x7733cc00278e3fc7 0xeee6798004f1c7f8

def z530 : W := mkw 0x66d70000336db000 0x8cdae000066db600 0x67c300003ffff801 0x2cf8600007ffff00

def z531 : W := mkw 0x7eff10123b6ff570 0xcfdfe202476dfeae 0x7fff00003fffffff 0xafffe00007ffffff

def z532 : W := mkw 0x0000000000000000 0x0000000000000000 0x5700000027800007 0x2ae0000004f00000

def z533 : W := mkw 0x0000100008000400 0x0000020001000080 0x0800300018000604 0x61000600030000c0

def z534 : W := mkw 0x0000001000020060 0x000000020000400c 0x1030c070200e01c2 0x0206180e0401c038

def z535 : W := mkw 0x200014923edb47f1 0x4400029247db68fe 0x200000003fffc7f8 0x2400000007fff8ff

def z536 : W := mkw 0x423a006900000002 0x0847400d20000000 0x0030007000000000 0x0006000e00000000

def z537 : W := mkw 0x1d80feda3ed247f1 0x43b01fdb47da48fe 0xdfc0fffe3ff007ff 0x7bf81fffc7fe00ff

def z538 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0x3030c070380fc7fa 0x2606180e0701f8ff

def z539 : W := mkw 0xc27f15efcc30de1a 0x184fe2bdf9861bc3 0xa8ff3fffdc71fe3d 0xf51fe7fffb8e3fc7

def z540 : W := mkw 0x0000000000000000 0x0000000000000000 0xa00000000000063c 0xf4000000000000c7

def z541 : W := mkw 0x80451106c820dc18 0x1008a220d9041b83 0xa80f300fd801fe3c 0xf501e601fb003fc7

def z542 : W := mkw 0x01004c3144820ae8 0x202009862890415d 0xd700cc71e78007ff 0x7ae0198e3cf000ff

def z543 : W := mkw 0x7ebaa058334f2160 0xcfd7540b0669e42c 0x5730c070238e01c2 0x0ae6180e0471c038

def z544 : W := mkw 0x2000b05a380b4570 0x4400160b470168ae 0xa000f07e380fc7f8 0x74001e0fc701f8ff

def z545 : W := mkw 0x5fffeb7d80020062 0x0bfffd6fb000400c 0xffffffffe00e07ff 0xfffffffffc01c0ff

def z546 : W := mkw 0x804501068020d010 0x1008a020d0041a02 0x000c000e0001c000 0x00018001c0003800

def z547 : W := mkw 0x800010820830d410 0x1000021041061a82 0x000000001871c000 0x00000000030e3800

def z548 : W := mkw 0xb86db1ceb839d510 0x570db639d7073aa2 0x08cc338e1871c000 0x01198671c30e3800

def z549 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x4fc03f801ff00001 0x09f807f003fe0000

def z550 : W := mkw 0x3da8fa5a380b4570 0x47b51f4b470168ae 0xfffcfffe380fc7ff 0xffff9fffc701f8ff

def z551 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0xa00f000fdc71fe38 0xb401e001fb8e3fc7

def z552 : W := mkw 0x406d014c80000002 0x080da02990000000 0x000c000e00000000 0x00018001c0000000

def z553 : W := mkw 0x0000001041062868 0x200000020820c50d 0x20000000000e3838 0x040000000001c707

def z554 : W := mkw 0x7ffffeb17fffbfe9 0xafffffd62ffff7fd 0xfffffff1ffffffff 0xfffffffe3fffffff

def z555 : W := mkw 0x1d80fe903ed207e1 0x03b01fd207da40fc 0xfff0fff03ffe07ff 0xfffe1ffe07ffc0ff

def z556 : W := mkw 0x47d74e8007f4b281 0x88fae9d000fe9650 0x47c30f8007f03801 0x08f861f000fe0700

def z557 : W := mkw 0x3828000030090000 0x0705000006012000 0x080c00001801c000 0x0101800003003800

def z558 : W := mkw 0x0212003141062868 0x204240062820c50d 0xf7330071e78e383f 0xbee6600e3cf1c707

def z559 : W := mkw 0x000014907fd62fe9 0x200002920ffac5fd 0x200000003ffe3ff8 0x2400000007ffc7ff

def z560 : W := mkw 0x1d80ea0032400000 0x03b01d4006480000 0x5fc0ff803ff00007 0x6bf81ff007fe0000

def z561 : W := mkw 0x223a007b410f6878 0x6447400f6821ed0f 0xa03f007fc00ff838 0x9407e00ff801ff07

def z562 : W := mkw 0x7ced0000336db000 0x8f9da000066db600 0x28cc00003ffff800 0x2519800007ffff00

def z563 : W := mkw 0xfeff0106f36df818 0x9fdfe020de6dbf03 0xffff000ffffff83f 0xbfffe001ffffff07

def z564 : W := mkw 0x0100480000800080 0x0020090000100010 0x5700c000238001c2 0x0ae0180004700038

def z565 : W := mkw 0x03124c2145842a88 0x2062498428b08551 0x77330c01e78e3807 0xaee661803cf1c700

def z566 : W := mkw 0x3828b4da3edb47f1 0x4705169b47db68fe 0xb83cf07e3fffc7fe 0xf7079e0fc7fff8ff

def z567 : W := mkw 0x1d804c0036c00280 0x03b0098006d80050 0x5fc0cc003ff007c7 0x6bf8198007fe00f8

def z568 : W := mkw 0x5fffef6dc4000a0a 0x0bfffdedb8800141 0xffffffffc4003e3f 0xfffffffff88007c7

def z569 : W := mkw 0x5fbaea6900000002 0x0bf75d4d20000000 0xd733cc71c0000007 0xdae6798e38000000

def z570 : W := mkw 0x7eff000032699000 0x8fdfe000064d3200 0x5fff00001871c007 0x8bffe000030e3800

def z571 : W := mkw 0x9d80fe827ef0df99 0x13b01fd04fde1bf3 0x7fc0ff803ff1ffff 0x6ff81ff007fe3fff

def z572 : W := mkw 0x7dedfe803ef99781 0x8fbdbfd007df32f0 0x5fccff803ff1c7c7 0x6bf99ff007fe38f8

def z573 : W := mkw 0x0100fe803ed00781 0x00201fd007da00f0 0x0000ff803ff007c0 0x60001ff007fe00f8

def z574 : W := mkw 0x0100fe800c900781 0x00201fd0019200f0 0x5700ff80278007c7 0x6ae01ff004f000f8

def z575 : W := mkw 0x000014820c104610 0x00000290418208c2 0xa8cc3f8e1c71c63d 0xf51987f1c38e38c7

def z576 : W := mkw 0x1d80ee0004800280 0x03b01dc000900050 0x5fc0ff80278007c7 0x6bf81ff004f000f8

def z577 : W := mkw 0x7fffeb7f800b4072 0x4ffffd6ff001680e 0xffffffffc00fc03f 0xdffffffff801f807

def z578 : W := mkw 0x01004c10048202e0 0x002009820090405c 0xf730cc70278e07ff 0xfee6198e04f1c0ff

def z579 : W := mkw 0x0000100208004410 0x0000020041000882 0x200000001801c638 0x24000000030038c7

def z580 : W := mkw 0x606d000000299000 0x8c0da00000053200 0x000c00000001c000 0x0001800000003800

def z581 : W := mkw 0x1c80b0003a400500 0x03901600074800a0 0x5fc0f0003ff007c7 0x6bf81e0007fe00f8

def z582 : W := mkw 0x03124831418628e8 0x206249062830c51d 0xf733c071e38e39fa 0x9ee6780e3c71c73f

def z583 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x773f0000238ff802 0x8ee7e0000471ff00

def z584 : W := mkw 0x20001012380b4570 0x44000202470168ae 0xa80c300e380fc7fc 0xf5018601c701f8ff

def z585 : W := mkw 0xdcedb7cecc30de1a 0x1b9db6f9d9861bc3 0xa8cf3f8fdc71fe3d 0xf519e7f1fb8e3fc7

def z586 : W := mkw 0x5eff000032400000 0x0bdfe00006480000 0x5fff00003ff00007 0xabffe00007fe0000

def z587 : W := mkw 0x0045110688004410 0x0008a220d1000882 0xa8cf3f8fd801c63d 0xf519e7f1fb0038c7

def z588 : W := mkw 0x3828b04a38094510 0x47051609470128a2 0xa80c300e1801c63c 0xf5018601c30038c7

def z589 : W := mkw 0x5a7fa16d80000002 0x0b4ff42db0000000 0x983ff07fc0000006 0xd307fe0ff8000000

def z590 : W := mkw 0x80001586cc30de18 0x100002b0d9861bc3 0xa0003f8fdc71fe38 0x740007f1fb8e3fc7

def z591 : W := mkw 0x47d74f25c5842a8a 0x28fae9e4b8b08551 0x47c30f81c7803801 0x08f861f038f00700

def z592 : W := mkw 0x80001586cc104e18 0x100002b0d98209c3 0x88c03f8fdc70063d 0x711807f1fb8e00c7

def z593 : W := mkw 0x0000001000020060 0x000000020000400c 0x20000000200e07f8 0x240000000401c0ff

def z594 : W := mkw 0x804511868830d410 0x1008a230d1061a82 0xa8cc338e1871c63c 0xf5198671c30e38c7

def z595 : W := mkw 0x7fffffffbedb47f3 0x4ffffffff7db68fe 0xffffffffffffc7ff 0xfffffffffffff8ff

def z596 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0x280c300e380fc7f8 0x25018601c701f8ff

def z597 : W := mkw 0x80451586fef0df99 0x1008a2b0dfde1bf3 0xa8cf3f8ffff1fffd 0xf519e7f1fffe3fff

def z598 : W := mkw 0x0000041045862ae8 0x2000008208b0c55d 0xb030c070278e3ffe 0xf606180e04f1c7ff

def z599 : W := mkw 0x627f0000336db000 0x8c4fe000066db600 0x203f00003ffff800 0xa407e00007ffff00

def z600 : W := mkw 0x20000010300b0160 0x440000020601602c 0x00000000200e01c0 0x000000000401c038

def z601 : W := mkw 0x0212000001042000 0x0042400000208400 0x57300000238e0002 0x0ae600000471c000

def z602 : W := mkw 0x3828a04830090100 0x4705140906012020 0x0000000000000000 0x0000000000000000

def z603 : W := mkw 0x80000584c4100a08 0x100000b098820141 0x00000f81c0000000 0x000001f038000000

def z604 : W := mkw 0x80451596cc32de78 0x1008a2b2d9865bcf 0xb8fffffffc7fffff 0xf71fffffff8fffff

def z605 : W := mkw 0xdffffbef8830d412 0x1bffff7df1061a82 0xdfffffffd871c007 0xdbfffffffb0e3800

def z606 : W := mkw 0x1828000000000000 0x0305000000000000 0x183c000000000006 0x8307800000000000

def z607 : W := mkw 0x03124c2144000a08 0x0062498428800141 0xf733cc71c4003e3f 0xfee6798e388007c7

def z608 : W := mkw 0x5fffeb7dc106286a 0x2bfffd6fb820c50d 0xffffffffc00e383f 0xdffffffff801c707

def z609 : W := mkw 0x47d74c3147e6bae8 0xa8fae98628fcd75d 0xf7f3cc71e7fe3fff 0xfefe798e3cffc7ff

def z610 : W := mkw 0x7eff0000334d2000 0x8fdfe0000669a400 0x5fff0000238e0007 0x8bffe0000471c000

def z611 : W := mkw 0x8000118688104410 0x10000230d1020882 0x0000338e00000000 0x00000671c0000000

def z612 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xd730cc71e38e07fa 0x5ae6198e3c71c0ff

def z613 : W := mkw 0x0000100208004410 0x0000020041000882 0x080c300e1801c000 0x01018601c3003800

def z614 : W := mkw 0x80450106c020d818 0x1008a020d8041b03 0xa8cf000fdc71f83d 0xb519e001fb8e3f07

def z615 : W := mkw 0xb86db1deb83bd570 0x570db63bd7077aae 0xb8fcf3fe387fc7fe 0xf71f9e7fc70ff8ff

def z616 : W := mkw 0x1800b4803ed00781 0x0300169007da00f0 0x1800f0003ff007c6 0x63001e0007fe00f8

def z617 : W := mkw 0xc6d71586cf74fe18 0x98dae2b0d9ee9fc3 0xefcf3f8fdff1fe3d 0xfdf9e7f1fbfe3fc7

def z618 : W := mkw 0x0045000000000000 0x0008a00000000000 0x08cf000000000005 0x8119e00000000000

def z619 : W := mkw 0x0212000000000000 0x0042400000000000 0x5733000000000007 0x8ae6600000000000

def z620 : W := mkw 0x5ced000000000000 0x0b9da00000000000 0x08cc000000000000 0x0119800000000000

def z621 : W := mkw 0x5ceda34c80000002 0x0b9db46990000000 0x98fcf3fe00000006 0xd31f9e7fc0000000

def z622 : W := mkw 0x0000000200004010 0x0000000040000802 0xa00c000e0001c038 0x94018001c0003807

def z623 : W := mkw 0x07924eb147d62ae9 0x20f249d628fac55d 0xf7f3cff1e7fe3fff 0xfefe79fe3cffc7ff

def z624 : W := mkw 0x3828a058300b0160 0x4705140b0601602c 0x383cc070380fc1c6 0xa707980e0701f838

def z625 : W := mkw 0x1c80b2803a500501 0x03901650074a00a0 0x18c0f380387007c6 0x63181e70070e00f8

def z626 : W := mkw 0x03124c3144820ae8 0x206249862890415d 0xd733cc71c00007ff 0xdae6798e380000ff

def z627 : W := mkw 0xb828b4da7c3bdf78 0x5705169b4f877bef 0xb83cf07e3c7ffffe 0xf7079e0fc78fffff

def z628 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x5ffc00003bffc002 0x0bff8000077ff800

def z629 : W := mkw 0x800014824c30de18 0x1000029049861bc3 0x28c03f801c71fe3d 0x651807f0038e3fc7

def z630 : W := mkw 0x5fffffed8c100602 0x0bfffffdb18200c0 0xdfffffffdc700607 0xfbfffffffb8e00c0

def z631 : W := mkw 0x7fbaea0033cd2181 0x8ff75d400679a430 0x5730c000238e01c2 0x0ae618000471c038

def z632 : W := mkw 0x0100fb7f88024572 0x40201f6ff10048ae 0x8000ffffc00007f8 0x50001ffff80000ff

def z633 : W := mkw 0x66ff0000036db000 0x8cdfe000006db600 0x67ff000007fff801 0x8cffe00000ffff00

def z634 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0xa00f3f8fc001fe38 0xd401e7f1f8003fc7

def z635 : W := mkw 0x000000000364b000 0x80000000006c9600 0x0000000007f03800 0x0000000000fe0700

def z636 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0x4fcf3f8fc0000001 0x09f9e7f1f8000000

def z637 : W := mkw 0x7ced000032699000 0x8f9da000064d3200 0x28cf00001c71f805 0xa519e000038e3f00

def z638 : W := mkw 0x81455d86ccb0de98 0x1028abb0d9961bd3 0xffcfff8ffff1ffff 0xfff9fff1fffe3fff

def z639 : W := mkw 0x2000100238094510 0x44000200470128a2 0x000000001801c000 0x0000000003003800

def z640 : W := mkw 0x5eff000001042000 0x0bdfe00000208400 0x7fff0000278e3807 0xafffe00004f1c700

def z641 : W := mkw 0x01004c1045862ae8 0x2020098208b0c55d 0x7700cc00278e3fff 0x6ee0198004f1c7ff

def z642 : W := mkw 0x0000000000209000 0x0000000000041200 0x200000001c71f800 0x24000000038e3f00

def z643 : W := mkw 0x3ca8000032490000 0x0795000006492000 0x7ffc00003fffc007 0xafff800007fff800

def z644 : W := mkw 0xfffffffffc3bdf7a 0x5fffffffff877bef 0xfffffffffc7fffff 0xffffffffff8fffff

def z645 : W := mkw 0x3828b05a3b6ff570 0xc705160b476dfeae 0xb83cf07e3ffffffe 0xf7079e0fc7ffffff

def z646 : W := mkw 0x1c80b6803ed00781 0x039016d007da00f0 0x08c033803ff007c0 0x2118067007fe00f8

def z647 : W := mkw 0x1828a05800020060 0x0305140b0000400c 0xb83cf07e200e07fe 0xf7079e0fc401c0ff

def z648 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x28ff0000187ff800 0x851fe000030fff00

def z649 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x57f3000027fe3803 0x0afe600004ffc700

def z650 : W := mkw 0x1dc5ff84bed00781 0x03b8bff097da00f0 0xdfcfff8ffff007c7 0xfbf9fff1fffe00f8

def z651 : W := mkw 0x0000040045842a88 0x2000008008b08551 0x0000000007803800 0x0000000000f00700

def z652 : W := mkw 0x9dc5ff86bef0d791 0x13b8bff0d7de1af2 0x5fccff8e3ff1c7c7 0x6bf99ff1c7fe38f8

def z653 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0x9030f07e200e07fa 0x52061e0fc401c0ff

def z654 : W := mkw 0x5fff4b2580000002 0x0bffe964b0000000 0x5fff0f81c0000007 0x8bffe1f038000000

def z655 : W := mkw 0x8000b5decc124f78 0x500016bbd98249ef 0x8000ffffc00007f8 0x50001ffff80000ff

def z656 : W := mkw 0x47ff4b6d80000002 0x08ffe96db0000000 0xc7ff0fffc0000001 0x98ffe1fff8000000

def z657 : W := mkw 0x9cc51586fe70de18 0x1398a2b0dfce1bc3 0xffcf3f8ffff1fe3f 0xfff9e7f1fffe3fc7

def z658 : W := mkw 0x3a3ab05a390f6570 0x4747560b4721ecae 0xff3ff07e3f8fffff 0xffe7fe0fc7f1ffff

def z659 : W := mkw 0x03125cb14d962ee8 0x20624b9629b2c5dd 0xfff3fff1fffe3fff 0xfffe7ffe3fffc7ff

def z660 : W := mkw 0x03124831018620e0 0x206249062030c41c 0xf730c070238e07fe 0xfee6180e0471c0ff

def z661 : W := mkw 0x7eff0400776dba08 0x8fdfe0800eedb741 0xffff0c01fffffe3f 0xffffe1803fffffc7

def z662 : W := mkw 0xa00014827f7dfe18 0x940002904fefbfc3 0x200000003ffffe38 0x2400000007ffffc7

def z663 : W := mkw 0x7ffffc7b7feffff8 0xefffff8f6ffdffff 0xfffffc7fffffffff 0xffffff8fffffffff

def z664 : W := mkw 0x7fffea00336db000 0x8ffffd40066db600 0x7fffff803ffff807 0xeffffff007ffff00

def z665 : W := mkw 0x7eff10023b6df410 0x8fdfe200476dbe82 0xffff300e3ffffe3f 0xffffe601c7ffffc7

def z666 : W := mkw 0xc6d70584c774ba08 0x98dae0b098ee9741 0x47c30f81c7f03801 0x08f861f038fe0700

def z667 : W := mkw 0x1f92ea2100000000 0x03f25d4420000000 0xdff3fff1c0000007 0xdbfe7ffe38000000

def z668 : W := mkw 0x7ca8000032490000 0x8f95000006492000 0x0000000000000000 0x0000000000000000

def z669 : W := mkw 0x5eff016d80000002 0x0bdfe02db0000000 0xdfff007fc0000007 0x9bffe00ff8000000

def z670 : W := mkw 0x9cc5b386ba70d511 0x1398b670d74e1aa2 0x08cc338e1871c000 0x01198671c30e3800

def z671 : W := mkw 0x7eff0031736fb868 0xafdfe0062e6df70d 0xffff0071fffff83f 0xbfffe00e3fffff07

def z672 : W := mkw 0x01005c803ed00781 0x00200b9007da00f0 0x5700cc003ff007c7 0x6ae0198007fe00f8

def z673 : W := mkw 0x5ca8a24800000002 0x0b95144900000000 0x0000000000000000 0x0000000000000000

def z674 : W := mkw 0x2028105a380b4570 0x4405020b470168ae 0xa03c007e380fc7f8 0xb407800fc701f8ff

def z675 : W := mkw 0x20000000012db000 0x840000000025b600 0x20000000000ff800 0x040000000001ff00

def z676 : W := mkw 0x0000041044020a68 0x000000820880414d 0xb033cc71e40e3fff 0xf606798e3c81c7ff

def z677 : W := mkw 0xffff5db7fffffef8 0xbfffebb6ffffffdf 0xffffffffffffffff 0xffffffffffffffff

def z678 : W := mkw 0x3828b058380b0560 0x4705160b070160ac 0x1830f070380e07c6 0x63061e0e0701c0f8

def z679 : W := mkw 0xbdedffdefefbdff9 0x57bdbffbdfdf7bff 0xffffffffffffffff 0xffffffffffffffff

def z680 : W := mkw 0x1d80ee8006d00281 0x03b01dd000da0050 0x5fc0ff8007f00007 0x4bf81ff000fe0000

def z681 : W := mkw 0x1d80feb17ed20fe9 0x23b01fd62fda41fd 0xdfc0fff1fff007ff 0x7bf81ffe3ffe00ff

def z682 : W := mkw 0x7cedb05a3a6bd570 0xcf9db60b474d7aae 0xb8fcf07e387fc7fe 0xf71f9e0fc70ff8ff

def z683 : W := mkw 0xffffff86fffdff99 0x9ffffff0dfffbff3 0xffffff8fffffffff 0xfffffff1ffffffff

def z684 : W := mkw 0x3828b4da3c1b4770 0x4705169b478368ee 0xb8fcfffe3c7fc7ff 0xf71f9fffc78ff8ff

def z685 : W := mkw 0x0480028002500001 0x00900050004a0000 0x00c0038000700000 0x00180070000e0000

def z686 : W := mkw 0x9fd7ffb7fff6fff9 0x33fafff6fffedfff 0xffffffffffffffff 0xffffffffffffffff

def z687 : W := mkw 0x1b12fc317d862fe8 0x23625f862fb0c5fd 0xff33fc71ff8e3fff 0xffe67f8e3ff1c7ff

def z688 : W := mkw 0x0000048004100200 0x0000009000820040 0x00c00f8004700001 0x001801f0008e0000

def z689 : W := mkw 0x0312483141062868 0x206249062820c50d 0xf733cc71c00e383f 0xdee6798e3801c707

def z690 : W := mkw 0x1cc5000032609000 0x0398a000064c1200 0x7fcf00003ff1f807 0xaff9e00007fe3f00

def z691 : W := mkw 0x1d804e8036d00281 0x03b009d006da0050 0x5fc00f803ff00007 0x2bf801f007fe0000

def z692 : W := mkw 0x7eff14803ffdb781 0x8fdfe29007ffb6f0 0x7fff00003fffffc7 0xafffe00007fffff8

def z693 : W := mkw 0x1d80fe907fd62fe9 0x23b01fd20ffac5fd 0x7fc0ff803ffe3fff 0x6ff81ff007ffc7ff

def z694 : W := mkw 0x8100ff86cc904f99 0x10201ff0d99209f3 0x8000ff8fc00007f8 0x50001ff1f80000ff

def z695 : W := mkw 0x47924a2100000002 0x08f2494420000000 0x4700000000000000 0x08e0000000000000

def z696 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0x880cf07e1801c7f8 0x51019e0fc30038ff

def z697 : W := mkw 0x80450106c020d818 0x1008a020d8041b03 0xa8cf3f8fc001f83d 0xd519e7f1f8003f07

def z698 : W := mkw 0x01004c0044800a88 0x0020098008900151 0xf703cc01e7803fff 0xfee079803cf007ff

def z699 : W := mkw 0x1800b00238004510 0x03001600470008a2 0xb80cf00e3801c7fe 0xf7019e01c70038ff

def z700 : W := mkw 0x0045010480000000 0x0008a02090000000 0x00c30f81c0000001 0x001861f038000000

def z701 : W := mkw 0x7effb05a380b4570 0x4fdff60b470168ae 0xfffff07e380fc7ff 0xfffffe0fc701f8ff

def z702 : W := mkw 0x425700000124b000 0x884ae00000249600 0x0003000000003800 0x0000600000000700

def z703 : W := mkw 0x7fbaea79300b0162 0x4ff75d4f2601602c 0x5730c070200e01c2 0x0ae6180e0401c038

def z704 : W := mkw 0x5ffffe803ed00781 0x0bffffd007da00f0 0x5fffff803ff007c7 0xebfffff007fe00f8

def z705 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x4fcf00001ff1f801 0x09f9e00003fe3f00

def z706 : W := mkw 0x20000012000b4070 0x440000024001680e 0x20000000000fc038 0x040000000001f807

def z707 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0xdfc3ff81fff007c7 0xfbf87ff03ffe00f8

def z708 : W := mkw 0x46d7b05a0b66f570 0xc8daf60b416cdeae 0xc7c3f07e07f03ff9 0x58f87e0fc0fe07ff

def z709 : W := mkw 0x5ceda75cc5862aea 0x2b9db4eb98b0c55d 0x28cc338e278e3ff8 0x25198671c4f1c7ff

def z710 : W := mkw 0x5fffeb6db0000102 0x0bfffd6db6000020 0xdfffffffe00001c7 0xdbfffffffc000038

def z711 : W := mkw 0x5fffeb6d82400002 0x0bfffd6db0480000 0xdfffffffc7f00007 0xdbfffffff8fe0000

def z712 : W := mkw 0x03124831418628e8 0x206249062830c51d 0xf733c071e38e3ffe 0xfee6780e3c71c7ff

def z713 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xf733c071e78e3ffa 0xbee6780e3cf1c7ff

def z714 : W := mkw 0xdfbafeeb4c30de1a 0x1bf75fdd69861bc3 0x7730c0701c71fe3a 0x2ee6180e038e3fc7

def z715 : W := mkw 0x3b3afc6b7d8d6f98 0x67675f8d6fb1adf3 0x4f0f3c0fdf81f801 0x09e1e781fbf03f00

def z716 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x6fff00001ffff801 0x8dffe00003ffff00

def z717 : W := mkw 0x427f15edbed00783 0x084fe2bdb7da00f0 0x803f007ffff007c0 0xb007e00ffffe00f8

def z718 : W := mkw 0x25a84eda06db42f1 0x44b509db40db685e 0xe7fc0ffe07ffc039 0x9cff81ffc0fff807

def z719 : W := mkw 0x3d80fe803ed90781 0x07b01fd007db20f0 0x7fc0ff803fffc7c7 0x6ff81ff007fff8f8

def z720 : W := mkw 0x3928eb6db0090002 0x07251d6db6012000 0xb83cfffff80fc006 0xf7079fffff01f800

def z721 : W := mkw 0x01004c8004900280 0x0020099000920050 0x57c0cf8027f007c7 0x6af819f004fe00f8

def z722 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xdfffffffe7800007 0xfbfffffffcf00000

def z723 : W := mkw 0x1b7fe96d80000000 0x036ffd2db0000000 0xdfffffffc0000007 0xdbfffffff8000000

def z724 : W := mkw 0x1d804e8036d00281 0x03b009d006da0050 0x5fc0cf803ff007c7 0x6bf819f007fe00f8

def z725 : W := mkw 0x5fffeb6d80209002 0x0bfffd6db0041200 0xffffffffc001f807 0xdffffffff8003f00

def z726 : W := mkw 0x47d7eb6d8364b002 0x88fafd6db06c9600 0xc7c3ffffc7f03801 0x58f87ffff8fe0700

def z727 : W := mkw 0x0045010480000000 0x0008a02090000000 0x98ffffffc0000007 0xd31ffffff8000000

def z728 : W := mkw 0x1d80fee93ed00783 0x03b01fdd27da00f0 0x5fc0fff03ff007c7 0x6bf81ffe07fe00f8

def z729 : W := mkw 0x0312eb6d80000002 0x00625d6db0000000 0xc703ffffc0000001 0x58e07ffff8000000

def z730 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x5fc0ff803bf007c2 0x4bf81ff0077e00f8

def z731 : W := mkw 0x3fbaea7933cf21e1 0x67f75d4f2679e43c 0x5730c070238e01c2 0x0ae6180e0471c038

def z732 : W := mkw 0x627f0000012db000 0x8c4fe0000025b600 0x7fff00003ffff807 0xafffe00007ffff00

def z733 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0x383cf07e380fc7fa 0x27079e0fc701f8ff

def z734 : W := mkw 0x00450504c4209a08 0x0008a0a098841341 0xa8cf3f8fdc71fe3d 0xf519e7f1fb8e3fc7

def z735 : W := mkw 0x1c80b6803ed00781 0x039016d007da00f0 0x5fc033803ff007c7 0x2bf8067007fe00f8

def z736 : W := mkw 0x427f016d80000002 0x084fe02db0000000 0x803f3fffc0000000 0xd007e7fff8000000

def z737 : W := mkw 0x3ca8b25a380b4570 0x4795164b470168ae 0xb8fcf3fe380fc7fe 0xf71f9e7fc701f8ff

def z738 : W := mkw 0x7fffeb6d812db002 0x8ffffd6db025b600 0xffffffffdc7ff807 0xfffffffffb8fff00

def z739 : W := mkw 0x1da8fec83ed00781 0x03b51fd907da00f0 0x5fccff8e3ff007c7 0x6bf99ff1c7fe00f8

def z740 : W := mkw 0x1d80fe823ed04791 0x03b01fd047da08f2 0x7fc0ff803ff1c7ff 0x6ff81ff007fe38ff

def z741 : W := mkw 0x3828b0da3a5b4571 0x4705161b474b68ae 0xb83cf07e387fc7fe 0xf7079e0fc70ff8ff

def z742 : W := mkw 0x0312eb6d81042002 0x00625d6db0208400 0xf733ffffe78e3807 0xfee67ffffcf1c700

def z743 : W := mkw 0x2028b05a080b4570 0x4405160b410168ae 0xa83cf07e180fc7fc 0xf5079e0fc301f8ff

def z744 : W := mkw 0x9dc5eb06f2e0d999 0x13b8bd60de5c1b33 0xf70fc00fe381f9fa 0x9ee1f801fc703f3f

def z745 : W := mkw 0x05804e8006d00281 0x00b009d000da0050 0x47c0cf8007f007c1 0x48f819f000fe00f8

def z746 : W := mkw 0x7fffeb6db34d2002 0x8ffffd6db669a400 0xdffffffffffe0007 0xfbffffffffffc000

def z747 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0xb8cfff8ffc71ffff 0xf719fff1ff8e3fff

def z748 : W := mkw 0x1d80ee0036c00280 0x03b01dc006d80050 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z749 : W := mkw 0x5da8eb6d80000002 0x0bb51d6db0000000 0x8000ffffc0000000 0x50001ffff8000000

def z750 : W := mkw 0x7eba0000336db000 0x8fd74000066db600 0x7ff000003ffff807 0x2ffe000007ffff00

def z751 : W := mkw 0x0100eb6d80800183 0x00201d6db0100030 0x8000ffffc00001c0 0x50001ffff8000038

def z752 : W := mkw 0xfeba1586ff5d6e18 0x9fd742b0dfebadc3 0xd7303f8fe38e063a 0x5ae607f1fc71c0c7

def z753 : W := mkw 0x7fffeb6d80090002 0x0ffffd6db0012000 0xffffffffc00fc007 0xdffffffff801f800

def z754 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xd7f3ffffc0000003 0x5afe7ffff8000000

def z755 : W := mkw 0xb86da5dcf43b9b68 0x570db4bb9e87736d 0x10f3cff1e47e39c3 0x021e79fe3c8fc738

def z756 : W := mkw 0x3828a05a300b4170 0x4705140b4601682e 0xb03cc07e200fc7fe 0xf607980fc401f8ff

def z757 : W := mkw 0x3ced000032699000 0x079da000064d3200 0x7fff00003ffff807 0xafffe00007ffff00

def z758 : W := mkw 0x5fffeb6db364b002 0x8bfffd6db66c9600 0xdffffffffff03807 0xfbfffffffffe0700

def z759 : W := mkw 0x81005cb34c924ef8 0x30200b96699249df 0x8000cc71c00007f8 0x5000198e380000ff

def z760 : W := mkw 0x81454d06c4a0da98 0x1028a9a0d8941b53 0xf70fcc0fe781ffff 0xfee1f981fcf03fff

def z761 : W := mkw 0x8100fdffcc924ff8 0x70201fbff99249ff 0x8000ffffc00007f8 0x50001ffff80000ff

def z762 : W := mkw 0x1928eb6d80000002 0x03251d6db0000000 0x880cffffc0000000 0x51019ffff8000000

def z763 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x5fc0f3803ff007c2 0x2bf81e7007fe00f8

def z764 : W := mkw 0x05805e803ed00781 0x00b00bd007da00f0 0x57c0cf803ff007c7 0x6af819f007fe00f8

def z765 : W := mkw 0x20001012380b4570 0x44000202470168ae 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z766 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0xdfccff8e3ff007c7 0xfbf99ff1c7fe00f8

def z767 : W := mkw 0x7fffeb6db0090002 0x0ffffd6db6012000 0xdfffffffe00e0007 0xdbfffffffc01c000

def z768 : W := mkw 0x7effa14cb36db000 0x8fdff429966db600 0xfffffffffffff807 0xffffffffffffff00

def z769 : W := mkw 0x5fffeb6d8124b002 0x0bfffd6db0249600 0xfffffffffffff807 0xffffffffffffff00

def z770 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0x7733cc71e78e3ffb 0x2ee6798e3cf1c7ff

def z771 : W := mkw 0x3ca8b05a3a4b4570 0x4795160b474968ae 0xb8fcf07e387fc7fe 0xf71f9e0fc70ff8ff

def z772 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0x28cf3f8fdc71fe39 0x2519e7f1fb8e3fc7

def z773 : W := mkw 0x7fff4925b36db000 0x8fffe924b66db600 0xfffffffffffff807 0xffffffffffffff00

def z774 : W := mkw 0x433aeb6d80000002 0x08675d6db0000000 0x8030ffffc0000000 0x50061ffff8000000

def z775 : W := mkw 0x03124eb145962ae9 0x206249d628b2c55d 0xf733cff1e78e3fff 0xfee679fe3cf1c7ff

def z776 : W := mkw 0x1928eb6d80000002 0x03251d6db0000000 0x9030ffffc0000002 0x52061ffff8000000

def z777 : W := mkw 0xbcedb3ceba79d511 0x579db679d74f3aa2 0x08cc338e1871c000 0x01198671c30e3800

def z778 : W := mkw 0x5a7fa16d80000002 0x0b4ff42db0000000 0x98ffffffc0000007 0xd31ffffff8000000

def z779 : W := mkw 0x05805e800ed00681 0x00b00bd001da00d0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z780 : W := mkw 0x3da8fe803ed90781 0x07b51fd007db20f0 0x5ff0ff803ffe07c7 0x6bfe1ff007ffc0f8

def z781 : W := mkw 0x1d80ea0032c00181 0x03b01d4006580030 0x5fc0ff803ff001c7 0x6bf81ff007fe0038

def z782 : W := mkw 0x05805e800ed00781 0x00b00bd001da00f0 0x47c00f8007f007c1 0x08f801f000fe00f8

def z783 : W := mkw 0x7effa000336db000 0x8fdff400066db600 0x7ffff0003ffff807 0xeffffe0007ffff00

def z784 : W := mkw 0x66920000336db000 0x8cd24000066db600 0x670000003ffff800 0x2ce0000007ffff00

def z785 : W := mkw 0x1d80feca3ed04791 0x43b01fd947da08f2 0x5fc0ff8e3ff007c7 0x6bf81ff1c7fe00f8

def z786 : W := mkw 0x5dedeb6d80000002 0x0bbdbd6db0000000 0x88cfffffc0000005 0xd119fffff8000000

def z787 : W := mkw 0x1d80eb6d80000002 0x03b01d6db0000000 0xd700ffffc0000002 0x5ae01ffff8000000

def z788 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0xffff300e3ffff807 0xffffe601c7ffff00

def z789 : W := mkw 0x5fffeb6db2c00183 0x0bfffd6db6580030 0xdffffffffff001c7 0xfbfffffffffe0038

def z790 : W := mkw 0x1d80fea17ed00f89 0x23b01fd42fda01f1 0x5fc0ff81fff007c7 0x6bf81ff03ffe00f8

def z791 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xff3cf07e3f8fc7ff 0xffe79e0fc7f1f8ff

def z792 : W := mkw 0x5fffeb6db2400002 0x0bfffd6db6480000 0xdfffffffd8700007 0xdbfffffffb0e0000

def z793 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x5fff00003ffff803 0x0bffe00007ffff00

def z794 : W := mkw 0x1900eb6d80000002 0x03201d6db0000000 0x9800ffffc0000006 0x53001ffff8000000

def z795 : W := mkw 0x637ffe800dbdb781 0x8c6fffd001b7b6f0 0x203fff80000fffc0 0xc407fff00001fff8

def z796 : W := mkw 0x0145eb6d80209002 0x0028bd6db0041200 0xa8cfffffdc71f805 0xf519fffffb8e3f00

def z797 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0x5fffffffc0000003 0x0bfffffff8000000

def z798 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xdfffffffe00007c7 0xfbfffffffc0000f8

def z799 : W := mkw 0x7fffeb6db34d2002 0x8ffffd6db669a400 0xffffffffe78e3807 0xfffffffffcf1c700

def z800 : W := mkw 0x7eff016db36db002 0x8fdfe02db66db600 0xffff3ffffffff807 0xffffe7ffffffff00

def z801 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x57c0cf803ff007c3 0x2af819f007fe00f8

def z802 : W := mkw 0x1d80ee8036d00381 0x03b01dd006da0070 0x5fc0cf803ff001c7 0x2bf819f007fe0038

def z803 : W := mkw 0x0100eb6d80000002 0x00201d6db0000000 0x880cffffc0000004 0xd1019ffff8000000

def z804 : W := mkw 0x5fffeb6db0000002 0x0bfffd6db6000000 0xdffffffff8000007 0xfbffffffff000000

def z805 : W := mkw 0x0212003141062868 0x204240062820c50d 0xf733c071e78e3fff 0xfee6780e3cf1c7ff

def z806 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xff3ffc7fe78e3fff 0xffe7ff8ffcf1c7ff

def z807 : W := mkw 0x2028105a380b4570 0x4405020b470168ae 0xb03cc07e380fc7fe 0xf607980fc701f8ff

def z808 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x7ff0ff803ffe07c7 0xeffe1ff007ffc0f8

def z809 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xfff3cc71fffe3fff 0xfffe798e3fffc7ff

def z810 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xfff3fff1e78e3fff 0xfffe7ffe3cf1c7ff

def z811 : W := mkw 0x3ca8b25a3a4b4571 0x4795164b474968ae 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z812 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0x88cf3f8fdc71fe39 0x5119e7f1fb8e3fc7

def z813 : W := mkw 0x0312483101062060 0x006249062020c40c 0xf733cc71e78e3fff 0xfee6798e3cf1c7ff

def z814 : W := mkw 0x1c8014803ed00781 0x0390029007da00f0 0x5fc03f803ff007c7 0x6bf807f007fe00f8

def z815 : W := mkw 0x021200000124b000 0x0042400000249600 0x773300003ffff807 0xaee6600007ffff00

def z816 : W := mkw 0x7eff0104b36db000 0x8fdfe020966db600 0x7fff338e3ffff807 0xafffe671c7ffff00

def z817 : W := mkw 0x021214b14d162e68 0x2042429629a2c5cd 0xa8f33ff1dc7e3e3d 0xf51e67fe3b8fc7c7

def z818 : W := mkw 0x7fffeb6db2699002 0x8ffffd6db64d3200 0xfffffffff87fc007 0xffffffffff0ff800

def z819 : W := mkw 0x0000a14c80000000 0x0000142990000000 0x8000ffffc0000000 0x50001ffff8000000

def z820 : W := mkw 0x01004c1044820ae8 0x002009820890415d 0xf733cc71e78e3fff 0xfee6798e3cf1c7ff

def z821 : W := mkw 0x3da8feca3ed94791 0x47b51fd947db28f2 0xdffcfffe3ff1c7c7 0xfbff9fffc7fe38f8

def z822 : W := mkw 0x7ced0000336db000 0x8f9da000066db600 0x7fcc00003ffff807 0x2ff9800007ffff00

def z823 : W := mkw 0x7fffeb6db36db002 0x8ffffd6db66db600 0xffffffffd87ff807 0xdffffffffb0fff00

def z824 : W := mkw 0x05804e8006d00281 0x00b009d000da0050 0x47c00f8027f007c1 0x28f801f004fe00f8

def z825 : W := mkw 0x7dedeb6db2699002 0x8fbdbd6db64d3200 0x88ccffffd871c000 0x51199ffffb0e3800

def z826 : W := mkw 0x835759b789b6f4f0 0x306aeb36f136de9e 0x5ffcf3fe3bffc1c2 0x0bff9e7fc77ff838

def z827 : W := mkw 0x0100eb6d80000002 0x00201d6db0000000 0x8003ffffc0000005 0xd0007ffff8000000

def z828 : W := mkw 0x5fffeb6db2609002 0x0bfffd6db64c1200 0xfffffffffff1f807 0xfffffffffffe3f00

def z829 : W := mkw 0x7cedb34eba69d512 0xcf9db669d74d3aa2 0x08cc338e1871c000 0x01198671c30e3800

def z830 : W := mkw 0x22120000336db000 0x84424000066db600 0x773000003ffff802 0x2ee6000007ffff00

def z831 : W := mkw 0x7fffeb6db0090002 0x0ffffd6db6012000 0xdfffffffd801c007 0xdbfffffffb003800

def z832 : W := mkw 0x7ded4c3176eb9ae8 0xafbda9862edd735d 0x88cccc71d871c7f8 0x5119998e3b0e38ff

def z833 : W := mkw 0x3c800000336db000 0x87900000066db600 0x770000003ffff802 0x2ee0000007ffff00

def z834 : W := mkw 0x0145eb6d80000002 0x0028bd6db0000000 0x800fffffc0000000 0xd001fffff8000000

def z835 : W := mkw 0x627f017f812ff072 0xcc4fe02ff025fe0e 0xa03f007fc00ff838 0x9407e00ff801ff07

def z836 : W := mkw 0x800014924d966ef8 0x3000029249b2cddf 0x20000000278e3ff8 0x2400000004f1c7ff

def z837 : W := mkw 0x3da8feca3ed94791 0x47b51fd947db28f2 0xffccff8e3ff1c7ff 0xfff99ff1c7fe38ff

def z838 : W := mkw 0x7fffeb6d812db002 0x8ffffd6db025b600 0xffffffffe78ff807 0xfffffffffcf1ff00

def z839 : W := mkw 0x7fffeb6db0090102 0x4ffffd6db6012020 0xdfffffffc0000007 0xdbfffffff8000000

def z840 : W := mkw 0x800014924c124f78 0x50000292498249ef 0x00000000000007f8 0x00000000000000ff

def z841 : W := mkw 0x0000016d80000002 0x0000002db0000000 0x80003fffc0000000 0x500007fff8000000

def z842 : W := mkw 0x1c80b4803e500700 0x0390169007ca00e0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z843 : W := mkw 0x0312eb6d80000002 0x00625d6db0000000 0xd730ffffc0000002 0x5ae61ffff8000000

def z844 : W := mkw 0x5fffeb6d82609002 0x8bfffd6db04c1200 0xdfffffffc0700007 0xdbfffffff80e0000

def z845 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0xffc0ff803ff007ff 0xfff81ff007fe00ff

def z846 : W := mkw 0x006d014c80000000 0x000da02990000000 0x88ff3fffc0000005 0xd11fe7fff8000000

def z847 : W := mkw 0x1800b01238024570 0x03001602470048ae 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z848 : W := mkw 0x1d80fe807ed00f89 0x03b01fd00fda01f1 0x5fc3ff81fff03fc7 0x6bf87ff03ffe07f8

def z849 : W := mkw 0x1d80fa003a400500 0x03b01f40074800a0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z850 : W := mkw 0x3828005a300b4070 0x4705000b4601680e 0xb83cc07e380fc7fe 0xf707980fc701f8ff

def z851 : W := mkw 0x5fffeb6d80800082 0x0bfffd6db0100010 0xdfffffffe38001c7 0xdbfffffffc700038

def z852 : W := mkw 0x1d80fa803ad00581 0x03b01f50075a00b0 0x5fc0f3803bf007c6 0x6bf81e70077e00f8

def z853 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x7ffc00003ffff802 0x2fff800007ffff00

def z854 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xb83ff07e3c0fffff 0xf707fe0fc781ffff

def z855 : W := mkw 0x7ed70000336db000 0x8fdae000066db600 0x7fc300003ffff807 0x2ff8600007ffff00

def z856 : W := mkw 0x2028b05a080b4570 0x4405160b410168ae 0xb03cf07e200fc7fe 0xf6079e0fc401f8ff

def z857 : W := mkw 0x2028b05a380b4570 0x4405160b470168ae 0xa03cf07e380fc7f8 0xf4079e0fc701f8ff

def z858 : W := mkw 0x5fffeb6db2400103 0x0bfffd6db6480020 0xdfffffffc0000007 0xdbfffffff8000000

def z859 : W := mkw 0x1d80fa803ad00581 0x03b01f50075a00b0 0x5fc0f3803ff001c7 0x2bf81e7007fe0038

def z860 : W := mkw 0x82570135c126b868 0x304ae026b824d70d 0xa0330071c00e3838 0x9406600e3801c707

def z861 : W := mkw 0x80451186c830dc18 0x1008a230d9061b83 0xa8cf3f8fd871f83d 0xd519e7f1fb0e3f07

def z862 : W := mkw 0x0000b05a08024570 0x4000160b410048ae 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z863 : W := mkw 0x2100eb6db36db002 0x84201d6db66db600 0xa000fffffffff800 0x74001fffffffff00

def z864 : W := mkw 0x5ceda34c80000002 0x0b9db46990000000 0x98ffffffc0000007 0xd31ffffff8000000

def z865 : W := mkw 0x3cc50000336db000 0x8798a000066db600 0x7fcf00003ffff807 0xaff9e00007ffff00

def z866 : W := mkw 0x627f016d812db002 0x8c4fe02db025b600 0xa8ff3fffdc7ff805 0xf51fe7fffb8fff00

def z867 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xdfffffffdc700007 0xfbfffffffb8e0000

def z868 : W := mkw 0x7effa048336db100 0xcfdff409066db620 0x7fff00003ffff807 0xafffe00007ffff00

def z869 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x5fc0ff803ff001c3 0x0bf81ff007fe0038

def z870 : W := mkw 0x5fff492580000000 0x0bffe924b0000000 0xdfffffffc0000007 0xdbfffffff8000000

def z871 : W := mkw 0x87d74fa5c7f4ba89 0x30fae9f4b8fe9751 0x47c30f81c7f03801 0x08f861f038fe0700

def z872 : W := mkw 0x05804e8036d00381 0x00b009d006da0070 0x47c00f8027f001c1 0x08f801f004fe0038

def z873 : W := mkw 0x0100eb6d80000002 0x00201d6db0000000 0xd700ffffc0000007 0x5ae01ffff8000000

def z874 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xcfcfffffc0000001 0x59f9fffff8000000

def z875 : W := mkw 0x7eff0069336db002 0x8fdfe00d266db600 0x7fff00703ffff807 0xafffe00e07ffff00

def z876 : W := mkw 0xb86d14927c3bdf78 0x570da2924f877bef 0x38ff00003c7fffff 0xa71fe000078fffff

def z877 : W := mkw 0x1d80fec83ed00781 0x03b01fd907da00f0 0xdfc0fffe3ff007c7 0x7bf81fffc7fe00f8

def z878 : W := mkw 0x7effa200336db000 0x8fdff440066db600 0x7fff33803ffff807 0xafffe67007ffff00

def z879 : W := mkw 0x47ffeb6d80000002 0x08fffd6db0000000 0xc7ffffffc0000001 0xd8fffffff8000000

def z880 : W := mkw 0x1f92eb6d80000002 0x03f25d6db0000000 0xdff3ffffc0000007 0xdbfe7ffff8000000

def z881 : W := mkw 0x1d805e803ed00781 0x03b00bd007da00f0 0x5fc00f803ff007c7 0x2bf801f007fe00f8

def z882 : W := mkw 0x7eba0000336db000 0x8fd74000066db600 0x773300003ffff807 0xaee6600007ffff00

def z883 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0x983cf07e380fc7fa 0x53079e0fc701f8ff

def z884 : W := mkw 0x5fd7eb6d80000002 0x0bfafd6db0000000 0xdfc3ffffc0000007 0x5bf87ffff8000000

def z885 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0xffff0c01fffff807 0xffffe1803fffff00

def z886 : W := mkw 0x386da14cb0299000 0x070db42996053200 0xb8fffffffc7ff807 0xf71fffffff8fff00

def z887 : W := mkw 0x80451586ccb0de98 0x1008a2b0d9961bd3 0xa8cf3f8ffff1fffd 0xf519e7f1fffe3fff

def z888 : W := mkw 0x627f017dc12fb86a 0xac4fe02fb825f70d 0xa03f007fc00ff838 0x9407e00ff801ff07

def z889 : W := mkw 0x1e92b2b17b562d69 0x23d256562f6ac5ad 0xa8f333f1d87e3838 0x951e667e3b0fc707

def z890 : W := mkw 0x7fffeb6db2699002 0x8ffffd6db64d3200 0xffffffffdc71f807 0xfffffffffb8e3f00

def z891 : W := mkw 0x004511068820d410 0x0008a220d1041a82 0xa8cf3f8fdc71fe3d 0xf519e7f1fb8e3fc7

def z892 : W := mkw 0x3828a05a000b4070 0x4705140b4001680e 0xb83cf07e200fc7fe 0xf7079e0fc401f8ff

def z893 : W := mkw 0x47d7eb6d80000002 0x08fafd6db0000000 0xd7f3ffffc0000007 0xdafe7ffff8000000

def z894 : W := mkw 0x2028005a000b4070 0x4405000b4001680e 0xa03cc07e000fc7f8 0xd407980fc001f8ff

def z895 : W := mkw 0x5fffeb6d81042002 0x0bfffd6db0208400 0xffffffffc00e3807 0xdffffffff801c700

def z896 : W := mkw 0x5fffeb6d81042002 0x0bfffd6db0208400 0xdfffffffc7803807 0xdbfffffff8f00700

def z897 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x6fcf00003ffff801 0x2df9e00007ffff00

def z898 : W := mkw 0x3da8fec83ed90781 0x47b51fd907db20f0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z899 : W := mkw 0x7fbaea7933cf20e2 0xaff75d4f2679e41c 0x5730c070238e01c2 0x0ae6180e0471c038

def z900 : W := mkw 0x3ca8b05a380b4570 0x4795160b470168ae 0xfffcf07e380fc7ff 0xffff9e0fc701f8ff

def z901 : W := mkw 0x7fffeb6db36db002 0x8ffffd6db66db600 0xffffffffe38ff807 0xdffffffffc71ff00

def z902 : W := mkw 0x0100492580000000 0x00200924b0000000 0x8000ffffc0000000 0x50001ffff8000000

def z903 : W := mkw 0x7effa34cb36db002 0x8fdff469966db600 0xffff3f8ffffff807 0xffffe7f1ffffff00

def z904 : W := mkw 0x7eff0104b36db000 0x8fdfe020966db600 0x7fff0f81fffff807 0xafffe1f03fffff00

def z905 : W := mkw 0x67d75b37b80b4572 0x4cfaeb66f70168ae 0x67c30f81f80fc7f9 0x2cf861f03f01f8ff

def z906 : W := mkw 0x7eff014cb36db002 0x8fdfe029966db600 0x7fff000e3ffff807 0xafffe001c7ffff00

def z907 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xb03cc07e380fc7fa 0xb607980fc701f8ff

def z908 : W := mkw 0x7effa048336db000 0x8fdff409066db600 0x7fffc0703ffff807 0xaffff80e07ffff00

def z909 : W := mkw 0x5dedeb6d80000002 0x0bbdbd6db0000000 0x98fcffffc0000006 0xd31f9ffff8000000

def z910 : W := mkw 0x7eff0048336db000 0x8fdfe009066db600 0xffff007e3ffff807 0xbfffe00fc7ffff00

def z911 : W := mkw 0x800014924cb2def8 0x3000029249965bdf 0x200000001c71fff8 0x24000000038e3fff

def z912 : W := mkw 0x1828a14c80000000 0x0305142990000000 0x983cffffc0000006 0xd3079ffff8000000

def z913 : W := mkw 0x437feb6d80000002 0x086ffd6db0000000 0x88ffffffc0000005 0xd11ffffff8000000

def z914 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xffffffffc4003807 0xfffffffff8800700

def z915 : W := mkw 0x1d80ea8032d00181 0x03b01d50065a0030 0x57c0c38023f001c2 0x0af81870047e0038

def z916 : W := mkw 0x0357eb6d80000002 0x006afd6db0000000 0xdfffffffc0000007 0xdbfffffff8000000

def z917 : W := mkw 0x7fffeb6db3edb183 0x8ffffd6db67db630 0xfffffffffffff9c7 0xffffffffffffff38

def z918 : W := mkw 0x2028105a080b4470 0x4405020b4101688e 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z919 : W := mkw 0x0100eb6d80000002 0x00201d6db0000000 0x88c0ffffc0000005 0x51181ffff8000000

def z920 : W := mkw 0x1da8fec83ed00781 0x03b51fd907da00f0 0x5ff0fff03ff007c7 0x6bfe1ffe07fe00f8

def z921 : W := mkw 0x7fffeb6db2699002 0x8ffffd6db64d3200 0xdffffffffff1c007 0xfbfffffffffe3800

def z922 : W := mkw 0x3d80fe823ed94791 0x47b01fd047db28f2 0x5fc0ff803ff1c7c7 0x6bf81ff007fe38f8

def z923 : W := mkw 0xc27f017fc126f87a 0x384fe02ff824df0f 0xa03f007fc00ff838 0x9407e00ff801ff07

def z924 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x7fccff803ff1c7c7 0xeff99ff007fe38f8

def z925 : W := mkw 0x3828a058300b0060 0x0705140b0601600c 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z926 : W := mkw 0x7fffeb6db10d2002 0x0ffffd6db621a400 0xffffffffff8ff807 0xfffffffffff1ff00

def z927 : W := mkw 0x0145eb6d80000002 0x0028bd6db0000000 0x88ccffffc0000000 0x51199ffff8000000

def z928 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xb8fcf07e3c7fc7ff 0xf71f9e0fc78ff8ff

def z929 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0x88ffffffc0000000 0xd11ffffff8000000

def z930 : W := mkw 0x66d70000336db000 0x8cdae000066db600 0x77f300003ffff807 0xaefe600007ffff00

def z931 : W := mkw 0x83574d25c5a4ba88 0x306ae9a4b8b49751 0x47030c01c7803801 0x08e0618038f00700

def z932 : W := mkw 0x7ca8b25a380b4572 0x4f95164b470168ae 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z933 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xb8fcfffe380fc7ff 0xf71f9fffc701f8ff

def z934 : W := mkw 0x1d80fa803ad00581 0x03b01f50075a00b0 0x5fc0ff803bf001c7 0x4bf81ff0077e0038

def z935 : W := mkw 0xfeff14927ffffef8 0xbfdfe2924fffffdf 0x7fff00003fffffff 0xafffe00007ffffff

def z936 : W := mkw 0x3e920000336db000 0x87d24000066db600 0x7ff300003ffff807 0xaffe600007ffff00

def z937 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0xdff0fff03ff007c7 0xfbfe1ffe07fe00f8

def z938 : W := mkw 0x800014924d36fe78 0x3000029249a6dfcf 0x200000001c7ffe38 0x24000000038fffc7

def z939 : W := mkw 0x22120000336db000 0x84424000066db600 0x670300003ffff801 0x2ce0600007ffff00

def z940 : W := mkw 0x46d700000364b000 0x88dae000006c9600 0x7fff00003ffff807 0xafffe00007ffff00

def z941 : W := mkw 0x7fbaea79334f2162 0xcff75d4f2669e42c 0x5730c070238e01c2 0x0ae6180e0471c038

def z942 : W := mkw 0x0145eb6d80000002 0x0028bd6db0000000 0x80c3ffffc0000001 0x50187ffff8000000

def z943 : W := mkw 0x5dedeb6d80000002 0x0bbdbd6db0000000 0xdfccffffc0000007 0x5bf99ffff8000000

def z944 : W := mkw 0x0212041045062a68 0x0042408208a0c54d 0xf733cc71e78e3fff 0xfee6798e3cf1c7ff

def z945 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xa83cf07e180fc7f8 0xd5079e0fc301f8ff

def z946 : W := mkw 0x1d80fe807ed00f89 0x03b01fd00fda01f1 0xdfc0ff81fff007ff 0x7bf81ff03ffe00ff

def z947 : W := mkw 0x5fffeb6d82c00083 0x0bfffd6db0580010 0xdfffffffc3800007 0xdbfffffff8700000

def z948 : W := mkw 0x3828b05a080b4570 0x4705160b410168ae 0xb83cf07e000fc7fe 0xd7079e0fc001f8ff

def z949 : W := mkw 0x8100ffb7cc924ff9 0x30201ff6f99249ff 0x8000ffffc00007f8 0x50001ffff80000ff

def z950 : W := mkw 0x7fffeb6db36db002 0x8ffffd6db66db600 0xdffffffffbffc007 0xdbffffffff7ff800

def z951 : W := mkw 0xfeff14927f7fff78 0xdfdfe2924fefffef 0x7fff00003fffffff 0xafffe00007ffffff

def z952 : W := mkw 0x7fffeb6db0299002 0x0ffffd6db6053200 0xfffffffffc7ff807 0xffffffffff8fff00

def z953 : W := mkw 0x5fffeb6db3442002 0x0bfffd6db6688400 0xfffffffffffe3807 0xffffffffffffc700

def z954 : W := mkw 0x7fffeb6db2490002 0x0ffffd6db6492000 0xffffffffffffc007 0xfffffffffffff800

def z955 : W := mkw 0x5fbaeb6d80000002 0x0bf75d6db0000000 0xdf3cffffc0000006 0xdbe79ffff8000000

def z956 : W := mkw 0x7ca8b05a3a4b4570 0xcf95160b474968ae 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z957 : W := mkw 0x05804e8006d00281 0x00b009d000da0050 0x57c0cf8027f001c3 0x0af819f004fe0038

def z958 : W := mkw 0x7effa16db36db002 0x8fdff42db66db600 0xfffff07ffffff807 0xfffffe0fffffff00

def z959 : W := mkw 0x7fffeb6d810d2002 0x8ffffd6db021a400 0xdfffffffc00e0007 0xdbfffffff801c000

def z960 : W := mkw 0x7effa248336db002 0x8fdff449066db600 0x7fff00003ffff807 0xafffe00007ffff00

def z961 : W := mkw 0x196deb6d80000002 0x032dbd6db0000000 0x98ffffffc0000007 0xd31ffffff8000000

def z962 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xb83ffc7ff80fc7ff 0xf707ff8fff01f8ff

def z963 : W := mkw 0x8100ffdecc924ff9 0x50201ffbd99249ff 0x8000ffffc00007f8 0x50001ffff80000ff

def z964 : W := mkw 0x637feb6d812db002 0x8c6ffd6db025b600 0xa03fffffc00ff800 0xd407fffff801ff00

def z965 : W := mkw 0x66ff0000336db000 0x8cdfe000066db600 0x67ff00003ffff801 0xacffe00007ffff00

def z966 : W := mkw 0x000014824c104e18 0x00000290498209c3 0xa8cf3f8fdc71fe3d 0xf519e7f1fb8e3fc7

def z967 : W := mkw 0x5fffeb6db2400002 0x0bfffd6db6480000 0xdfffffffe3800007 0xdbfffffffc700000

def z968 : W := mkw 0x1da8fe803ed00781 0x03b51fd007da00f0 0x5ffcff803ff007c7 0xebff9ff007fe00f8

def z969 : W := mkw 0x7fffeb6d836db002 0x8ffffd6db06db600 0xffffffffc7fff807 0xdffffffff8ffff00

def z970 : W := mkw 0x9d80fe827ed04f99 0x13b01fd04fda09f3 0x5fc0ff803ff007ff 0x6bf81ff007fe00ff

def z971 : W := mkw 0x437feb6d80000002 0x086ffd6db0000000 0xd73fffffc0000007 0xdae7fffff8000000

def z972 : W := mkw 0x1d80fe800c900680 0x03b01fd0019200d0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z973 : W := mkw 0xa00014924c3bde78 0x5400029249877bcf 0x200000001c7ffe38 0x24000000038fffc7

def z974 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xffffffffd801c007 0xfffffffffb003800

def z975 : W := mkw 0x1d80fe823ed04791 0x03b01fd047da08f2 0x5fccff8e3ff1c7c7 0x6bf99ff1c7fe38f8

def z976 : W := mkw 0x0580eb6d80000002 0x00b01d6db0000000 0xc7c0ffffc0000001 0x58f81ffff8000000

def z977 : W := mkw 0x20000000336db000 0x84000000066db600 0x770000003ffff807 0x2ee0000007ffff00

def z978 : W := mkw 0x66ff0000036db000 0x8cdfe000006db600 0x6fff00001ffff805 0xadffe00003ffff00

def z979 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0xffffc0703ffff807 0xfffff80e07ffff00

def z980 : W := mkw 0xa00014927dbffff8 0x740002924fb7ffff 0x200000003ffffff8 0x2400000007ffffff

def z981 : W := mkw 0xfcedb1ceba79d510 0xdf9db639d74f3aa2 0x08cc338e1871c000 0x01198671c30e3800

def z982 : W := mkw 0x47d74f25c7e4ba8a 0xa8fae9e4b8fc9751 0x47c30f81c7f03801 0x08f861f038fe0700

def z983 : W := mkw 0x3eba0000334d2000 0x07d740000669a400 0x7fff00003ffff807 0xafffe00007ffff00

def z984 : W := mkw 0xa00014927c1b4f78 0x540002924f8369ef 0x20000000380fc7f8 0x240000000701f8ff

def z985 : W := mkw 0x0100fefb4c924ff9 0x60201fdf699249ff 0x8000ffffc00007f8 0x50001ffff80000ff

def z986 : W := mkw 0x80450106c020d818 0x1008a020d8041b03 0xa8cf3f8fdc71f83d 0xf519e7f1fb8e3f07

def z987 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xd73fffffc0000002 0xdae7fffff8000000

def z988 : W := mkw 0x200014927fdf6ff9 0x640002924ffbedff 0x200000003ffffff8 0x2400000007ffffff

def z989 : W := mkw 0x800014927ff6fff9 0x300002924ffedfff 0x200000003ffffff8 0x2400000007ffffff

def z990 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xf733cc71e38e3ffa 0xdee6798e3c71c7ff

def z991 : W := mkw 0x5eff016d80000002 0x0bdfe02db0000000 0xdfff3fffc0000007 0xdbffe7fff8000000

def z992 : W := mkw 0x1d80fe823ed04791 0x03b01fd047da08f2 0xdfc0ff8e3ff007ff 0x7bf81ff1c7fe00ff

def z993 : W := mkw 0x7effa200336db101 0x8fdff440066db620 0x7fff00003ffff807 0xafffe00007ffff00

def z994 : W := mkw 0x7effa34cb36db002 0x8fdff469966db600 0xfffff3fe3ffff807 0xfffffe7fc7ffff00

def z995 : W := mkw 0x7da8fe803ed90781 0x8fb51fd007db20f0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z996 : W := mkw 0x1d805c803ed00680 0x03b00b9007da00d0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z997 : W := mkw 0x3ca80000336db000 0x87950000066db600 0x7ffc00003ffff807 0xafff800007ffff00

def z998 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0xffff00003ffffe3f 0xffffe00007ffffc7

def z999 : W := mkw 0x45c5eb6d80000002 0x08b8bd6db0000000 0x80c0ffffc0000000 0x50181ffff8000000

def z1000 : W := mkw 0x1d80fe827ed04f99 0x03b01fd04fda09f3 0xffcfff8ffff1ffff 0xfff9fff1fffe3fff

def z1001 : W := mkw 0xc7d74fa5c5b4ba8a 0x38fae9f4b8b69751 0x47c30f81c7f03801 0x08f861f038fe0700

def z1002 : W := mkw 0x0045016d80000002 0x0008a02db0000000 0x88cf3fffc0000005 0xd119e7fff8000000

def z1003 : W := mkw 0x1d80fea13ed00781 0x03b01fd427da00f0 0xdfc0fff1fff007c7 0x7bf81ffe3ffe00f8

def z1004 : W := mkw 0x03124cb145962ae8 0x2062499628b2c55d 0xf7f3cff1e7fe3fff 0xfefe79fe3cffc7ff

def z1005 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0xa8cf3f8fd871fe38 0xd519e7f1fb0e3fc7

def z1006 : W := mkw 0x1b3aeb6d80000002 0x03675d6db0000000 0xdf3fffffc0000007 0xdbe7fffff8000000

def z1007 : W := mkw 0x1900fc803c900780 0x03201f90079200f0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z1008 : W := mkw 0x0580fe800ed00781 0x00b01fd001da00f0 0x57c0ff8027f007c7 0x6af81ff004fe00f8

def z1009 : W := mkw 0x0000001200024070 0x000000024000480e 0xb03cc07e200fc7fe 0xf607980fc401f8ff

def z1010 : W := mkw 0x1d80eb6db2c00183 0x03b01d6db6580030 0xd700ffffe38001c2 0x5ae01ffffc700038

def z1011 : W := mkw 0x800014924c32df78 0x5000029249865bef 0x200000001c71fff8 0x24000000038e3fff

def z1012 : W := mkw 0x0128eb6d80000002 0x00251d6db0000000 0x803cffffc0000000 0xd0079ffff8000000

def z1013 : W := mkw 0x1828b05a08024470 0x0305160b4100488e 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z1014 : W := mkw 0x01005c803ed00781 0x00200b9007da00f0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z1015 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x7fff3f803ffff807 0xefffe7f007ffff00

def z1016 : W := mkw 0x1d80eb6d80000002 0x03b01d6db0000000 0x88c0ffffc0000000 0x51181ffff8000000

def z1017 : W := mkw 0x7eff0125b36db002 0x8fdfe024b66db600 0x7fff0001fffff807 0xafffe0003fffff00

def z1018 : W := mkw 0x3a3a0000336db000 0x87474000066db600 0x7f3f00003ffff807 0xafe7e00007ffff00

def z1019 : W := mkw 0x80451586ccb0df99 0x1008a2b0d9961bf3 0xa8cf3f8fdc71fffd 0xf519e7f1fb8e3fff

def z1020 : W := mkw 0x0100fe800c900781 0x00201fd0019200f0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z1021 : W := mkw 0x4357eb6d80000002 0x086afd6db0000000 0x8003ffffc0000000 0x50007ffff8000000

def z1022 : W := mkw 0x5fbaeb6d80000002 0x0bf75d6db0000000 0xdff0ffffc0000007 0x5bfe1ffff8000000

def z1023 : W := mkw 0x7eff0021336db000 0x8fdfe004266db600 0xffff0071fffff807 0xbfffe00e3fffff00

def z1024 : W := mkw 0x5effa14c80000000 0x0bdff42990000000 0xdfffffffc0000007 0xdbfffffff8000000

def z1025 : W := mkw 0x1ed700003364b000 0x03dae000066c9600 0x7fff00003ffff807 0xafffe00007ffff00

def z1026 : W := mkw 0x7fffeb6db36db002 0x8ffffd6db66db600 0xdfffffffdff1f807 0xdbfffffffbfe3f00

def z1027 : W := mkw 0x1d80ee8036d00381 0x03b01dd006da0070 0x5fc0ff8027f001c7 0x4bf81ff004fe0038

def z1028 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x57c0ff8027f007c3 0x4af81ff004fe00f8

def z1029 : W := mkw 0x0580fe800ed00781 0x00b01fd001da00f0 0x4fc0ff801ff007c5 0x69f81ff003fe00f8

def z1030 : W := mkw 0x3da8fec83ed90781 0x07b51fd907db20f0 0xfffcfffe3fffc7c7 0xffff9fffc7fff8f8

def z1031 : W := mkw 0x5b7feb6d80000002 0x0b6ffd6db0000000 0x983fffffc0000006 0xd307fffff8000000

def z1032 : W := mkw 0x0312eb6d80000002 0x00625d6db0000000 0x8033ffffc0000000 0xd0067ffff8000000

def z1033 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xffffffffe00e0007 0xfffffffffc01c000

def z1034 : W := mkw 0x38281012380b4470 0x070502024701688e 0xb83cf07e380fc7fe 0xf7079e0fc701f8ff

def z1035 : W := mkw 0x5fbaeb6d80000002 0x0bf75d6db0000000 0xd733ffffc0000007 0xdae67ffff8000000

def z1036 : W := mkw 0x3ca8b05a3a4b4570 0x4795160b474968ae 0xff3cf07e3b8fc7fe 0xffe79e0fc771f8ff

def z1037 : W := mkw 0x7effa36db36db002 0x8fdff46db66db600 0xffff33fffffff807 0xbfffe67fffffff00

def z1038 : W := mkw 0x3ca8b2da3a5b4571 0x4795165b474b68ae 0xfffcf3fe3fffc7ff 0xffff9e7fc7fff8ff

def z1039 : W := mkw 0x3828b05a380b4570 0x4705160b470168ae 0xb03cf07e200fc7fa 0xd6079e0fc401f8ff

def z1040 : W := mkw 0x1fd7eb2580000000 0x03fafd64b0000000 0xdfffffffc0000007 0xdbfffffff8000000

def z1041 : W := mkw 0x1d80fe807ed00f89 0x03b01fd00fda01f1 0x7fc0ff803ff03fff 0x6ff81ff007fe07ff

def z1042 : W := mkw 0x5fffeb6d8364b002 0x8bfffd6db06c9600 0xffffffffdff1f807 0xfffffffffbfe3f00

def z1043 : W := mkw 0x7fbaeb6db34d2002 0x8ff75d6db669a400 0xd730ffffe38e0002 0x5ae61ffffc71c000

def z1044 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x4fc0ff801ff007c1 0x49f81ff003fe00f8

def z1045 : W := mkw 0x1dedeb4c80000000 0x03bdbd6990000000 0xdfffffffc0000007 0xdbfffffff8000000

def z1046 : W := mkw 0xa00014927ffffef8 0xb40002924fffffdf 0x200000003ffffff8 0x2400000007ffffff

def z1047 : W := mkw 0xa00014927efbdff9 0x540002924fdf7bff 0x200000003ffffff8 0x2400000007ffffff

def z1048 : W := mkw 0x035749258124b000 0x006ae924b0249600 0xfffffffffffff807 0xffffffffffffff00

def z1049 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xff3fcc71ff8fffff 0xffe7f98e3ff1ffff

def z1050 : W := mkw 0x4792eb6d80000002 0x08f25d6db0000000 0xc700ffffc0000000 0x58e01ffff8000000

def z1051 : W := mkw 0x5fffeb6d81842082 0x2bfffd6db0308410 0xdfffffffc3800007 0xdbfffffff8700000

def z1052 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x773f00003ffff802 0xaee7e00007ffff00

def z1053 : W := mkw 0x1d80fe800ed00781 0x03b01fd001da00f0 0x5fc0ff8007f007c7 0x4bf81ff000fe00f8

def z1054 : W := mkw 0x7eff0304b36db002 0x8fdfe060966db600 0x7fff03803ffff807 0xafffe07007ffff00

def z1055 : W := mkw 0x7eff0104b36db000 0x8fdfe020966db600 0xffff000ffffff807 0xbfffe001ffffff00

def z1056 : W := mkw 0x1d80eb6db2400002 0x03b01d6db6480000 0xdfc0fffffff00007 0x7bf81ffffffe0000

def z1057 : W := mkw 0x800014924c32de78 0x1000029249865bcf 0x200000003c7ffff8 0x24000000078fffff

def z1058 : W := mkw 0xc7d74da5c7f4ba88 0xb8fae9b4b8fe9751 0x47c30f81c7f03801 0x08f861f038fe0700

def z1059 : W := mkw 0x7fffeb6db12db002 0x8ffffd6db625b600 0xfffffffff80ff807 0xffffffffff01ff00

def z1060 : W := mkw 0x0145492580000000 0x0028a924b0000000 0x88cfffffc0000005 0xd119fffff8000000

def z1061 : W := mkw 0x7fffeb6db34d2002 0x8ffffd6db669a400 0xfffffffffb8fc007 0xffffffffff71f800

def z1062 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0xb8ff3f8ffc7ffe3f 0xf71fe7f1ff8fffc7

def z1063 : W := mkw 0x8100ffffcc924efa 0x30201ffff99249df 0x8000ffffc00007f8 0x50001ffff80000ff

def z1064 : W := mkw 0x825714924db6fef8 0x304ae29249b6dfdf 0x7fff00003fffffff 0xafffe00007ffffff

def z1065 : W := mkw 0x1da8eb6d80000002 0x03b51d6db0000000 0xdffcffffc0000007 0xdbff9ffff8000000

def z1066 : W := mkw 0x1d80ee8036d00381 0x03b01dd006da0070 0x57c0cf8027f007c7 0x6af819f004fe00f8

def z1067 : W := mkw 0x5eff00000124b000 0x0bdfe00000249600 0x7fff00003ffff807 0xafffe00007ffff00

def z1068 : W := mkw 0x3828b05a3a4b4570 0x4705160b474968ae 0xb83cf07e3fffc7fe 0xf7079e0fc7fff8ff

def z1069 : W := mkw 0x22570000336db000 0x844ae000066db600 0x7fff00003ffff807 0xafffe00007ffff00

def z1070 : W := mkw 0x800014924c924ef8 0x30000292499249df 0x00000000000007f8 0x00000000000000ff

def z1071 : W := mkw 0x7effa000336db100 0x8fdff400066db620 0x7fffc0003ffff9c7 0xaffff80007ffff38

def z1072 : W := mkw 0xa00014927f7fff78 0xd40002924fefffef 0x200000003ffffff8 0x2400000007ffffff

def z1073 : W := mkw 0x5fffeb6d80209002 0x0bfffd6db0041200 0xdfffffffd871c007 0xdbfffffffb0e3800

def z1074 : W := mkw 0x05805e803ed00781 0x00b00bd007da00f0 0x4fc03f803ff007c5 0x69f807f007fe00f8

def z1075 : W := mkw 0x7fffeb6db36db002 0x8ffffd6db66db600 0xdfffffffe7fe3807 0xdbfffffffcffc700

def z1076 : W := mkw 0x1da8feca3ed04791 0x03b51fd947da08f2 0xfffcfffe3ff1c7ff 0xffff9fffc7fe38ff

def z1077 : W := mkw 0x1fbaea6900000000 0x03f75d4d20000000 0xdfffffffc0000007 0xdbfffffff8000000

def z1078 : W := mkw 0x437f496d80000002 0x086fe92db0000000 0xdfffffffc0000007 0xdbfffffff8000000

def z1079 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0xb8ffffffdc71fe3f 0xf71ffffffb8e3fc7

def z1080 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xdffcffffc0000002 0x5bff9ffff8000000

def z1081 : W := mkw 0x0045a14c80000000 0x0008b42990000000 0x88cfffffc0000005 0xd119fffff8000000

def z1082 : W := mkw 0x47d74b2580000002 0x08fae964b0000000 0xdfffffffc0000007 0xdbfffffff8000000

def z1083 : W := mkw 0x47d7eb6d80000002 0x08fafd6db0000000 0xcfcfffffc0000005 0xd9f9fffff8000000

def z1084 : W := mkw 0x0312492580000000 0x00624924b0000000 0xd733ffffc0000007 0xdae67ffff8000000

def z1085 : W := mkw 0x1d80ee8006d00281 0x03b01dd000da0050 0x5fc0ff8027f007c7 0x6bf81ff004fe00f8

def z1086 : W := mkw 0x0257012580000000 0x004ae024b0000000 0x88ff3fffc0000005 0xd11fe7fff8000000

def z1087 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0xffcf3f8ffff1fe3f 0xfff9e7f1fffe3fc7

def z1088 : W := mkw 0x7fffeb6db2490002 0x8ffffd6db6492000 0xdfffffffc0000007 0xdbfffffff8000000

def z1089 : W := mkw 0x5fffeb6d8124b002 0x8bfffd6db0249600 0xdfffffffc0003807 0xdbfffffff8000700

def z1090 : W := mkw 0x03124c3145862ae8 0x2062498628b0c55d 0xd733cc71e78e3ffb 0x5ae6798e3cf1c7ff

def z1091 : W := mkw 0x416deb6d80000002 0x082dbd6db0000000 0x800cffffc0000000 0x50019ffff8000000

def z1092 : W := mkw 0x24800000336db000 0x84900000066db600 0x67c000003ffff801 0x2cf8000007ffff00

def z1093 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x77f300003ffff803 0x2efe600007ffff00

def z1094 : W := mkw 0x0100eb6d80000002 0x00201d6db0000000 0x9030ffffc0000006 0xd2061ffff8000000

def z1095 : W := mkw 0x3828b0da381b4570 0x4705161b470368ae 0xb8fcf3fe387fc7fe 0xf71f9e7fc70ff8ff

def z1096 : W := mkw 0x3da8feca3ed94791 0x47b51fd947db28f2 0x7ffcff8e3fffc7c7 0xefff9ff1c7fff8f8

def z1097 : W := mkw 0x1dc5eb6d80000002 0x03b8bd6db0000000 0xdfcfffffc0000007 0xdbf9fffff8000000

def z1098 : W := mkw 0x5fffeb6d83442002 0x8bfffd6db0688400 0xdfffffffc3800007 0xdbfffffff8700000

def z1099 : W := mkw 0x627f0000336db000 0x8c4fe000066db600 0x773f00003ffff807 0xaee7e00007ffff00

def z1100 : W := mkw 0x0580ee8006d00381 0x00b01dd000da0070 0x47c0cf8007f001c1 0x08f819f000fe0038

def z1101 : W := mkw 0xe27f0137c12ff878 0xbc4fe026f825ff0f 0xa03f007fc00ff838 0x9407e00ff801ff07

def z1102 : W := mkw 0x7effa048336db000 0x8fdff409066db600 0x7fff300e3ffff807 0xafffe601c7ffff00

def z1103 : W := mkw 0x5fffeb6d8364b002 0x8bfffd6db06c9600 0xffffffffe7fe3807 0xfffffffffcffc700

def z1104 : W := mkw 0x0580fe803ed00781 0x00b01fd007da00f0 0x47c0ff803ff007c1 0x68f81ff007fe00f8

def z1105 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x4fc03f803ff007c1 0x29f807f007fe00f8

def z1106 : W := mkw 0x7eff0000336db000 0x8fdfe000066db600 0x7fffc0003fffffc7 0xeffff80007fffff8

def z1107 : W := mkw 0xa27f017fc12ff878 0x744fe02ff825ff0f 0xa03f007fc00ff838 0x9407e00ff801ff07

def z1108 : W := mkw 0x3a7f0000312db000 0x074fe0000625b600 0x7fff00003ffff807 0xafffe00007ffff00

def z1109 : W := mkw 0x5fffeb6d81042002 0x0bfffd6db0208400 0xdfffffffe38e0007 0xdbfffffffc71c000

def z1110 : W := mkw 0x5fffeb6d80800183 0x0bfffd6db0100030 0xdfffffffc00001c7 0xdbfffffff8000038

def z1111 : W := mkw 0x66d70000336db000 0x8cdae000066db600 0x6fcf00003ffff805 0xadf9e00007ffff00

def z1112 : W := mkw 0xe27f015ec12ff878 0xdc4fe02bd825ff0f 0xa03f007fc00ff838 0x9407e00ff801ff07

def z1113 : W := mkw 0x5effa36d80000002 0x0bdff46db0000000 0x88ff3fffc0000005 0xd11fe7fff8000000

def z1114 : W := mkw 0x1d80fe803ed00781 0x03b01fd007da00f0 0x7fc3ff803ff03fc7 0xeff87ff007fe07f8

def z1115 : W := mkw 0x80451586cc30de18 0x1008a2b0d9861bc3 0xa8cf3f8fdc71f839 0x9519e7f1fb8e3f07

def z1116 : W := mkw 0x3da8fe823ed94791 0x07b51fd047db28f2 0xfffcff8e3fffc7ff 0xffff9ff1c7fff8ff

def z1117 : W := mkw 0x5fffeb6d80209002 0x0bfffd6db0041200 0xdfffffffc4703807 0xdbfffffff88e0700

def z1118 : W := mkw 0x7fffeb6d80299002 0x8ffffd6db0053200 0xdfffffffc001c007 0xdbfffffff8003800

def z1119 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xffffffffc000063f 0xfffffffff80000c7

def z1120 : W := mkw 0x3da8fe803ed90781 0x07b51fd007db20f0 0x5fccff803ff1c7c7 0x6bf99ff007fe38f8

def z1121 : W := mkw 0x5fffeb6d80000002 0x0bfffd6db0000000 0xcfff3fffc0000001 0x99ffe7fff8000000

def z1122 : W := mkw 0x5da8fec83ed00783 0x0bb51fd907da00f0 0x5fc0ff803ff007c7 0x6bf81ff007fe00f8

def z1123 : W := mkw 0x7fffeb6db3cd2183 0x8ffffd6db679a430 0xdfffffffe38e01c7 0xdbfffffffc71c038

def z1124 : W := mkw 0x7eba0000336db000 0x8fd74000066db600 0x7f3c00003ffff806 0xafe7800007ffff00

def z1125 : W := mkw 0x3828b2da381b4571 0x4705165b470368ae 0xb83cf3fe380fc7fe 0xf7079e7fc701f8ff

def z1126 : W := mkw 0x1c80b2803a500501 0x03901650074a00a0 0x5fc0f3803ff007c7 0x6bf81e7007fe00f8

def z1127 : W := mkw 0x47ff4b6d80000002 0x08ffe96db0000000 0xcfff3fffc0000005 0xd9ffe7fff8000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(0,[z7,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z6,z8]),(0,[z9,z1,z2,z3,z4,z10,z6]),(0,[z0,z1,z2,z4,z11,z10,z6]),(0,[z0,z1,z2,z12,z3,z4,z6]),(0,[z13,z0,z1,z2,z3,z4,z6])],[(0,[z14,z0,z1,z2,z15,z4,z6]),(0,[z16,z0,z1,z2,z4,z11,z6])],[(0,[z17,z0,z2,z18,z3,z4,z6]),(0,[z0,z19,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z20,z4,z6]),(0,[z0,z1,z2,z21,z3,z4,z22]),(0,[z0,z1,z2,z3,z4,z6,z23])],[(0,[z17,z0,z2,z3,z4,z24,z6]),(0,[z0,z1,z2,z25,z3,z4,z6]),(1,[z26,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z6,z27]),(1,[z28,z0,z2,z29,z4,z6]),(0,[z0,z30,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z31]),(1,[z0,z2,z32,z3,z4,z6]),(1,[z33,z0,z1,z2,z3,z34]),(0,[z0,z1,z2,z3,z35,z6,z34])],[(0,[z36,z0,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z38,z3,z4,z6]),(0,[z37,z0,z1,z3,z4,z39,z6]),(1,[z0,z1,z2,z3,z40,z6]),(0,[z41,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z43,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z44]),(0,[z45,z0,z1,z2,z3,z4,z6]),(0,[z46,z42,z0,z1,z2,z4,z6])],[(0,[z0,z47,z1,z2,z3,z4,z6]),(0,[z48,z0,z1,z2,z4,z11,z6])],[(0,[z0,z49,z1,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z50,z4,z6])]],
   [[(0,[z51,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z52]),(0,[z53,z1,z2,z3,z4,z54,z6]),(0,[z0,z1,z2,z3,z4,z55,z6]),(1,[z0,z56,z2,z3,z4,z24]),(0,[z0,z57,z1,z2,z3,z4,z6])],[(0,[z58,z0,z1,z2,z3,z4,z6]),(0,[z0,z59,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z21,z4,z60])],[(0,[z61,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z62,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z63]),(0,[z64,z0,z2,z18,z3,z4,z6]),(0,[z65,z0,z1,z2,z3,z4,z6]),(1,[z66,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z3,z4,z67,z6]),(0,[z0,z1,z2,z3,z4,z68,z6]),(0,[z0,z1,z2,z3,z4,z54,z6]),(0,[z9,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z69,z2,z70,z4,z6]),(0,[z0,z1,z71,z2,z3,z72,z6]),(0,[z0,z1,z2,z4,z11,z35,z6]),(0,[z73,z0,z1,z2,z3,z4,z6]),(0,[z74,z0,z1,z2,z3,z75,z6]),(0,[z0,z1,z2,z50,z4,z76,z6])],[(0,[z14,z0,z1,z2,z4,z11,z6]),(0,[z53,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z77,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z78]),(0,[z0,z1,z2,z4,z11,z6,z34])],[(0,[z42,z0,z1,z2,z4,z6,z79]),(0,[z0,z1,z80,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z81])]],
   [[(0,[z0,z1,z2,z4,z54,z11,z6]),(0,[z0,z1,z82,z2,z4,z11,z6]),(0,[z0,z1,z2,z83,z3,z4,z6]),(0,[z0,z1,z2,z84,z4,z11,z6]),(0,[z0,z1,z2,z3,z4,z6,z85]),(0,[z86,z0,z1,z2,z3,z4,z6])],[(0,[z87,z0,z1,z2,z3,z4,z6]),(0,[z0,z88,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z11,z6,z34]),(0,[z42,z0,z1,z2,z4,z89,z6])],[],[(0,[z90,z0,z1,z2,z3,z4,z6]),(0,[z91,z0,z92,z2,z3,z4,z6]),(0,[z42,z73,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z3,z4,z93,z6]),(0,[z0,z94,z1,z2,z3,z4,z6]),(0,[z95,z0,z1,z2,z3,z4,z6]),(0,[z0,z56,z1,z2,z3,z4,z6])],[(0,[z14,z0,z1,z2,z3,z4,z6]),(0,[z0,z96,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z18,z3,z4,z6]),(0,[z0,z97,z1,z3,z4,z98,z6]),(0,[z99,z0,z1,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z100,z4,z6]),(0,[z0,z101,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z102])],[(0,[z0,z1,z103,z2,z3,z4,z6]),(0,[z104,z0,z1,z2,z3,z4,z6]),(0,[z105,z0,z1,z2,z3,z4,z6]),(0,[z106,z0,z1,z2,z3,z4,z6]),(0,[z41,z1,z2,z3,z4,z6,z107]),(0,[z0,z1,z2,z3,z4,z24,z6])],[(0,[z0,z1,z2,z3,z4,z108,z6]),(0,[z0,z1,z2,z3,z4,z109,z6]),(0,[z0,z2,z18,z3,z4,z6,z110]),(1,[z0,z1,z2,z111,z4,z6]),(0,[z0,z1,z2,z112,z3,z4,z6]),(0,[z0,z1,z113,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z114]),(0,[z0,z1,z2,z4,z11,z115,z6])]],
   [[(0,[z0,z1,z116,z2,z3,z4,z6]),(0,[z117,z0,z1,z38,z3,z4,z6]),(0,[z117,z0,z1,z3,z4,z39,z6]),(0,[z0,z1,z2,z3,z4,z6,z118]),(0,[z0,z119,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z120,z6]),(0,[z33,z121,z0,z1,z2,z3,z6])],[(0,[z16,z51,z0,z2,z3,z4,z6]),(1,[z14,z1,z2,z15,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z122])],[(0,[z0,z1,z69,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z4,z98,z6]),(1,[z91,z0,z1,z3,z4,z123]),(0,[z124,z0,z1,z2,z4,z11,z6])],[(0,[z0,z1,z2,z3,z4,z125,z6]),(0,[z0,z1,z2,z3,z4,z126,z6]),(1,[z0,z1,z2,z127,z4,z6]),(0,[z128,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z11,z11,z6])],[(0,[z0,z129,z1,z2,z3,z4,z6])],[(0,[z91,z37,z0,z1,z3,z4,z6]),(0,[z0,z2,z29,z3,z130,z4,z6]),(0,[z28,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z131,z3,z4,z6]),(0,[z74,z0,z1,z2,z4,z11,z6])],[(0,[z0,z132,z1,z2,z3,z4,z6])],[(0,[z133,z0,z1,z2,z3,z4,z6]),(0,[z121,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z29,z4,z60,z6]),(0,[z0,z1,z2,z3,z4,z134,z6]),(0,[z135,z0,z1,z2,z4,z11,z6]),(0,[z42,z0,z1,z136,z2,z4,z6]),(0,[z0,z137,z1,z2,z3,z4,z6])]],
   [[(0,[z138,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z139,z4,z6]),(0,[z46,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z140,z2,z3,z6]),(0,[z41,z0,z1,z2,z3,z4,z6]),(0,[z0,z141,z1,z2,z3,z4,z6]),(0,[z0,z1,z142,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z143,z6]),(0,[z144,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z145,z6]),(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z146,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z147,z2,z3,z4,z6]),(0,[z0,z30,z1,z148,z3,z4,z6]),(0,[z0,z1,z2,z149,z4,z11,z6])],[(0,[z0,z150,z1,z2,z3,z4,z6]),(0,[z42,z0,z1,z69,z2,z4,z6]),(1,[z0,z92,z2,z3,z4,z6]),(0,[z42,z0,z1,z71,z2,z4,z6]),(0,[z74,z0,z1,z2,z3,z4,z60]),(0,[z0,z1,z2,z4,z60,z6,z22])],[(0,[z0,z1,z2,z151,z3,z4,z6]),(0,[z0,z1,z2,z3,z152,z4,z6]),(0,[z0,z1,z92,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z153,z6])],[(0,[z133,z0,z1,z2,z154,z4,z6]),(0,[z155,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z156,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z157]),(0,[z0,z1,z158,z2,z3,z4,z6])],[(0,[z17,z0,z159,z2,z3,z4,z6]),(0,[z17,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z70,z4,z11,z6])],[(0,[z0,z1,z2,z3,z154,z4,z6]),(0,[z0,z1,z160,z2,z3,z4,z6]),(0,[z0,z161,z1,z2,z3,z4,z6]),(0,[z162,z0,z1,z2,z3,z4,z6]),(1,[z74,z0,z1,z2,z4,z22])],[(0,[z0,z1,z2,z3,z163,z4,z6]),(0,[z164,z0,z1,z2,z3,z4,z6]),(0,[z0,z165,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z50,z35])]],
   [[(0,[z17,z159,z1,z2,z3,z4,z6]),(0,[z37,z0,z1,z18,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z166,z6]),(1,[z0,z1,z2,z4,z6,z167])],[(0,[z0,z1,z2,z168,z3,z4,z6]),(1,[z0,z1,z2,z169,z4,z6]),(0,[z0,z1,z2,z3,z170,z4,z6]),(1,[z0,z171,z2,z3,z4,z6]),(1,[z0,z1,z2,z172,z11,z6]),(0,[z0,z1,z2,z21,z4,z11,z6])],[(0,[z173,z0,z1,z2,z3,z4,z6]),(0,[z1,z38,z2,z174,z3,z4,z6])],[(0,[z0,z1,z2,z175,z3,z4,z6]),(0,[z176,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z177,z4,z6]),(0,[z178,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z179,z3,z4,z6]),(0,[z42,z0,z1,z180,z2,z4,z6]),(0,[z181,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z182])],[(0,[z0,z1,z2,z3,z183,z4,z6]),(0,[z0,z1,z2,z4,z11,z6,z22]),(0,[z184,z0,z1,z2,z3,z4,z6])],[(0,[z64,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z113,z2,z3,z72,z6]),(0,[z0,z1,z185,z2,z4,z11,z6]),(0,[z0,z1,z2,z21,z3,z4,z60])],[(0,[z0,z1,z2,z3,z4,z186,z6]),(0,[z187,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z188,z2,z3,z4,z6]),(0,[z74,z0,z1,z2,z4,z6,z22])]],
   [[(0,[z117,z37,z1,z2,z3,z4,z6]),(0,[z41,z0,z189,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z190]),(0,[z0,z97,z1,z2,z4,z60,z6]),(0,[z0,z1,z2,z191,z3,z4,z6]),(0,[z0,z1,z2,z21,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z192,z6]),(0,[z0,z96,z82,z2,z3,z4,z6]),(0,[z0,z193,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z194,z3,z4,z6])],[(0,[z0,z1,z71,z2,z4,z11,z6]),(0,[z0,z195,z1,z2,z3,z4,z6])],[(0,[z0,z30,z1,z2,z169,z4,z6]),(0,[z42,z64,z0,z1,z2,z4,z6]),(0,[z0,z196,z1,z2,z3,z4,z6])],[(0,[z0,z197,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z198]),(0,[z0,z1,z199,z2,z3,z4,z6]),(0,[z0,z1,z2,z200,z3,z4,z6]),(0,[z0,z101,z1,z2,z4,z6,z123]),(0,[z0,z1,z2,z201,z3,z4,z6])],[(0,[z0,z119,z38,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z202,z6]),(0,[z0,z1,z203,z2,z3,z4,z6]),(0,[z0,z204,z113,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z205])],[(0,[z206,z0,z1,z2,z3,z4,z6]),(0,[z207,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z208,z3,z4,z6]),(1,[z0,z209,z1,z2,z4,z6]),(0,[z210,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z24,z6,z110]),(0,[z0,z1,z2,z3,z4,z6,z211]),(0,[z0,z1,z212,z2,z3,z4,z6])],[(0,[z213,z0,z1,z2,z3,z4,z6]),(0,[z214,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z159,z1,z215,z3,z4,z6]),(0,[z216,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z180,z2,z3,z4,z39])],[(0,[z217,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z218,z3,z4,z6]),(0,[z0,z1,z2,z4,z11,z6,z219]),(0,[z0,z1,z2,z3,z50,z4,z35])],[(0,[z0,z1,z2,z3,z4,z220,z6]),(0,[z221,z0,z1,z2,z3,z4,z6]),(0,[z0,z222,z1,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z4,z39,z6])],[(0,[z117,z0,z1,z18,z3,z4,z6]),(0,[z223,z42,z0,z1,z2,z4,z6])],[(0,[z0,z1,z224,z2,z3,z4,z6])],[(0,[z225,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z226,z3,z4,z6]),(0,[z0,z1,z2,z227,z3,z4,z6]),(0,[z0,z1,z2,z228,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z229]),(0,[z0,z94,z1,z82,z3,z4,z6]),(0,[z0,z1,z230,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z231]),(0,[z0,z1,z2,z232,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z233,z6]),(0,[z42,z0,z1,z2,z4,z60,z6])],[(0,[z0,z1,z2,z234,z3,z4,z6]),(0,[z28,z0,z2,z18,z3,z4,z6]),(0,[z0,z1,z2,z3,z235,z4,z6]),(0,[z0,z30,z2,z3,z4,z202,z6]),(0,[z0,z1,z2,z236,z3,z4,z6])],[(0,[z237,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z18,z3,z130,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z238]),(0,[z0,z1,z2,z3,z239,z4,z6]),(0,[z0,z1,z113,z3,z4,z72,z6]),(0,[z240,z0,z1,z2,z3,z4,z6]),(0,[z0,z241,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z30,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z3,z4,z6,z242]),(0,[z0,z1,z2,z3,z4,z243,z6])],[(0,[z0,z1,z2,z244,z3,z4,z6]),(0,[z117,z91,z0,z1,z3,z4,z6]),(0,[z121,z53,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z245]),(0,[z0,z1,z2,z3,z246,z4,z6]),(0,[z0,z1,z2,z247,z3,z4,z6]),(0,[z0,z1,z2,z248,z3,z4,z6]),(1,[z0,z101,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z249])],[(0,[z0,z250,z1,z2,z3,z4,z6]),(0,[z48,z0,z1,z2,z100,z3,z6])],[(0,[z0,z1,z2,z3,z4,z10,z6]),(0,[z42,z9,z0,z1,z2,z4,z6]),(0,[z42,z0,z94,z1,z2,z4,z6]),(0,[z0,z1,z2,z251,z3,z4,z6]),(0,[z0,z1,z2,z50,z4,z11,z6])],[(0,[z51,z0,z159,z2,z3,z4,z6]),(0,[z51,z0,z1,z2,z4,z11,z6]),(0,[z0,z159,z56,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z252,z6]),(0,[z0,z1,z2,z3,z4,z6,z253]),(0,[z0,z1,z2,z3,z4,z254,z6]),(0,[z255,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z256,z6]),(0,[z0,z1,z71,z2,z172,z3,z6]),(0,[z0,z1,z2,z3,z4,z6,z257]),(0,[z0,z1,z2,z258,z3,z4,z6])],[(0,[z0,z259,z1,z2,z3,z4,z6]),(0,[z0,z56,z1,z2,z3,z4,z110]),(0,[z0,z1,z2,z3,z260,z4,z6]),(1,[z0,z1,z2,z50,z11,z6])],[(0,[z0,z1,z2,z3,z4,z6,z261]),(0,[z0,z1,z2,z262,z3,z4,z6]),(0,[z0,z209,z1,z2,z4,z6,z107]),(0,[z0,z263,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z264,z6]),(0,[z0,z1,z2,z265,z3,z4,z6]),(1,[z0,z1,z2,z227,z4,z6]),(1,[z0,z1,z2,z4,z266,z6]),(0,[z0,z1,z2,z3,z4,z267,z6]),(0,[z33,z0,z1,z2,z3,z50,z6]),(0,[z0,z1,z2,z268,z3,z4,z6])]],
   [[(0,[z269,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z11,z6,z110]),(0,[z0,z1,z2,z32,z3,z4,z6]),(0,[z0,z1,z2,z3,z270,z4,z6])],[(0,[z0,z1,z2,z271,z3,z4,z6]),(0,[z0,z1,z2,z272,z3,z4,z6]),(0,[z91,z0,z1,z3,z4,z6,z123]),(0,[z0,z1,z2,z273,z3,z4,z6])],[(0,[z53,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z274,z3,z4,z6]),(1,[z0,z1,z2,z275,z3,z6]),(1,[z0,z132,z2,z3,z4,z6]),(0,[z0,z276,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z277]),(0,[z0,z278,z1,z2,z3,z4,z6]),(0,[z0,z279,z1,z2,z100,z4,z6])],[(0,[z0,z280,z2,z3,z4,z6,z110]),(0,[z281,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z62,z4,z54,z6]),(0,[z0,z1,z2,z3,z4,z6,z107]),(0,[z91,z0,z1,z2,z3,z4,z123])],[(0,[z42,z133,z0,z1,z2,z4,z6])],[(0,[z0,z282,z1,z2,z3,z4,z6]),(0,[z0,z283,z1,z2,z3,z4,z6]),(0,[z0,z284,z1,z2,z3,z4,z6]),(0,[z285,z0,z1,z2,z3,z4,z6]),(1,[z0,z97,z1,z4,z98,z6]),(0,[z0,z1,z2,z4,z233,z11,z6]),(0,[z42,z42,z0,z1,z2,z4,z6]),(0,[z286,z0,z1,z2,z3,z4,z6])],[(0,[z133,z0,z1,z2,z15,z4,z6]),(0,[z0,z96,z2,z3,z4,z202,z6]),(0,[z0,z1,z2,z3,z287,z4,z6]),(0,[z0,z1,z2,z3,z288,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z167]),(0,[z90,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z3,z4,z35,z6])]],
   [[(0,[z289,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z290,z4,z6]),(0,[z0,z94,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z291,z3,z4,z6]),(0,[z0,z1,z2,z3,z169,z4,z6]),(0,[z0,z56,z1,z2,z4,z11,z6]),(0,[z0,z97,z1,z2,z4,z98,z6]),(0,[z0,z1,z2,z3,z4,z6,z34])],[(0,[z0,z1,z2,z62,z4,z11,z6]),(0,[z0,z1,z2,z18,z4,z11,z6]),(0,[z0,z96,z1,z2,z4,z11,z6]),(0,[z292,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z293,z3,z4,z6]),(0,[z0,z294,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z295]),(0,[z33,z0,z1,z2,z3,z4,z35])],[(0,[z0,z1,z2,z3,z4,z296,z6]),(0,[z0,z1,z2,z62,z4,z125,z6]),(0,[z0,z1,z2,z3,z297,z4,z6]),(0,[z298,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z299,z3,z4,z6]),(0,[z0,z1,z2,z3,z149,z4,z6])],[(0,[z0,z1,z2,z3,z300,z4,z6]),(0,[z0,z301,z1,z2,z3,z4,z6]),(0,[z0,z1,z113,z2,z4,z11,z6]),(1,[z0,z1,z2,z100,z11,z6])],[(0,[z302,z0,z1,z2,z3,z4,z6]),(0,[z0,z303,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z304,z4,z6]),(0,[z305,z0,z1,z2,z3,z4,z6])],[(0,[z14,z1,z2,z15,z3,z4,z6]),(0,[z42,z0,z1,z2,z4,z54,z6]),(0,[z42,z0,z30,z1,z2,z4,z6]),(0,[z42,z0,z306,z1,z2,z4,z6])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(0,[z307,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z308,z6]),(0,[z0,z1,z69,z2,z4,z11,z6]),(0,[z0,z1,z113,z2,z309,z4,z6]),(0,[z42,z0,z1,z113,z2,z4,z6]),(0,[z0,z1,z2,z310,z3,z4,z6]),(0,[z0,z1,z2,z311,z3,z4,z6])],[(0,[z312,z0,z1,z2,z3,z4,z6]),(0,[z0,z313,z1,z2,z3,z4,z6]),(0,[z314,z0,z1,z2,z3,z4,z6])]],
   [[(1,[z121,z1,z2,z3,z62,z6]),(0,[z0,z1,z2,z315,z3,z4,z6]),(1,[z0,z96,z82,z3,z4,z6])],[(0,[z28,z0,z96,z2,z3,z4,z6]),(0,[z0,z2,z3,z316,z4,z202,z6]),(0,[z0,z1,z2,z3,z4,z115,z6]),(0,[z42,z0,z1,z2,z3,z11,z6]),(0,[z317,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z215,z3,z4,z6]),(0,[z0,z1,z2,z130,z4,z11,z6]),(0,[z0,z318,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z4,z11,z6]),(0,[z0,z1,z2,z3,z75,z4,z6])],[(0,[z133,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z3,z4,z319,z6]),(0,[z53,z0,z1,z2,z227,z4,z6]),(0,[z0,z1,z2,z320,z3,z4,z6])],[(0,[z0,z321,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z0,z1,z2,z322,z3,z4,z6]),(0,[z41,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z323,z2,z3,z4,z6]),(0,[z324,z0,z1,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z70,z4,z6])],[(0,[z0,z1,z325,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z326,z6]),(0,[z327,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z11,z6]),(0,[z328,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z329,z4,z6]),(0,[z0,z209,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z330]),(0,[z42,z0,z1,z2,z4,z24,z6]),(0,[z0,z1,z2,z3,z50,z35,z6])],[(1,[z121,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z3,z4,z331,z6])]],
   [[(0,[z66,z0,z1,z2,z3,z4,z6])],[(0,[z17,z0,z96,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z332]),(0,[z333,z0,z1,z2,z3,z4,z6]),(0,[z334,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z335,z2,z3,z4,z6])],[],[(0,[z0,z336,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z337,z6]),(0,[z0,z1,z2,z3,z4,z338,z6]),(0,[z26,z0,z1,z2,z3,z6,z107]),(0,[z0,z1,z2,z339,z3,z4,z6]),(0,[z0,z1,z180,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z11,z340,z6]),(0,[z0,z1,z2,z3,z4,z341,z6])],[(1,[z0,z94,z18,z3,z4,z6]),(0,[z0,z30,z1,z2,z111,z4,z6]),(0,[z0,z1,z2,z3,z342,z4,z6]),(0,[z0,z1,z2,z4,z6,z167,z123])],[(0,[z51,z0,z2,z18,z3,z4,z6]),(0,[z0,z1,z343,z2,z3,z4,z6]),(0,[z0,z344,z1,z2,z3,z4,z6]),(0,[z0,z1,z148,z2,z3,z4,z6]),(0,[z0,z1,z345,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z346,z6])],[(0,[z51,z0,z2,z3,z4,z24,z6]),(0,[z0,z1,z2,z154,z4,z11,z6]),(1,[z0,z1,z2,z347,z4,z6]),(1,[z0,z2,z3,z4,z6,z348]),(0,[z0,z1,z2,z349,z3,z4,z6]),(0,[z350,z0,z1,z2,z3,z4,z6]),(0,[z351,z0,z1,z2,z3,z4,z6])],[(0,[z0,z159,z2,z3,z4,z6,z110]),(0,[z117,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z348]),(0,[z0,z97,z1,z69,z3,z4,z6]),(0,[z0,z1,z2,z309,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z352])]],
   [[(0,[z353,z0,z1,z2,z3,z4,z6]),(0,[z354,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z355,z3,z4,z6]),(0,[z121,z0,z1,z71,z2,z3,z6]),(0,[z356,z0,z1,z3,z4,z6,z107]),(0,[z0,z1,z2,z4,z266,z6,z107]),(0,[z16,z0,z1,z2,z3,z4,z24]),(0,[z16,z42,z0,z1,z2,z4,z6])],[(0,[z357,z0,z1,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z3,z4,z6])],[(0,[z0,z358,z1,z2,z3,z4,z6]),(0,[z64,z0,z96,z2,z3,z4,z6]),(0,[z0,z1,z2,z359,z3,z4,z6]),(1,[z0,z1,z2,z3,z143,z6]),(0,[z360,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z100,z3,z4,z72,z6]),(0,[z361,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z362,z3,z4,z6])],[(1,[z0,z1,z2,z4,z363,z6]),(0,[z0,z1,z2,z3,z84,z4,z6]),(0,[z0,z1,z2,z3,z50,z11,z6]),(0,[z0,z364,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z4,z6]),(0,[z0,z82,z2,z18,z3,z4,z6]),(0,[z0,z193,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z3,z4,z365,z6]),(0,[z0,z1,z366,z2,z3,z4,z6]),(1,[z0,z1,z2,z72,z11,z6]),(0,[z0,z1,z2,z367,z3,z4,z6]),(0,[z0,z1,z368,z2,z3,z4,z6])],[(0,[z0,z1,z2,z369,z3,z4,z6]),(0,[z370,z0,z1,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z154,z4,z6]),(0,[z14,z74,z0,z1,z2,z4,z6]),(0,[z0,z1,z371,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z266,z6])],[(0,[z37,z0,z1,z2,z3,z4,z6]),(0,[z372,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z373,z6]),(0,[z0,z1,z2,z3,z4,z374,z6]),(0,[z0,z1,z2,z375,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z376]),(0,[z0,z1,z2,z3,z4,z6,z22])]],
   [[(0,[z0,z1,z2,z377,z3,z4,z6]),(0,[z378,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z379,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z11,z60,z6])],[(0,[z0,z94,z2,z18,z3,z4,z6]),(0,[z0,z56,z2,z18,z3,z4,z6]),(0,[z380,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z316,z4,z381,z6]),(0,[z382,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z383,z3,z4,z6]),(0,[z384,z0,z1,z2,z3,z4,z6]),(0,[z385,z0,z1,z2,z3,z4,z6]),(0,[z28,z0,z1,z2,z130,z4,z6]),(0,[z74,z0,z1,z2,z130,z4,z6]),(0,[z0,z56,z2,z3,z4,z24,z6]),(0,[z0,z1,z2,z3,z4,z386,z6]),(0,[z0,z387,z1,z2,z3,z4,z6]),(0,[z33,z0,z1,z2,z388,z4,z6])],[(0,[z0,z389,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z50,z4,z34])],[(0,[z0,z97,z390,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z391,z4,z6]),(0,[z16,z17,z0,z2,z3,z4,z6]),(0,[z28,z0,z193,z2,z3,z4,z6]),(0,[z16,z0,z56,z2,z3,z4,z6]),(0,[z74,z0,z97,z1,z2,z4,z6])],[(0,[z33,z53,z0,z1,z2,z3,z6]),(1,[z0,z1,z2,z4,z381,z6])],[(0,[z392,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z393,z4,z6]),(0,[z28,z0,z1,z2,z29,z4,z6]),(0,[z74,z0,z1,z2,z29,z4,z6]),(0,[z64,z0,z1,z71,z2,z3,z6]),(0,[z0,z97,z1,z2,z3,z394,z6]),(0,[z0,z1,z2,z100,z3,z11,z6])]],
   [[(0,[z395,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z40,z6]),(0,[z356,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z396,z6]),(0,[z0,z56,z1,z2,z127,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z397]),(0,[z0,z1,z2,z3,z398,z4,z6]),(1,[z16,z0,z2,z3,z4,z110]),(0,[z399,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z400,z6]),(0,[z33,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z401,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z402,z6]),(0,[z0,z1,z2,z403,z3,z4,z6]),(0,[z91,z0,z1,z180,z3,z4,z6]),(0,[z42,z0,z1,z2,z21,z4,z6]),(0,[z0,z404,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z4,z76,z6])],[(0,[z0,z1,z405,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z219])],[(0,[z0,z1,z2,z3,z4,z406,z6]),(0,[z0,z407,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z408,z6]),(0,[z0,z1,z2,z3,z50,z4,z6])],[(0,[z42,z0,z1,z2,z4,z202,z6])],[(0,[z0,z1,z409,z2,z3,z4,z6]),(0,[z410,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z411,z3,z4,z6]),(0,[z0,z412,z1,z2,z3,z4,z6])],[(0,[z42,z53,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z413,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z414]),(0,[z124,z42,z0,z1,z2,z4,z6])],[(0,[z9,z0,z1,z2,z3,z4,z107]),(0,[z0,z96,z56,z2,z3,z4,z6]),(0,[z33,z0,z1,z2,z401,z4,z6])],[(0,[z415,z0,z1,z2,z3,z4,z6]),(0,[z117,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z416,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z417]),(0,[z42,z0,z1,z188,z2,z4,z6]),(0,[z418,z0,z1,z2,z3,z4,z6])],[(0,[z121,z0,z1,z2,z3,z54,z6]),(0,[z48,z0,z1,z18,z3,z4,z6]),(0,[z42,z0,z1,z82,z2,z4,z6]),(1,[z0,z1,z419,z3,z4,z6]),(0,[z0,z420,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z421,z4,z6]),(0,[z0,z1,z2,z422,z3,z4,z6])],[(0,[z0,z38,z2,z423,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z424,z6]),(0,[z121,z0,z1,z2,z3,z62,z6]),(0,[z26,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z425,z2,z3,z4,z6]),(0,[z0,z1,z2,z275,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z72,z6])],[(0,[z0,z1,z2,z3,z6,z8,z107]),(1,[z0,z30,z2,z3,z202,z6]),(0,[z0,z1,z2,z3,z4,z426,z6]),(0,[z0,z1,z2,z3,z4,z427,z6])],[(0,[z0,z1,z2,z174,z3,z4,z6]),(0,[z428,z0,z1,z2,z3,z4,z6]),(0,[z429,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z430,z2,z3,z4,z6]),(0,[z0,z1,z2,z100,z3,z4,z6])]],
   [[(0,[z431,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z432,z6]),(0,[z0,z1,z2,z3,z4,z394,z6]),(0,[z42,z0,z1,z2,z4,z6,z123])],[(0,[z0,z30,z1,z71,z2,z3,z6]),(0,[z0,z1,z2,z3,z433,z4,z6]),(0,[z0,z1,z434,z2,z3,z4,z6])],[(0,[z0,z1,z2,z435,z3,z4,z6]),(0,[z0,z1,z2,z3,z436,z4,z6]),(0,[z181,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z110]),(0,[z0,z1,z2,z3,z4,z437,z6])],[(0,[z0,z1,z2,z3,z4,z438,z6]),(0,[z17,z0,z280,z2,z3,z4,z6]),(0,[z42,z0,z159,z1,z2,z4,z6]),(0,[z439,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z3,z4,z6,z190]),(0,[z42,z0,z1,z2,z4,z10,z6]),(0,[z0,z96,z1,z18,z3,z4,z6]),(0,[z0,z1,z440,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z441]),(0,[z33,z0,z1,z2,z3,z4,z34])],[(0,[z0,z1,z2,z442,z3,z4,z6]),(1,[z42,z0,z1,z2,z11,z6])],[(1,[z356,z0,z1,z3,z4,z6]),(0,[z0,z1,z443,z2,z3,z4,z6]),(0,[z0,z30,z1,z419,z3,z4,z6]),(1,[z0,z1,z2,z444,z4,z6]),(0,[z0,z1,z2,z445,z3,z4,z6]),(0,[z91,z42,z0,z1,z2,z4,z6]),(0,[z0,z446,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z447,z6]),(0,[z448,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z140,z2,z15,z3,z6]),(0,[z0,z1,z2,z3,z4,z449,z6]),(0,[z0,z1,z2,z29,z3,z4,z6]),(0,[z0,z1,z2,z450,z3,z4,z6]),(0,[z298,z0,z1,z2,z4,z11,z6])],[(0,[z451,z0,z1,z2,z3,z4,z6]),(0,[z0,z452,z1,z2,z3,z4,z6]),(0,[z0,z453,z1,z2,z3,z4,z6]),(0,[z0,z1,z113,z2,z100,z3,z6])]],
   [[(0,[z454,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z455,z3,z4,z6]),(0,[z0,z1,z2,z4,z11,z98,z6])],[(0,[z0,z1,z456,z2,z3,z4,z6]),(1,[z117,z1,z174,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z457,z6]),(0,[z0,z1,z2,z3,z4,z6,z458])],[(0,[z51,z1,z280,z2,z3,z4,z6]),(0,[z459,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z140,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z460,z4,z6]),(0,[z0,z97,z1,z2,z70,z4,z6])],[(0,[z53,z0,z1,z71,z2,z3,z6]),(1,[z0,z461,z2,z3,z4,z6]),(0,[z462,z0,z1,z2,z3,z4,z6]),(1,[z0,z30,z1,z2,z11,z6]),(0,[z314,z0,z1,z2,z4,z11,z6]),(0,[z463,z42,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z3,z464,z4,z6]),(0,[z0,z1,z2,z3,z465,z4,z6]),(0,[z0,z1,z2,z466,z3,z4,z6]),(0,[z42,z0,z1,z2,z4,z6,z107]),(0,[z0,z1,z2,z3,z72,z11,z6]),(0,[z33,z0,z1,z2,z3,z4,z6])],[(0,[z0,z159,z1,z2,z3,z4,z6]),(0,[z467,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z468]),(0,[z0,z1,z2,z469,z3,z4,z6]),(0,[z64,z0,z2,z3,z316,z4,z6]),(1,[z0,z1,z2,z388,z4,z6]),(0,[z0,z470,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z471,z3,z4,z6])],[(0,[z0,z1,z2,z15,z3,z4,z6]),(0,[z472,z0,z1,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z62,z4,z6])],[(0,[z473,z0,z1,z2,z3,z4,z6]),(1,[z0,z2,z423,z3,z4,z6]),(0,[z42,z0,z1,z2,z4,z35,z6])]],
   [[(0,[z37,z0,z1,z82,z3,z4,z6]),(0,[z0,z1,z2,z423,z3,z4,z6]),(0,[z16,z0,z2,z3,z4,z6,z110]),(0,[z42,z0,z1,z2,z4,z6,z34]),(0,[z0,z1,z2,z3,z4,z6,z474])],[(0,[z37,z0,z1,z174,z3,z4,z6]),(0,[z42,z0,z1,z2,z15,z4,z6]),(0,[z0,z1,z475,z2,z3,z4,z6]),(0,[z223,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z476,z2,z3,z4,z6])],[(0,[z477,z0,z1,z2,z3,z4,z6]),(0,[z478,z0,z1,z2,z3,z4,z6]),(0,[z479,z0,z1,z2,z3,z4,z6]),(0,[z480,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z481,z4,z6]),(0,[z74,z0,z1,z69,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z482])],[],[(0,[z483,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z0,z2,z3,z4,z6,z348,z107]),(1,[z42,z0,z1,z2,z4,z6])],[(0,[z0,z1,z280,z2,z3,z4,z6]),(0,[z0,z1,z484,z2,z3,z4,z6]),(0,[z485,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z10,z6,z107]),(0,[z0,z1,z2,z3,z4,z6,z486]),(0,[z0,z1,z2,z3,z4,z487,z6])],[(0,[z0,z1,z488,z2,z3,z4,z6]),(0,[z489,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z316,z4,z6])],[(0,[z0,z1,z490,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z491]),(0,[z0,z1,z2,z127,z3,z4,z6]),(0,[z0,z97,z1,z2,z3,z4,z6]),(0,[z0,z279,z1,z2,z3,z4,z6]),(0,[z0,z1,z180,z2,z4,z11,z6])]],
   [[(0,[z0,z1,z2,z492,z3,z4,z6]),(0,[z0,z1,z493,z2,z3,z4,z6]),(0,[z0,z1,z494,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z495,z4,z6])],[(0,[z0,z1,z2,z496,z3,z4,z6]),(0,[z0,z1,z2,z15,z3,z40,z6]),(1,[z0,z1,z180,z3,z4,z39])],[(0,[z0,z497,z1,z2,z3,z4,z6]),(0,[z0,z1,z70,z3,z4,z98,z6]),(0,[z498,z42,z0,z1,z2,z4,z6])],[(1,[z41,z1,z2,z3,z4,z107]),(0,[z499,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z500,z2,z3,z4,z6]),(1,[z48,z0,z1,z100,z3,z6])],[(0,[z0,z96,z2,z3,z4,z6,z110]),(0,[z0,z1,z2,z3,z501,z4,z6]),(0,[z0,z1,z2,z502,z3,z4,z6]),(1,[z0,z1,z2,z401,z4,z6])],[(0,[z0,z1,z2,z3,z4,z503,z6]),(0,[z0,z1,z2,z504,z3,z4,z6]),(1,[z133,z1,z2,z154,z4,z6]),(0,[z0,z1,z505,z2,z3,z4,z6]),(0,[z0,z1,z2,z506,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z340,z6]),(0,[z0,z1,z507,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z508,z6]),(0,[z42,z0,z1,z2,z4,z11,z6]),(0,[z509,z0,z1,z2,z3,z4,z6])],[(0,[z14,z0,z1,z2,z4,z60,z6]),(0,[z0,z1,z2,z3,z4,z6,z510]),(0,[z511,z0,z1,z2,z3,z4,z6])],[(0,[z0,z512,z1,z2,z62,z4,z6]),(0,[z0,z513,z1,z2,z3,z4,z6]),(0,[z0,z1,z69,z70,z3,z4,z6]),(1,[z0,z1,z2,z11,z6,z34]),(0,[z0,z1,z2,z3,z4,z6,z514])]],
   [[(0,[z42,z0,z1,z2,z174,z4,z6]),(0,[z0,z515,z1,z2,z3,z4,z6]),(1,[z0,z278,z1,z2,z4,z6]),(0,[z91,z0,z1,z2,z3,z4,z6]),(1,[z42,z0,z1,z71,z2,z6]),(0,[z0,z1,z2,z516,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z517])],[(0,[z518,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z519]),(0,[z520,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z521,z3,z4,z6]),(0,[z0,z1,z71,z2,z3,z50,z6])],[(0,[z0,z1,z522,z2,z3,z4,z6]),(0,[z0,z523,z1,z2,z3,z4,z6])],[(0,[z0,z1,z524,z2,z3,z4,z6]),(0,[z0,z159,z1,z490,z3,z4,z6]),(0,[z117,z0,z1,z82,z3,z4,z6]),(0,[z37,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z3,z4,z6,z525]),(0,[z0,z1,z69,z2,z4,z60,z6]),(0,[z0,z1,z2,z172,z3,z11,z6]),(0,[z0,z1,z2,z375,z4,z11,z6])],[(0,[z117,z0,z1,z174,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z526,z6]),(0,[z0,z1,z527,z2,z3,z4,z6]),(0,[z528,z0,z1,z2,z3,z4,z6]),(0,[z529,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z530,z4,z6]),(0,[z0,z1,z2,z3,z4,z531,z6])],[(0,[z532,z0,z1,z2,z3,z4,z6]),(0,[z533,z0,z1,z2,z3,z4,z6])],[(0,[z534,z0,z1,z2,z3,z4,z6]),(0,[z53,z0,z1,z2,z3,z54,z6]),(0,[z0,z1,z535,z2,z3,z4,z6]),(0,[z0,z1,z2,z536,z3,z4,z6])],[(0,[z53,z0,z1,z2,z3,z62,z6]),(0,[z0,z1,z537,z2,z3,z4,z6]),(0,[z48,z42,z0,z1,z2,z4,z6])]],
   [[(0,[z133,z0,z1,z2,z4,z60,z6]),(1,[z0,z512,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z11,z39,z6]),(0,[z0,z1,z538,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z539]),(0,[z0,z1,z71,z2,z100,z3,z6])],[(0,[z540,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z541,z6]),(0,[z0,z1,z2,z3,z130,z4,z6]),(0,[z542,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z543,z4,z6]),(0,[z0,z1,z544,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z60,z6])],[(0,[z0,z1,z2,z3,z545,z4,z6])],[(0,[z0,z1,z2,z3,z4,z546,z6]),(0,[z0,z1,z2,z3,z4,z547,z6]),(1,[z64,z0,z1,z2,z11,z6]),(0,[z16,z0,z1,z2,z3,z4,z110]),(0,[z0,z1,z2,z3,z4,z6,z548]),(0,[z74,z0,z1,z2,z3,z243,z6]),(0,[z74,z0,z1,z2,z3,z4,z22])],[(0,[z0,z549,z1,z2,z3,z4,z6]),(1,[z53,z1,z2,z3,z54,z6]),(0,[z0,z1,z2,z550,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z551,z6]),(1,[z0,z1,z69,z70,z4,z6]),(0,[z0,z1,z2,z100,z288,z4,z6]),(0,[z42,z0,z1,z2,z4,z4,z6])],[(0,[z0,z1,z2,z552,z3,z4,z6]),(0,[z553,z0,z1,z2,z3,z4,z6]),(0,[z0,z56,z1,z2,z3,z4,z24])],[(1,[z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z554,z6]),(0,[z0,z1,z555,z2,z3,z4,z6]),(0,[z14,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z8]),(0,[z28,z0,z2,z29,z3,z4,z6]),(0,[z0,z1,z2,z556,z3,z4,z6]),(0,[z42,z0,z1,z2,z4,z6,z22])]],
   [[(0,[z0,z1,z557,z2,z3,z4,z6]),(0,[z558,z0,z1,z2,z3,z4,z6])],[(0,[z559,z0,z1,z2,z3,z4,z6]),(0,[z0,z560,z1,z2,z3,z4,z6])],[(0,[z0,z1,z561,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z562,z4,z6]),(0,[z64,z0,z1,z2,z3,z202,z6]),(0,[z0,z1,z2,z3,z4,z6,z563]),(0,[z33,z0,z1,z2,z3,z6,z34])],[(0,[z564,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z15,z3,z154,z4,z6]),(0,[z565,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z11,z6,z123]),(0,[z0,z1,z2,z172,z3,z4,z6]),(0,[z42,z0,z263,z1,z2,z4,z6]),(0,[z66,z0,z1,z2,z50,z4,z6])],[(0,[z0,z1,z3,z4,z6,z190,z107]),(0,[z9,z0,z1,z2,z3,z4,z10]),(0,[z0,z1,z2,z566,z3,z4,z6]),(1,[z64,z0,z2,z3,z316,z6])],[(0,[z53,z0,z1,z2,z347,z4,z6]),(1,[z53,z0,z1,z2,z11,z6]),(0,[z0,z567,z1,z2,z3,z4,z6]),(0,[z0,z512,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z568,z4,z6]),(0,[z0,z1,z2,z569,z3,z4,z6]),(0,[z498,z0,z1,z2,z3,z4,z6])],[(0,[z117,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z2,z3,z570,z4,z6]),(1,[z0,z279,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z571])],[]],
   [[(0,[z0,z1,z2,z3,z572,z4,z6]),(1,[z0,z204,z2,z3,z4,z6]),(0,[z91,z0,z1,z2,z3,z4,z39]),(0,[z573,z0,z1,z2,z3,z4,z6])],[(0,[z574,z0,z1,z2,z3,z4,z6]),(0,[z575,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z111,z3,z4,z6]),(0,[z0,z1,z2,z21,z4,z60,z6])],[(0,[z0,z1,z2,z174,z4,z11,z6]),(0,[z0,z576,z1,z2,z3,z4,z6]),(0,[z0,z2,z18,z3,z4,z202,z6]),(0,[z0,z193,z1,z2,z130,z4,z6])],[(0,[z51,z0,z96,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z577,z6]),(0,[z0,z1,z2,z100,z4,z11,z6])],[(0,[z578,z0,z1,z2,z3,z4,z6]),(0,[z579,z0,z1,z2,z3,z4,z6]),(0,[z0,z171,z1,z2,z3,z4,z6]),(0,[z0,z1,z180,z2,z3,z4,z123]),(0,[z0,z1,z136,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z580,z4,z6]),(0,[z74,z133,z0,z1,z2,z4,z6]),(0,[z121,z0,z1,z2,z3,z35,z6]),(0,[z0,z581,z1,z2,z3,z4,z6])],[(0,[z0,z96,z94,z2,z3,z4,z6]),(0,[z28,z42,z0,z1,z2,z4,z6]),(0,[z582,z0,z1,z2,z3,z4,z6]),(0,[z16,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z583,z4,z6]),(0,[z0,z97,z1,z2,z3,z530,z6]),(0,[z48,z0,z1,z113,z3,z4,z6]),(0,[z74,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z584,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z585]),(1,[z0,z189,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z11,z6,z107]),(0,[z42,z0,z96,z1,z2,z4,z6]),(0,[z0,z193,z1,z2,z29,z4,z6]),(0,[z0,z1,z2,z586,z3,z4,z6]),(0,[z587,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z79])]],
   [[(0,[z121,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z189,z2,z3,z4,z6]),(0,[z41,z0,z1,z2,z3,z4,z10]),(0,[z0,z1,z588,z2,z3,z4,z6]),(0,[z0,z1,z2,z589,z3,z4,z6]),(0,[z0,z278,z1,z2,z316,z4,z6]),(0,[z0,z1,z2,z3,z4,z590,z6])],[(0,[z164,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z89,z6])],[(0,[z0,z1,z2,z591,z3,z4,z6]),(0,[z0,z1,z2,z29,z4,z11,z6]),(0,[z0,z1,z2,z3,z4,z592,z6]),(0,[z48,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z113,z3,z72,z6])],[(0,[z593,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z594,z6]),(0,[z0,z1,z2,z3,z4,z595,z6]),(0,[z0,z1,z69,z2,z4,z98,z6])],[(0,[z0,z1,z596,z2,z3,z4,z6]),(0,[z0,z96,z2,z3,z130,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z597]),(0,[z0,z30,z1,z2,z3,z202,z6]),(0,[z0,z132,z97,z2,z3,z4,z6]),(0,[z598,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z113,z2,z4,z363,z6]),(0,[z42,z0,z1,z2,z4,z72,z6])],[(1,[z0,z1,z490,z3,z4,z6]),(0,[z0,z94,z1,z18,z3,z4,z6]),(0,[z0,z1,z2,z3,z599,z4,z6]),(0,[z0,z1,z600,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z243,z6])],[(0,[z0,z1,z38,z2,z4,z11,z6]),(0,[z601,z0,z1,z2,z3,z4,z6])],[(0,[z42,z37,z0,z1,z2,z4,z6]),(0,[z0,z1,z602,z2,z3,z4,z6]),(1,[z0,z390,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z603,z6]),(0,[z42,z0,z1,z2,z258,z4,z6]),(0,[z184,z42,z0,z1,z2,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z604]),(0,[z0,z1,z2,z3,z347,z4,z6]),(0,[z41,z0,z1,z2,z3,z4,z107]),(0,[z0,z1,z2,z3,z4,z6,z605]),(0,[z64,z0,z1,z2,z3,z316,z6]),(0,[z0,z1,z390,z2,z3,z4,z6]),(0,[z0,z606,z1,z2,z3,z4,z6]),(0,[z33,z0,z1,z2,z4,z11,z6]),(0,[z607,z0,z1,z2,z3,z4,z6])],[(0,[z0,z159,z1,z2,z4,z11,z6]),(0,[z9,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z608,z4,z6]),(0,[z0,z1,z2,z15,z4,z11,z6]),(0,[z42,z0,z1,z2,z4,z6,z110]),(1,[z0,z1,z2,z3,z394,z6]),(0,[z0,z1,z2,z3,z4,z98,z6]),(0,[z0,z1,z2,z609,z3,z4,z6]),(0,[z0,z1,z2,z3,z610,z4,z6])],[(0,[z0,z1,z2,z3,z4,z611,z6]),(0,[z121,z0,z1,z2,z3,z11,z6]),(0,[z0,z1,z18,z3,z4,z72,z6]),(0,[z612,z0,z1,z2,z3,z4,z6])],[(0,[z613,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z82,z2,z3,z4,z6]),(1,[z0,z1,z148,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z614,z6]),(0,[z0,z1,z2,z4,z11,z24,z6]),(0,[z0,z1,z2,z4,z72,z11,z6]),(0,[z0,z306,z1,z2,z3,z4,z6])],[(0,[z0,z1,z38,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z615]),(0,[z0,z616,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z617]),(0,[z618,z0,z1,z2,z3,z4,z6])],[(0,[z619,z0,z1,z2,z3,z4,z6]),(0,[z0,z204,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z363,z6]),(0,[z0,z1,z2,z4,z11,z120,z6]),(0,[z477,z0,z1,z2,z4,z11,z6])],[(0,[z14,z0,z1,z2,z154,z4,z6]),(0,[z0,z1,z2,z620,z3,z4,z6]),(0,[z91,z0,z171,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z621,z3,z4,z6])],[(0,[z0,z1,z280,z2,z4,z11,z6]),(0,[z622,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z71,z2,z3,z6,z34])],[(1,[z51,z280,z2,z3,z4,z6]),(0,[z0,z623,z1,z2,z3,z4,z6]),(0,[z0,z1,z624,z2,z3,z4,z6])],[(0,[z0,z625,z1,z2,z3,z4,z6]),(0,[z121,z1,z2,z3,z62,z4,z6]),(0,[z0,z97,z1,z2,z4,z11,z6]),(0,[z626,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z627])],[(0,[z0,z1,z2,z3,z628,z4,z6]),(1,[z0,z193,z2,z130,z4,z6]),(0,[z0,z1,z2,z3,z4,z629,z6]),(0,[z0,z1,z2,z3,z630,z4,z6])],[(0,[z0,z1,z2,z3,z4,z631,z6]),(0,[z632,z0,z1,z2,z3,z4,z6])],[(0,[z124,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z633,z4,z6]),(0,[z0,z1,z2,z3,z4,z634,z6]),(1,[z0,z1,z2,z3,z530,z6]),(0,[z635,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z636,z3,z4,z6]),(1,[z499,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z637,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z638]),(0,[z42,z0,z1,z280,z2,z4,z6]),(0,[z0,z1,z639,z2,z3,z4,z6]),(0,[z0,z1,z2,z640,z3,z4,z6]),(0,[z641,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z381,z6]),(0,[z642,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z643,z3,z4,z6]),(0,[z28,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z644]),(0,[z48,z0,z1,z2,z3,z72,z6]),(0,[z74,z0,z1,z2,z3,z4,z6])],[(0,[z0,z30,z1,z2,z3,z316,z6]),(0,[z64,z0,z1,z2,z3,z11,z6]),(0,[z0,z1,z2,z645,z3,z4,z6])],[(0,[z0,z646,z1,z2,z3,z4,z6]),(0,[z0,z647,z1,z2,z3,z4,z6]),(0,[z121,z0,z1,z2,z3,z4,z6]),(0,[z42,z0,z193,z1,z2,z4,z6]),(0,[z135,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z75,z6])],[(0,[z0,z1,z2,z3,z648,z4,z6]),(0,[z0,z1,z2,z3,z649,z4,z6]),(0,[z91,z0,z1,z2,z4,z11,z6]),(0,[z0,z1,z3,z4,z39,z6,z123]),(0,[z0,z1,z650,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z76,z6])],[(0,[z51,z17,z1,z2,z3,z4,z6]),(0,[z651,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z652]),(0,[z0,z1,z2,z419,z3,z4,z6]),(1,[z0,z1,z2,z288,z4,z6]),(0,[z0,z1,z653,z2,z3,z4,z6])],[(0,[z0,z1,z2,z275,z29,z3,z6]),(0,[z42,z0,z1,z2,z316,z4,z6]),(0,[z0,z1,z2,z654,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z655,z6])],[(0,[z0,z1,z2,z656,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z657])]],
   [[(0,[z159,z1,z280,z2,z3,z4,z6]),(0,[z0,z1,z2,z658,z3,z4,z6]),(0,[z0,z193,z2,z3,z130,z4,z6]),(0,[z0,z659,z1,z2,z3,z4,z6]),(0,[z660,z0,z1,z2,z3,z4,z6])],[(0,[z17,z0,z1,z2,z3,z4,z6]),(0,[z0,z461,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z661,z6]),(0,[z0,z1,z2,z70,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z662])],[(0,[z0,z56,z1,z2,z444,z4,z6])],[(0,[z0,z1,z2,z3,z4,z663,z6]),(0,[z42,z0,z1,z2,z172,z4,z6])],[],[(0,[z51,z0,z280,z2,z3,z4,z6]),(0,[z51,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z664,z6]),(0,[z0,z1,z2,z3,z4,z665,z6]),(0,[z0,z1,z2,z3,z4,z6,z666])],[(0,[z0,z1,z667,z2,z3,z4,z6]),(0,[z37,z1,z38,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z668,z4,z6]),(0,[z0,z1,z2,z669,z3,z4,z6]),(0,[z0,z1,z2,z316,z4,z11,z6]),(0,[z0,z1,z2,z3,z4,z6,z670]),(0,[z42,z0,z1,z71,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z671,z6]),(0,[z133,z1,z2,z3,z154,z4,z6]),(0,[z672,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z673,z3,z4,z6]),(0,[z0,z1,z674,z2,z3,z4,z6])]],
   [[(0,[z42,z0,z1,z38,z2,z4,z6]),(0,[z53,z0,z1,z2,z3,z35,z6]),(0,[z0,z1,z675,z2,z3,z4,z6]),(0,[z676,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z677]),(0,[z0,z1,z678,z2,z3,z4,z6]),(0,[z463,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z679]),(0,[z0,z1,z2,z130,z4,z60,z6]),(0,[z64,z0,z1,z2,z3,z4,z6]),(0,[z0,z680,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z39,z6]),(0,[z0,z1,z185,z2,z3,z4,z6]),(0,[z74,z0,z1,z2,z21,z4,z6])],[(0,[z0,z1,z681,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z682,z4,z6]),(0,[z48,z0,z1,z82,z3,z4,z6]),(0,[z0,z1,z2,z4,z11,z202,z6]),(0,[z0,z1,z2,z3,z4,z6,z683]),(0,[z0,z1,z2,z684,z3,z4,z6]),(1,[z0,z1,z2,z4,z11,z6])],[(1,[z0,z1,z2,z4,z125,z6]),(0,[z499,z0,z2,z3,z4,z6,z107]),(0,[z42,z0,z1,z2,z18,z4,z6]),(0,[z0,z30,z1,z2,z3,z11,z6]),(0,[z0,z113,z2,z32,z3,z4,z6])],[(0,[z0,z685,z1,z2,z3,z4,z6]),(0,[z117,z1,z2,z174,z3,z4,z6]),(0,[z48,z0,z1,z100,z3,z4,z6]),(0,[z0,z560,z1,z2,z4,z11,z6])],[(0,[z0,z1,z2,z3,z4,z6,z686]),(0,[z0,z687,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z309,z4,z6]),(0,[z0,z1,z71,z2,z3,z4,z6])],[(0,[z688,z0,z1,z2,z3,z4,z6]),(0,[z689,z0,z1,z2,z3,z4,z6]),(0,[z0,z690,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z444,z4,z6]),(0,[z0,z691,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z172,z4,z11,z6]),(0,[z0,z1,z2,z4,z11,z408,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z692,z6]),(0,[z64,z0,z30,z2,z3,z4,z6])],[(0,[z0,z56,z280,z2,z3,z4,z6]),(0,[z0,z1,z180,z3,z4,z39,z6])],[(1,[z0,z119,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z130,z4,z6])],[(0,[z0,z1,z1,z2,z3,z4,z6]),(1,[z37,z1,z38,z3,z4,z6]),(0,[z0,z1,z693,z2,z3,z4,z6]),(0,[z0,z96,z1,z82,z3,z4,z6])],[(0,[z41,z0,z461,z2,z3,z4,z6]),(0,[z0,z1,z82,z3,z4,z72,z6]),(0,[z0,z1,z2,z3,z4,z6,z694]),(0,[z0,z1,z2,z695,z3,z4,z6])],[(0,[z0,z1,z696,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z697,z6]),(0,[z698,z0,z1,z2,z3,z4,z6]),(0,[z0,z699,z1,z2,z3,z4,z6]),(0,[z42,z0,z97,z1,z2,z4,z6]),(0,[z700,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z123]),(0,[z0,z1,z2,z3,z4,z701,z6])],[(0,[z42,z17,z0,z1,z2,z4,z6]),(0,[z14,z133,z1,z2,z3,z4,z6]),(0,[z53,z0,z1,z2,z3,z11,z6]),(0,[z0,z1,z2,z702,z3,z4,z6]),(0,[z0,z1,z2,z29,z3,z143,z6]),(0,[z42,z0,z56,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z703,z6]),(0,[z0,z1,z2,z3,z704,z4,z6])],[(0,[z0,z1,z2,z215,z3,z4,z6]),(0,[z0,z1,z2,z3,z705,z4,z6]),(0,[z41,z9,z1,z2,z3,z4,z6]),(0,[z0,z1,z706,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z29,z4,z6]),(0,[z328,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z388,z4,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z707,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z664,z6])],[(0,[z51,z280,z2,z3,z4,z6]),(0,[z48,z0,z1,z708,z3,z6])],[(0,[z14,z1,z2,z709,z4,z6]),(0,[z0,z1,z2,z710,z4,z6]),(0,[z0,z1,z2,z711,z4,z6]),(0,[z0,z1,z2,z11,z6,z79])],[(0,[z0,z1,z71,z2,z227,z6]),(0,[z712,z1,z2,z3,z4,z6]),(0,[z713,z1,z2,z3,z4,z6]),(0,[z28,z0,z2,z275,z29,z6]),(0,[z0,z1,z2,z502,z11,z6]),(0,[z0,z1,z2,z21,z4,z714])],[(1,[z1,z715,z3,z4,z6]),(0,[z354,z0,z1,z2,z11,z6]),(0,[z499,z26,z0,z2,z3,z6]),(0,[z0,z1,z2,z669,z11,z6])],[(0,[z0,z1,z2,z3,z716,z6]),(0,[z42,z0,z96,z82,z4,z6]),(0,[z0,z1,z2,z717,z4,z6]),(0,[z0,z1,z2,z3,z530,z6])],[(0,[z41,z209,z1,z2,z4,z107]),(0,[z0,z718,z2,z3,z4,z6]),(0,[z0,z1,z2,z293,z4,z60]),(0,[z0,z2,z719,z3,z4,z6]),(0,[z48,z0,z32,z3,z4,z6]),(0,[z0,z1,z2,z720,z11,z6]),(0,[z721,z0,z2,z3,z4,z6])],[(0,[z0,z1,z2,z722,z4,z6]),(0,[z0,z1,z2,z75,z11,z6])]],
   [[(0,[z0,z723,z1,z2,z4,z6]),(0,[z0,z724,z2,z3,z4,z6]),(0,[z0,z2,z4,z11,z6,z348]),(0,[z0,z1,z2,z725,z4,z6]),(0,[z0,z1,z2,z726,z4,z6]),(0,[z0,z581,z1,z2,z11,z6]),(0,[z0,z1,z2,z243,z6,z22])],[(0,[z727,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z359,z11,z6]),(0,[z0,z560,z2,z130,z4,z6]),(0,[z0,z1,z185,z4,z98,z6]),(0,[z128,z0,z1,z2,z11,z6]),(0,[z42,z0,z728,z2,z4,z6])],[(0,[z51,z42,z280,z2,z4,z6]),(0,[z0,z729,z1,z2,z4,z6]),(0,[z0,z730,z2,z3,z4,z6]),(0,[z0,z1,z18,z72,z11,z6])],[(0,[z0,z1,z2,z731,z3,z4]),(0,[z0,z1,z2,z3,z732,z6]),(0,[z0,z1,z733,z3,z4,z6]),(0,[z734,z0,z1,z2,z4,z11]),(0,[z42,z0,z735,z2,z4,z6]),(0,[z0,z1,z2,z3,z50,z35])],[(0,[z26,z0,z1,z2,z11,z6]),(0,[z0,z30,z2,z111,z202,z6]),(0,[z0,z279,z1,z2,z530,z6]),(0,[z0,z1,z2,z288,z4,z6]),(0,[z0,z1,z2,z4,z6,z167]),(0,[z33,z0,z1,z2,z11,z34]),(0,[z0,z1,z2,z736,z4,z6])],[(0,[z0,z1,z737,z3,z4,z6]),(0,[z164,z0,z1,z2,z40,z6]),(0,[z499,z0,z2,z3,z6,z8]),(0,[z0,z171,z2,z3,z4,z6]),(0,[z0,z1,z2,z169,z4,z6]),(0,[z0,z1,z2,z4,z738,z6]),(0,[z0,z1,z708,z3,z4,z6]),(0,[z0,z1,z2,z267,z11,z6]),(0,[z0,z1,z2,z172,z11,z6])],[(0,[z0,z739,z2,z3,z4,z6]),(0,[z121,z314,z1,z2,z11,z6]),(0,[z0,z740,z2,z3,z4,z6])],[(0,[z0,z1,z741,z3,z4,z6]),(0,[z0,z742,z1,z2,z4,z6]),(0,[z499,z42,z0,z2,z4,z6]),(0,[z0,z1,z743,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z744])]],
   [[(0,[z698,z280,z2,z3,z4,z6]),(0,[z0,z1,z2,z11,z6,z617]),(1,[z0,z1,z2,z4,z714])],[(0,[z0,z745,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z746,z6]),(0,[z0,z276,z1,z2,z11,z6])],[(0,[z0,z1,z2,z3,z4,z747]),(0,[z0,z748,z2,z3,z4,z6]),(0,[z0,z1,z2,z749,z4,z6]),(0,[z0,z1,z2,z445,z11,z6])],[(0,[z0,z97,z1,z273,z4,z6])],[(0,[z48,z42,z0,z1,z100,z6]),(0,[z0,z1,z2,z3,z50,z153]),(0,[z33,z0,z1,z2,z401,z34])],[(0,[z0,z1,z2,z3,z750,z6]),(0,[z751,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z752,z34])],[(0,[z0,z1,z2,z4,z753,z6]),(0,[z0,z1,z2,z754,z4,z6]),(0,[z0,z1,z2,z720,z4,z6]),(0,[z91,z0,z1,z3,z4,z755])],[(0,[z0,z1,z756,z3,z4,z6]),(0,[z41,z1,z2,z4,z266,z107]),(0,[z0,z1,z2,z757,z3,z6]),(0,[z0,z1,z2,z758,z4,z6]),(0,[z0,z1,z2,z3,z6,z759])]],
   [[(0,[z0,z2,z3,z4,z6,z760]),(0,[z0,z1,z2,z3,z6,z761]),(0,[z0,z762,z1,z2,z4,z6]),(0,[z0,z763,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z275,z6])],[(0,[z0,z764,z2,z3,z4,z6]),(0,[z0,z1,z765,z3,z4,z6]),(0,[z121,z1,z2,z84,z11,z6]),(0,[z498,z0,z1,z2,z143,z6]),(0,[z0,z766,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z767,z6]),(0,[z0,z1,z2,z768,z6,z123]),(0,[z286,z0,z1,z2,z11,z6])],[(0,[z0,z1,z2,z4,z11,z6]),(0,[z0,z250,z1,z2,z11,z6]),(0,[z26,z0,z1,z2,z769,z6])],[(0,[z37,z1,z38,z4,z11,z6]),(0,[z0,z1,z2,z227,z11,z6]),(0,[z64,z0,z1,z2,z381,z6])],[(0,[z255,z0,z1,z2,z11,z6]),(0,[z770,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z543,z11,z6]),(0,[z66,z0,z1,z2,z75,z6])],[(0,[z1,z38,z715,z3,z4,z6]),(0,[z26,z0,z1,z2,z266,z6]),(0,[z0,z515,z18,z3,z4,z6]),(0,[z0,z1,z2,z309,z4,z6])],[(0,[z17,z2,z3,z4,z6,z330]),(0,[z0,z1,z771,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z772]),(0,[z619,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z3,z35,z229]),(0,[z0,z1,z2,z4,z773,z6]),(0,[z42,z0,z1,z2,z599,z6]),(0,[z0,z1,z2,z774,z4,z6])],[(0,[z775,z1,z2,z3,z4,z6]),(0,[z0,z96,z77,z3,z4,z6])]],
   [[(0,[z0,z776,z1,z2,z4,z6]),(0,[z573,z0,z1,z2,z11,z6]),(0,[z0,z263,z1,z2,z11,z6]),(0,[z74,z0,z1,z2,z243,z22])],[(0,[z0,z119,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z777]),(0,[z0,z1,z2,z778,z4,z6])],[(0,[z0,z779,z2,z3,z4,z6]),(0,[z74,z0,z1,z2,z4,z253]),(0,[z0,z1,z2,z11,z6,z657]),(0,[z0,z2,z780,z3,z4,z6]),(0,[z135,z0,z1,z2,z11,z34])],[(0,[z176,z0,z18,z3,z4,z6]),(0,[z0,z1,z2,z394,z11,z6]),(0,[z0,z1,z2,z701,z11,z6]),(0,[z0,z781,z2,z4,z11,z6]),(0,[z0,z782,z2,z3,z4,z6]),(0,[z66,z0,z1,z2,z11,z6])],[(0,[z0,z1,z2,z3,z783,z6]),(0,[z42,z0,z30,z2,z202,z6]),(0,[z0,z1,z2,z4,z60,z78]),(0,[z0,z1,z708,z3,z72,z6]),(0,[z0,z1,z2,z3,z784,z6])],[(0,[z0,z785,z2,z3,z4,z6]),(0,[z0,z1,z2,z786,z4,z6]),(0,[z0,z3,z4,z6,z348,z190]),(0,[z0,z787,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z788,z6]),(0,[z0,z101,z1,z2,z4,z6]),(0,[z0,z1,z2,z789,z4,z6])],[(0,[z0,z790,z2,z3,z4,z6]),(0,[z428,z0,z1,z2,z11,z6])],[(0,[z0,z1,z791,z3,z4,z6]),(0,[z0,z1,z2,z792,z4,z6]),(0,[z0,z1,z2,z3,z793,z6]),(0,[z1,z2,z709,z3,z4,z6]),(0,[z0,z794,z1,z2,z4,z6]),(0,[z0,z2,z3,z316,z795,z6]),(0,[z796,z0,z1,z2,z11,z6])]],
   [[(0,[z0,z1,z2,z3,z6,z8]),(0,[z0,z56,z2,z4,z11,z24]),(0,[z0,z1,z2,z11,z6,z666])],[(0,[z0,z1,z2,z797,z4,z6]),(0,[z0,z1,z180,z3,z4,z755]),(0,[z0,z1,z2,z50,z11,z6])],[(0,[z0,z1,z2,z798,z4,z6]),(0,[z0,z189,z2,z4,z11,z6]),(0,[z0,z1,z2,z4,z799,z6]),(0,[z0,z1,z148,z169,z4,z6]),(0,[z0,z1,z2,z3,z800,z6]),(0,[z0,z801,z2,z3,z4,z6]),(0,[z0,z802,z2,z3,z4,z6]),(0,[z42,z0,z171,z2,z4,z6]),(0,[z0,z781,z2,z3,z4,z6])],[(0,[z37,z0,z92,z3,z4,z6]),(0,[z0,z1,z2,z227,z4,z6]),(0,[z0,z1,z2,z4,z266,z6]),(0,[z0,z2,z32,z3,z4,z6]),(0,[z28,z0,z2,z29,z4,z6]),(0,[z0,z30,z1,z148,z11,z6]),(0,[z803,z0,z1,z2,z4,z6])],[(0,[z1,z2,z709,z154,z4,z6]),(0,[z0,z1,z2,z804,z4,z6]),(0,[z805,z1,z2,z3,z4,z6]),(0,[z0,z96,z2,z444,z4,z6]),(1,[z0,z1,z419,z11,z6]),(0,[z0,z420,z1,z2,z11,z6]),(0,[z806,z1,z2,z3,z4,z6]),(0,[z0,z1,z185,z3,z72,z6]),(0,[z0,z1,z2,z388,z50,z6])],[(0,[z0,z1,z807,z3,z4,z6]),(0,[z0,z808,z2,z3,z4,z6]),(0,[z117,z0,z92,z3,z4,z6]),(0,[z0,z1,z4,z11,z6,z190]),(0,[z809,z1,z2,z3,z4,z6])],[(0,[z0,z132,z2,z3,z4,z6]),(0,[z0,z94,z718,z3,z4,z6]),(0,[z0,z1,z2,z275,z3,z6]),(0,[z810,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z111,z11,z6])],[(0,[z0,z1,z811,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z812]),(0,[z42,z37,z1,z38,z4,z6]),(0,[z64,z0,z2,z316,z11,z6]),(0,[z520,z0,z1,z2,z11,z6]),(0,[z813,z1,z2,z4,z11,z6]),(0,[z42,z0,z814,z2,z4,z6]),(0,[z815,z0,z1,z2,z3,z6])]],
   [[(0,[z0,z1,z2,z3,z816,z6]),(0,[z26,z0,z2,z3,z6,z348]),(0,[z0,z97,z390,z4,z98,z6]),(0,[z0,z1,z2,z21,z4,z60])],[(0,[z817,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z818,z6]),(0,[z819,z0,z1,z2,z4,z6])],[(0,[z0,z97,z1,z4,z98,z6])],[(0,[z820,z1,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z143,z6]),(0,[z66,z0,z1,z2,z4,z6])],[(0,[z0,z2,z821,z3,z4,z6]),(0,[z14,z1,z140,z2,z15,z6]),(0,[z0,z1,z2,z258,z11,z6])],[(0,[z0,z1,z2,z3,z822,z6]),(0,[z0,z30,z419,z3,z202,z6]),(0,[z42,z0,z56,z2,z4,z24]),(0,[z74,z0,z390,z2,z4,z6]),(0,[z73,z0,z1,z2,z11,z6])],[(0,[z0,z1,z2,z4,z823,z6]),(1,[z1,z2,z709,z4,z6]),(0,[z0,z824,z2,z3,z4,z6]),(0,[z0,z1,z2,z825,z11,z6]),(0,[z0,z1,z2,z3,z4,z826]),(0,[z91,z42,z0,z1,z4,z123]),(0,[z164,z306,z1,z2,z4,z6]),(0,[z74,z0,z1,z2,z75,z22])],[(0,[z827,z0,z1,z2,z4,z6]),(0,[z0,z1,z82,z72,z11,z6]),(0,[z0,z1,z148,z4,z11,z6]),(0,[z0,z1,z2,z11,z6,z694]),(0,[z0,z1,z2,z828,z4,z6]),(0,[z1,z2,z829,z4,z11,z6]),(0,[z796,z0,z1,z2,z4,z6])]],
   [[(0,[z0,z209,z1,z4,z6,z190]),(0,[z0,z1,z830,z2,z3,z6]),(0,[z0,z690,z1,z2,z11,z6]),(0,[z223,z0,z1,z258,z4,z6])],[(0,[z133,z195,z1,z2,z4,z6]),(0,[z53,z0,z1,z2,z388,z6]),(0,[z0,z1,z2,z692,z11,z6]),(0,[z0,z1,z2,z21,z4,z89]),(1,[z0,z1,z2,z3,z752])],[(0,[z0,z1,z2,z4,z831,z6]),(0,[z53,z1,z2,z3,z832,z6]),(0,[z91,z0,z1,z4,z11,z123])],[(0,[z439,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z833,z3,z6]),(0,[z834,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z248,z11,z6]),(0,[z0,z2,z835,z4,z11,z6]),(0,[z0,z1,z2,z4,z836,z6])],[(0,[z0,z325,z18,z3,z4,z6]),(0,[z121,z1,z2,z3,z62,z6]),(0,[z0,z96,z82,z3,z4,z6]),(0,[z0,z1,z2,z610,z11,z6])],[(0,[z51,z280,z2,z4,z11,z6]),(0,[z0,z2,z837,z3,z4,z6]),(0,[z64,z0,z2,z18,z11,z6]),(1,[z0,z2,z717,z4,z6]),(0,[z0,z30,z1,z2,z381,z6])],[(0,[z0,z1,z215,z3,z4,z6]),(0,[z0,z1,z2,z4,z838,z6]),(0,[z37,z1,z3,z4,z6,z295]),(0,[z0,z1,z2,z4,z839,z6]),(0,[z0,z1,z2,z111,z4,z6])],[(0,[z0,z1,z2,z4,z840,z6]),(0,[z0,z560,z2,z4,z340,z6]),(0,[z66,z0,z1,z71,z2,z6])]],
   [[(0,[z0,z1,z2,z833,z127,z6])],[(0,[z0,z1,z2,z464,z11,z6]),(0,[z841,z0,z1,z2,z4,z6]),(0,[z0,z842,z2,z3,z4,z6]),(0,[z314,z1,z2,z4,z120,z6])],[(1,[z1,z2,z3,z832,z6]),(0,[z53,z0,z1,z2,z825,z6]),(0,[z0,z843,z1,z2,z4,z6]),(0,[z0,z1,z2,z127,z4,z6]),(0,[z0,z1,z2,z130,z243,z6]),(0,[z0,z1,z2,z3,z768,z6])],[(0,[z0,z1,z2,z844,z4,z6]),(0,[z33,z0,z1,z2,z3,z525])],[(0,[z51,z623,z2,z3,z4,z6]),(0,[z0,z845,z2,z3,z4,z6]),(0,[z121,z0,z1,z2,z125,z6]),(0,[z0,z345,z18,z3,z4,z6]),(0,[z846,z0,z1,z2,z4,z6]),(0,[z0,z390,z2,z4,z60,z6])],[(0,[z0,z847,z1,z3,z4,z6]),(0,[z0,z848,z2,z3,z4,z6]),(0,[z0,z97,z1,z2,z243,z6]),(0,[z0,z849,z2,z3,z4,z6])],[(0,[z0,z1,z850,z3,z4,z6]),(0,[z575,z0,z2,z3,z4,z110]),(0,[z42,z0,z132,z2,z4,z6])],[(0,[z0,z1,z2,z851,z4,z6]),(0,[z0,z852,z2,z3,z4,z6]),(0,[z0,z1,z140,z2,z3,z6]),(0,[z0,z1,z2,z3,z853,z6]),(0,[z0,z283,z1,z2,z11,z6]),(0,[z121,z1,z2,z3,z84,z6]),(0,[z121,z1,z2,z3,z6,z122]),(0,[z0,z1,z2,z29,z243,z6])]],
   [[(0,[z53,z1,z2,z347,z54,z6]),(0,[z0,z1,z854,z3,z4,z6]),(0,[z0,z94,z18,z3,z4,z6]),(0,[z0,z1,z2,z3,z855,z6]),(0,[z0,z193,z188,z2,z4,z6]),(1,[z0,z1,z2,z800,z6]),(0,[z0,z1,z2,z531,z11,z6])],[(0,[z0,z1,z856,z3,z4,z6]),(0,[z1,z2,z3,z832,z4,z6]),(0,[z0,z92,z2,z3,z4,z6]),(0,[z0,z1,z857,z3,z4,z6]),(0,[z0,z132,z2,z3,z394,z6]),(0,[z0,z171,z2,z4,z11,z6])],[],[(0,[z0,z1,z2,z858,z4,z6]),(0,[z14,z1,z2,z15,z40,z6]),(0,[z0,z859,z2,z3,z4,z6]),(0,[z499,z0,z209,z2,z4,z6]),(0,[z26,z0,z1,z2,z749,z6]),(0,[z64,z0,z419,z3,z4,z6]),(0,[z0,z2,z3,z4,z744,z110])],[(0,[z42,z0,z1,z490,z4,z6]),(0,[z37,z1,z715,z3,z4,z6]),(0,[z42,z26,z0,z1,z2,z6]),(0,[z74,z0,z1,z2,z4,z539]),(0,[z0,z1,z2,z12,z11,z6]),(0,[z0,z2,z3,z4,z6,z860])],[(0,[z0,z1,z2,z3,z4,z861]),(0,[z862,z0,z1,z3,z4,z6]),(0,[z0,z1,z113,z72,z11,z6]),(0,[z42,z0,z1,z863,z2,z6]),(0,[z74,z0,z1,z2,z4,z22])],[(0,[z532,z0,z1,z2,z11,z6]),(0,[z117,z1,z715,z3,z4,z6]),(0,[z0,z1,z2,z864,z4,z6]),(0,[z0,z1,z2,z3,z143,z6]),(0,[z0,z1,z2,z865,z3,z6]),(0,[z0,z1,z2,z866,z4,z6]),(0,[z0,z748,z2,z4,z11,z6])],[(0,[z314,z1,z2,z154,z4,z6]),(0,[z0,z1,z2,z867,z4,z6]),(0,[z0,z1,z2,z3,z4,z752])]],
   [[(0,[z0,z1,z2,z3,z868,z6]),(0,[z0,z56,z2,z127,z4,z24]),(0,[z0,z1,z2,z11,z6,z102])],[(0,[z0,z869,z2,z3,z4,z6]),(0,[z0,z1,z2,z72,z11,z6]),(0,[z48,z0,z1,z100,z288,z6]),(0,[z135,z0,z1,z2,z4,z22])],[(0,[z0,z1,z2,z275,z11,z6]),(0,[z74,z0,z1,z2,z394,z6])],[(0,[z1,z2,z15,z709,z4,z6]),(0,[z0,z1,z2,z870,z4,z6]),(0,[z499,z0,z2,z4,z266,z6]),(0,[z64,z0,z2,z3,z149,z6])],[(0,[z0,z1,z3,z4,z6,z871]),(0,[z0,z872,z2,z3,z4,z6])],[(0,[z873,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z874,z4,z6]),(0,[z498,z0,z1,z2,z11,z6]),(0,[z0,z193,z2,z717,z4,z6])],[(0,[z0,z1,z2,z3,z875,z6]),(0,[z0,z1,z419,z3,z11,z6]),(0,[z0,z1,z2,z3,z4,z755])]],
   [[(0,[z42,z0,z92,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z876]),(0,[z46,z73,z1,z2,z4,z6])],[(0,[z48,z0,z1,z359,z3,z6]),(0,[z0,z1,z2,z530,z11,z6]),(0,[z0,z204,z2,z4,z363,z6]),(0,[z0,z1,z2,z218,z11,z6]),(0,[z42,z0,z877,z2,z4,z6]),(0,[z0,z814,z2,z3,z4,z6])],[(0,[z217,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z3,z878,z6]),(0,[z0,z1,z2,z879,z4,z6]),(0,[z328,z0,z1,z2,z11,z6])],[(0,[z117,z387,z1,z3,z4,z6]),(0,[z0,z625,z18,z3,z4,z6]),(0,[z14,z1,z2,z84,z4,z6]),(0,[z0,z1,z148,z111,z4,z6])],[(0,[z0,z1,z2,z388,z6,z34])],[(0,[z0,z1,z880,z2,z4,z6]),(0,[z0,z119,z2,z4,z11,z6]),(0,[z0,z209,z1,z2,z4,z6]),(0,[z0,z881,z2,z3,z4,z6]),(0,[z135,z0,z1,z2,z4,z219])],[(0,[z51,z659,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z882,z6]),(0,[z0,z1,z883,z3,z4,z6]),(0,[z0,z1,z2,z884,z4,z6]),(0,[z0,z1,z2,z665,z11,z6])],[(0,[z0,z1,z2,z3,z885,z6]),(0,[z0,z1,z2,z886,z4,z6]),(0,[z0,z782,z2,z4,z11,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z887]),(0,[z0,z2,z3,z888,z4,z6]),(0,[z0,z30,z2,z516,z3,z6]),(0,[z0,z1,z69,z4,z6,z627]),(0,[z42,z0,z1,z113,z72,z6]),(1,[z0,z1,z2,z768,z6]),(0,[z66,z0,z1,z2,z50,z35])],[(0,[z1,z889,z2,z3,z4,z6]),(0,[z0,z1,z2,z108,z11,z6]),(0,[z0,z1,z2,z4,z890,z6]),(0,[z42,z0,z94,z18,z4,z6]),(0,[z891,z0,z1,z2,z3,z4]),(0,[z298,z0,z1,z375,z4,z6]),(0,[z33,z0,z1,z2,z388,z34])],[(0,[z0,z1,z892,z3,z4,z6]),(0,[z0,z1,z2,z893,z4,z6]),(0,[z74,z0,z1,z2,z4,z79])],[(0,[z42,z0,z1,z2,z562,z6]),(0,[z0,z1,z894,z3,z4,z6]),(0,[z41,z461,z2,z3,z4,z107])],[(0,[z0,z1,z2,z895,z4,z6]),(0,[z0,z1,z2,z896,z4,z6]),(0,[z0,z1,z375,z72,z11,z6]),(0,[z0,z1,z71,z863,z2,z6])],[(0,[z0,z2,z3,z4,z24,z52]),(0,[z0,z1,z2,z3,z897,z6]),(0,[z37,z119,z38,z3,z4,z6]),(0,[z0,z2,z898,z3,z4,z6]),(0,[z42,z0,z1,z2,z296,z6]),(0,[z91,z0,z101,z1,z4,z123]),(0,[z0,z1,z2,z4,z899,z11])],[(0,[z1,z715,z174,z3,z4,z6]),(0,[z0,z1,z900,z3,z4,z6]),(0,[z0,z1,z2,z143,z60,z6])],[(0,[z0,z1,z419,z3,z4,z6]),(0,[z0,z1,z2,z4,z901,z6]),(0,[z0,z2,z32,z4,z11,z6])]],
   [[(0,[z902,z0,z1,z2,z4,z6]),(0,[z64,z0,z2,z3,z795,z6])],[(0,[z0,z96,z456,z3,z4,z6]),(0,[z42,z0,z461,z2,z4,z6]),(0,[z74,z0,z1,z2,z4,z441])],[(0,[z0,z1,z2,z3,z903,z6]),(0,[z0,z132,z2,z4,z11,z6]),(0,[z0,z1,z69,z2,z243,z6]),(0,[z0,z1,z2,z3,z904,z6]),(0,[z0,z2,z32,z309,z4,z6])],[(0,[z0,z1,z2,z570,z11,z6]),(0,[z0,z1,z140,z2,z11,z6]),(0,[z0,z1,z70,z905,z4,z6]),(0,[z0,z101,z1,z2,z784,z6])],[(0,[z28,z0,z2,z589,z4,z6])],[(0,[z0,z1,z2,z3,z906,z6]),(0,[z0,z1,z2,z4,z6,z714]),(0,[z0,z1,z2,z50,z76,z35])],[(0,[z0,z1,z2,z403,z11,z6]),(0,[z0,z1,z907,z3,z4,z6]),(0,[z0,z2,z717,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z744])],[(0,[z0,z1,z3,z4,z6,z190]),(0,[z0,z1,z2,z3,z908,z6])]],
   [[(0,[z0,z1,z2,z909,z4,z6]),(0,[z0,z1,z2,z166,z11,z6]),(0,[z0,z1,z2,z3,z910,z6]),(0,[z42,z0,z1,z2,z11,z6])],[(0,[z356,z0,z1,z3,z4,z6]),(0,[z0,z407,z1,z2,z11,z6]),(0,[z0,z97,z1,z530,z98,z6])],[(0,[z0,z1,z2,z4,z911,z6]),(0,[z41,z1,z2,z3,z4,z826])],[(0,[z0,z1,z2,z583,z11,z6]),(0,[z0,z912,z1,z2,z4,z6])],[(0,[z64,z0,z30,z2,z11,z6]),(0,[z0,z1,z2,z913,z4,z6])],[(0,[z0,z1,z2,z914,z4,z6]),(0,[z41,z356,z1,z3,z4,z107]),(0,[z0,z2,z3,z795,z202,z6]),(0,[z350,z0,z1,z2,z11,z6])],[(0,[z0,z1,z2,z337,z11,z6]),(0,[z0,z915,z2,z3,z4,z6]),(0,[z121,z1,z2,z62,z125,z6]),(0,[z0,z916,z1,z2,z4,z6]),(0,[z0,z691,z82,z3,z4,z6]),(0,[z0,z30,z2,z11,z202,z6]),(0,[z0,z1,z2,z4,z917,z6]),(0,[z0,z1,z2,z4,z800,z6]),(0,[z891,z0,z1,z2,z4,z11])],[(0,[z0,z461,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z60,z332])]],
   [[(0,[z0,z1,z918,z3,z4,z6]),(0,[z0,z1,z2,z11,z6,z229]),(0,[z0,z96,z82,z4,z11,z6]),(0,[z919,z0,z1,z2,z4,z6]),(0,[z0,z920,z2,z3,z4,z6])],[(0,[z0,z1,z2,z4,z921,z6]),(0,[z0,z2,z922,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z923]),(0,[z0,z1,z2,z388,z4,z6])],[(0,[z0,z1,z215,z4,z11,z6]),(0,[z0,z1,z643,z3,z72,z6]),(0,[z0,z1,z2,z11,z6,z238]),(0,[z0,z1,z2,z100,z11,z6])],[(0,[z0,z1,z2,z40,z11,z6]),(0,[z0,z924,z2,z3,z4,z6]),(0,[z0,z1,z925,z4,z11,z6])],[(0,[z0,z1,z2,z4,z926,z6]),(0,[z0,z1,z2,z496,z11,z6]),(0,[z1,z2,z3,z4,z6,z826]),(0,[z927,z0,z1,z2,z4,z6]),(0,[z0,z132,z97,z4,z98,z6]),(0,[z0,z1,z100,z72,z11,z6]),(0,[z0,z1,z2,z11,z6,z249])],[(0,[z0,z1,z718,z3,z4,z6]),(0,[z0,z1,z928,z3,z4,z6]),(0,[z0,z165,z1,z2,z11,z6])],[(0,[z0,z1,z2,z929,z4,z6]),(0,[z0,z1,z2,z3,z930,z6]),(0,[z64,z0,z96,z2,z11,z6]),(0,[z0,z1,z3,z4,z6,z931]),(0,[z42,z0,z390,z2,z4,z6]),(0,[z0,z97,z1,z394,z98,z6]),(0,[z0,z1,z2,z3,z6,z752])],[(0,[z0,z1,z3,z932,z4,z6]),(0,[z0,z1,z2,z526,z11,z6]),(0,[z0,z1,z933,z3,z4,z6]),(0,[z0,z1,z2,z586,z11,z6])]],
   [[(0,[z42,z0,z1,z2,z4,z6]),(0,[z0,z934,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z6,z935]),(0,[z0,z150,z1,z2,z11,z6]),(0,[z328,z0,z1,z2,z243,z6])],[(0,[z889,z280,z2,z3,z4,z6]),(0,[z0,z1,z2,z936,z3,z6]),(0,[z0,z97,z1,z905,z4,z6]),(0,[z48,z0,z279,z1,z100,z6]),(0,[z90,z0,z2,z149,z4,z6]),(0,[z0,z849,z2,z4,z11,z6])],[(0,[z37,z1,z469,z3,z4,z6]),(0,[z0,z1,z925,z3,z4,z6]),(0,[z42,z0,z1,z140,z2,z6])],[(0,[z0,z937,z2,z3,z4,z6]),(0,[z41,z1,z3,z4,z190,z107]),(0,[z0,z1,z2,z4,z60,z714])],[(0,[z0,z94,z18,z4,z11,z6]),(0,[z0,z1,z2,z3,z795,z6]),(1,[z0,z1,z3,z4,z755])],[(0,[z0,z1,z2,z4,z938,z6]),(0,[z0,z1,z939,z2,z3,z6]),(0,[z0,z92,z2,z4,z11,z6]),(0,[z0,z1,z180,z3,z4,z39])],[(0,[z0,z1,z2,z940,z3,z6]),(0,[z121,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z11,z6,z277])],[(0,[z356,z0,z3,z4,z6,z348]),(0,[z0,z1,z2,z3,z4,z941])]],
   [[(0,[z42,z0,z2,z423,z4,z6]),(0,[z210,z0,z18,z3,z4,z6]),(0,[z942,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z825,z4,z6]),(0,[z0,z1,z2,z628,z11,z6]),(0,[z0,z2,z3,z4,z24,z744]),(0,[z463,z0,z1,z2,z394,z6]),(0,[z0,z1,z113,z708,z3,z6]),(0,[z0,z101,z1,z2,z768,z6])],[(0,[z392,z0,z1,z2,z11,z6]),(0,[z0,z56,z2,z3,z4,z541]),(0,[z0,z30,z2,z3,z795,z6])],[(0,[z0,z1,z2,z943,z4,z6]),(0,[z117,z1,z409,z3,z4,z6]),(0,[z0,z1,z4,z266,z6,z190]),(0,[z0,z1,z2,z633,z11,z6]),(0,[z0,z390,z2,z3,z394,z6])],[(0,[z0,z2,z643,z3,z202,z6]),(0,[z0,z278,z1,z2,z4,z6])],[(0,[z0,z2,z3,z4,z6,z348]),(0,[z0,z1,z2,z347,z4,z6]),(0,[z41,z1,z2,z3,z8,z107]),(0,[z0,z1,z2,z708,z3,z6]),(0,[z187,z0,z1,z2,z11,z6])],[(0,[z42,z53,z1,z2,z54,z6]),(0,[z0,z1,z2,z127,z800,z6]),(0,[z0,z1,z2,z4,z768,z6]),(0,[z74,z0,z1,z2,z4,z714])],[(0,[z944,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z945,z3,z4,z6]),(0,[z0,z946,z2,z3,z4,z6]),(0,[z0,z1,z2,z947,z4,z6]),(0,[z0,z1,z948,z3,z4,z6]),(0,[z42,z0,z1,z493,z2,z6]),(0,[z0,z1,z185,z4,z115,z6])],[(0,[z51,z0,z215,z3,z4,z6]),(0,[z0,z1,z2,z3,z6,z949]),(0,[z0,z1,z2,z4,z950,z6]),(0,[z0,z1,z2,z769,z4,z6]),(0,[z0,z2,z3,z835,z4,z6]),(0,[z0,z1,z2,z649,z11,z6]),(0,[z0,z1,z2,z4,z6,z951])],[(0,[z0,z279,z1,z2,z11,z6]),(0,[z0,z1,z2,z4,z952,z6])],[(0,[z0,z1,z2,z953,z4,z6]),(0,[z0,z1,z2,z266,z6,z8]),(0,[z0,z1,z2,z4,z954,z6]),(0,[z0,z1,z2,z4,z363,z6]),(0,[z0,z1,z2,z955,z4,z6])],[(0,[z0,z512,z1,z2,z4,z6]),(0,[z0,z1,z3,z956,z4,z6]),(0,[z0,z957,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z958,z6]),(0,[z478,z0,z1,z2,z11,z6]),(0,[z0,z241,z2,z130,z4,z6]),(0,[z0,z1,z2,z4,z959,z6])],[(0,[z133,z0,z1,z2,z243,z6]),(0,[z0,z147,z2,z130,z4,z6])],[(0,[z42,z0,z119,z2,z4,z6]),(0,[z0,z1,z419,z169,z4,z6]),(0,[z0,z1,z136,z70,z4,z6]),(0,[z42,z0,z1,z2,z243,z6])],[(0,[z0,z1,z2,z3,z960,z6]),(0,[z41,z189,z2,z3,z4,z107]),(0,[z499,z0,z3,z4,z6,z190]),(0,[z0,z961,z1,z2,z4,z6]),(0,[z0,z1,z3,z4,z6,z755])]],
   [[(0,[z0,z1,z962,z3,z4,z6]),(0,[z601,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z3,z6,z963]),(0,[z0,z2,z29,z717,z4,z6]),(0,[z64,z0,z1,z2,z11,z6]),(0,[z0,z30,z1,z2,z964,z6]),(0,[z0,z132,z2,z3,z530,z6]),(0,[z0,z1,z2,z394,z98,z6]),(0,[z42,z0,z1,z2,z427,z6]),(0,[z181,z0,z263,z2,z4,z6]),(0,[z0,z1,z2,z4,z714,z22])],[(0,[z53,z1,z2,z3,z54,z6]),(0,[z121,z42,z1,z2,z62,z6]),(0,[z0,z82,z718,z3,z4,z6]),(0,[z0,z1,z69,z70,z4,z6]),(0,[z498,z0,z188,z2,z4,z6])],[(0,[z36,z0,z1,z2,z11,z6]),(0,[z37,z0,z423,z3,z4,z6])],[(0,[z14,z0,z1,z2,z243,z6]),(0,[z0,z1,z2,z3,z965,z6]),(0,[z28,z0,z2,z29,z143,z6]),(0,[z42,z0,z1,z2,z394,z6])],[(0,[z966,z0,z1,z2,z3,z4]),(0,[z117,z0,z423,z3,z4,z6]),(0,[z0,z1,z2,z967,z4,z6]),(0,[z0,z968,z2,z3,z4,z6])],[(0,[z0,z1,z2,z4,z969,z6]),(0,[z0,z1,z2,z4,z381,z6]),(0,[z42,z0,z204,z2,z4,z6]),(0,[z0,z2,z4,z11,z6,z970]),(0,[z42,z0,z1,z2,z437,z6])],[(0,[z0,z1,z2,z971,z4,z6]),(0,[z0,z1,z715,z3,z4,z6]),(0,[z356,z26,z0,z1,z3,z6]),(0,[z42,z0,z1,z4,z6,z190])],[(0,[z0,z56,z2,z3,z4,z67]),(0,[z0,z972,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z6,z973]),(0,[z0,z1,z2,z974,z4,z6])]],
   [[(0,[z0,z975,z2,z3,z4,z6]),(0,[z0,z976,z1,z2,z4,z6]),(0,[z64,z0,z2,z3,z316,z6]),(0,[z16,z0,z2,z3,z4,z110])],[(0,[z0,z1,z977,z2,z3,z6]),(0,[z0,z1,z2,z3,z978,z6]),(0,[z463,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z4,z76,z6])],[(0,[z0,z1,z2,z3,z979,z6]),(0,[z37,z38,z423,z3,z4,z6]),(0,[z53,z0,z1,z2,z125,z6])],[(0,[z0,z1,z2,z4,z6,z980]),(0,[z64,z0,z2,z3,z183,z6]),(0,[z0,z1,z419,z4,z11,z6]),(0,[z0,z1,z71,z419,z3,z6]),(0,[z0,z1,z3,z905,z4,z6])],[(0,[z0,z204,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z6,z981]),(0,[z0,z1,z982,z4,z11,z6])],[(0,[z0,z1,z2,z983,z3,z6]),(0,[z33,z0,z1,z2,z3,z752])],[(1,[z0,z2,z3,z4,z744]),(0,[z0,z1,z69,z905,z4,z6]),(0,[z0,z137,z1,z100,z3,z6]),(0,[z0,z1,z2,z4,z6,z984])],[(0,[z985,z0,z1,z2,z3,z6]),(0,[z0,z209,z1,z2,z6,z8]),(0,[z64,z0,z560,z2,z11,z6]),(0,[z42,z0,z1,z2,z530,z6])]],
   [[(0,[z0,z1,z2,z671,z11,z6]),(0,[z0,z1,z2,z3,z4,z986]),(0,[z0,z1,z2,z987,z4,z6]),(0,[z91,z0,z171,z3,z4,z123]),(0,[z463,z0,z1,z136,z4,z6])],[(0,[z0,z1,z988,z2,z4,z6]),(0,[z0,z2,z4,z266,z6,z348]),(0,[z356,z42,z0,z1,z4,z6]),(0,[z16,z42,z0,z2,z4,z110])],[(0,[z0,z1,z863,z2,z11,z6])],[(0,[z0,z1,z2,z4,z989,z6]),(0,[z0,z1,z982,z3,z4,z6]),(0,[z26,z0,z1,z3,z6,z190]),(0,[z0,z1,z2,z4,z941,z11])],[(0,[z0,z1,z2,z705,z11,z6]),(0,[z0,z30,z2,z3,z202,z6]),(0,[z990,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z991,z4,z6]),(0,[z0,z992,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z75,z6])],[(0,[z0,z1,z2,z3,z993,z6]),(0,[z0,z1,z2,z3,z994,z6]),(0,[z0,z2,z3,z995,z4,z6]),(0,[z356,z0,z1,z4,z11,z6]),(0,[z0,z2,z3,z795,z4,z6])],[(0,[z0,z996,z2,z3,z4,z6]),(0,[z0,z1,z2,z997,z3,z6])],[(0,[z395,z0,z2,z3,z4,z110]),(0,[z0,z1,z2,z3,z998,z6]),(0,[z0,z1,z2,z999,z4,z6])]],
   [[(0,[z0,z1000,z2,z3,z4,z6])],[(0,[z0,z1,z3,z4,z6,z1001]),(0,[z155,z0,z1,z2,z11,z6]),(0,[z1002,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z243,z6])],[(0,[z902,z0,z1,z2,z6,z8]),(0,[z489,z0,z1,z2,z11,z6]),(0,[z64,z0,z2,z316,z381,z6]),(0,[z0,z1,z2,z270,z11,z6]),(0,[z42,z0,z1003,z2,z4,z6])],[(0,[z117,z42,z1,z174,z4,z6]),(0,[z133,z306,z1,z2,z4,z6]),(0,[z0,z1,z2,z658,z11,z6]),(0,[z0,z461,z2,z4,z11,z6]),(0,[z0,z390,z2,z3,z4,z6]),(0,[z0,z699,z18,z3,z4,z6]),(0,[z1004,z1,z2,z3,z4,z6]),(0,[z42,z64,z0,z2,z316,z6])],[(0,[z0,z1,z2,z3,z4,z1005]),(0,[z0,z1006,z1,z2,z4,z6]),(0,[z0,z1007,z2,z3,z4,z6]),(0,[z0,z1008,z2,z3,z4,z6]),(0,[z0,z1,z2,z444,z4,z6]),(0,[z1009,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z11,z6,z211])],[(1,[z0,z718,z3,z4,z6])],[(0,[z42,z0,z189,z2,z4,z6]),(0,[z0,z1010,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z394,z6])],[(0,[z0,z204,z113,z3,z72,z6])]],
   [[(0,[z117,z1,z174,z3,z4,z6]),(0,[z121,z1,z2,z62,z11,z6]),(0,[z26,z0,z209,z1,z2,z6]),(0,[z0,z1,z2,z4,z1011,z6]),(0,[z0,z1,z100,z708,z3,z6]),(0,[z0,z1,z3,z4,z755,z123])],[(0,[z0,z1,z2,z3,z4,z899]),(0,[z0,z96,z425,z3,z4,z6]),(0,[z1012,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z396,z11,z6]),(0,[z1,z2,z3,z829,z4,z6]),(0,[z86,z0,z1,z2,z11,z6])],[(0,[z0,z1013,z1,z3,z4,z6]),(0,[z1014,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z290,z11,z6]),(0,[z0,z18,z3,z4,z432,z6]),(0,[z0,z1,z2,z3,z1015,z6]),(0,[z0,z30,z1,z2,z11,z6]),(1,[z0,z1,z708,z3,z6])],[(0,[z0,z1016,z1,z2,z4,z6]),(0,[z356,z0,z1,z3,z6,z8]),(0,[z0,z419,z3,z4,z202,z6]),(0,[z0,z1,z2,z394,z60,z6])],[(0,[z0,z889,z2,z3,z4,z6]),(0,[z0,z1,z2,z640,z11,z6]),(0,[z0,z1,z2,z3,z1017,z6]),(0,[z28,z0,z2,z717,z4,z6]),(1,[z0,z2,z3,z795,z6]),(0,[z64,z0,z278,z2,z316,z6])],[(0,[z0,z1,z2,z1018,z3,z6]),(0,[z73,z1,z2,z15,z4,z6]),(0,[z356,z499,z0,z3,z4,z6]),(0,[z0,z209,z2,z4,z6,z348]),(0,[z0,z1,z2,z3,z4,z1019])],[(0,[z0,z2,z423,z3,z4,z6]),(0,[z1020,z0,z2,z3,z4,z6]),(0,[z356,z0,z1,z4,z266,z6]),(0,[z0,z1,z2,z1021,z4,z6]),(0,[z0,z1,z71,z2,z111,z6]),(0,[z0,z1,z2,z1022,z4,z6]),(0,[z0,z1,z2,z4,z233,z408])],[(0,[z0,z1,z524,z2,z11,z6]),(0,[z0,z1,z2,z3,z1023,z6]),(0,[z0,z718,z18,z3,z4,z6]),(0,[z0,z56,z1,z2,z800,z6]),(0,[z0,z32,z3,z4,z72,z6]),(0,[z0,z1,z2,z1024,z4,z6]),(0,[z33,z42,z0,z1,z2,z34]),(0,[z0,z1,z2,z3,z50,z752])]],
   [[(0,[z0,z1,z1025,z2,z3,z6]),(0,[z0,z193,z2,z130,z4,z6]),(0,[z42,z0,z1,z419,z4,z6]),(0,[z42,z0,z2,z32,z4,z6])],[(0,[z0,z1,z2,z4,z1026,z6]),(0,[z0,z1027,z2,z3,z4,z6]),(0,[z0,z1028,z2,z3,z4,z6]),(0,[z0,z1029,z2,z3,z4,z6]),(0,[z0,z1,z180,z4,z11,z39]),(0,[z0,z2,z1030,z3,z4,z6])],[(0,[z0,z1,z2,z1031,z4,z6]),(0,[z0,z56,z2,z444,z4,z24]),(0,[z0,z1,z905,z4,z98,z6]),(0,[z0,z1,z2,z11,z6,z257]),(0,[z0,z1,z2,z233,z11,z34]),(0,[z0,z1,z2,z21,z243,z6])],[(0,[z499,z0,z2,z3,z4,z6]),(0,[z0,z1032,z1,z2,z4,z6]),(0,[z0,z215,z3,z4,z6,z110]),(0,[z41,z1,z2,z4,z11,z107])],[(0,[z483,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z1033,z4,z6]),(0,[z0,z1,z1034,z3,z4,z6])],[(0,[z0,z1,z2,z1035,z4,z6])],[(0,[z0,z2,z3,z6,z8,z348]),(0,[z28,z0,z2,z149,z4,z6]),(0,[z0,z1,z113,z72,z363,z6])],[(0,[z0,z1,z419,z111,z4,z6]),(0,[z0,z1,z69,z375,z4,z6]),(0,[z0,z1,z2,z3,z75,z6])]],
   [[(0,[z0,z1,z2,z643,z11,z6]),(0,[z0,z193,z1,z2,z143,z6]),(0,[z0,z1,z1036,z3,z4,z6]),(1,[z0,z1,z905,z4,z6])],[(0,[z41,z2,z3,z4,z348,z107]),(0,[z0,z30,z148,z3,z202,z6]),(0,[z0,z1,z2,z964,z11,z6]),(1,[z0,z1,z863,z2,z6]),(0,[z0,z1,z863,z2,z3,z6])],[(0,[z58,z0,z18,z3,z4,z6]),(0,[z0,z1,z2,z3,z1037,z6]),(0,[z0,z1,z1038,z3,z4,z6]),(0,[z41,z1,z2,z3,z4,z107]),(0,[z42,z0,z1,z2,z6,z8]),(0,[z0,z1,z1039,z3,z4,z6]),(0,[z48,z0,z1,z100,z3,z6]),(0,[z0,z1,z2,z72,z363,z6])],[(0,[z0,z1,z1040,z2,z4,z6]),(0,[z0,z1,z185,z72,z11,z6]),(0,[z42,z0,z1,z180,z4,z39]),(0,[z0,z1,z2,z401,z4,z6])],[(0,[z133,z1,z2,z154,z4,z6]),(0,[z0,z1041,z2,z3,z4,z6]),(0,[z0,z1,z2,z275,z111,z6])],[(0,[z133,z0,z1,z2,z40,z6]),(0,[z558,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z1042,z4,z6]),(0,[z0,z1,z2,z4,z1043,z6])],[(0,[z0,z1044,z2,z3,z4,z6]),(0,[z42,z0,z1,z2,z40,z6]),(0,[z0,z2,z18,z444,z4,z6]),(0,[z0,z1,z1045,z2,z4,z6]),(0,[z0,z1,z2,z143,z11,z6]),(0,[z0,z1,z2,z11,z6,z34])],[(0,[z0,z1,z2,z4,z6,z1046]),(0,[z0,z1,z2,z4,z6,z1047]),(0,[z42,z0,z1,z71,z2,z6])]],
   [[(0,[z0,z1,z2,z709,z4,z6]),(0,[z0,z1048,z1,z2,z4,z6]),(0,[z0,z1,z2,z152,z11,z6])],[(0,[z91,z0,z1,z3,z4,z604])],[(0,[z1049,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z1050,z4,z6]),(0,[z351,z0,z1,z2,z11,z6])],[(0,[z0,z1,z2,z1051,z4,z6]),(0,[z14,z0,z1,z2,z40,z6]),(0,[z0,z1,z2,z3,z1052,z6]),(0,[z0,z1053,z2,z3,z4,z6])],[(0,[z0,z1,z2,z163,z11,z6]),(0,[z1,z2,z3,z62,z832,z6])],[(0,[z0,z1,z2,z3,z1054,z6]),(0,[z0,z96,z507,z3,z4,z6]),(0,[z0,z1,z2,z3,z1055,z6]),(0,[z0,z1056,z1,z2,z4,z6]),(0,[z0,z1,z2,z11,z6,z482])],[(0,[z0,z1,z2,z4,z1057,z6]),(0,[z0,z1,z2,z228,z11,z6]),(0,[z0,z1,z2,z442,z11,z6]),(0,[z91,z0,z92,z3,z4,z123])],[(0,[z0,z1,z3,z4,z6,z1058]),(0,[z0,z1,z2,z4,z1059,z6])]],
   [[(0,[z0,z1,z2,z4,z125,z6]),(0,[z1060,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1061,z6]),(0,[z477,z1,z2,z84,z4,z6])],[(0,[z42,z0,z1,z215,z4,z6]),(0,[z0,z1,z2,z3,z4,z1062]),(0,[z41,z26,z1,z2,z3,z107]),(0,[z0,z1,z2,z964,z4,z6]),(0,[z0,z1,z863,z2,z172,z6])],[(0,[z0,z56,z2,z3,z4,z744]),(0,[z0,z390,z2,z3,z530,z6])],[(0,[z0,z1,z2,z3,z6,z1063]),(0,[z121,z0,z1,z2,z388,z6]),(0,[z0,z1,z2,z4,z6,z1064]),(0,[z0,z30,z2,z169,z202,z6]),(0,[z42,z0,z881,z2,z4,z6])],[(0,[z0,z1,z2,z3,z832,z6]),(0,[z121,z1,z2,z3,z832,z6]),(0,[z0,z1,z1065,z2,z4,z6]),(0,[z16,z0,z2,z4,z11,z110])],[(0,[z0,z1066,z2,z3,z4,z6]),(0,[z53,z412,z1,z2,z3,z6]),(0,[z0,z1,z2,z50,z11,z34])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z0,z735,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z826,z107]),(0,[z0,z1,z2,z905,z4,z6])],[(0,[z37,z1,z38,z3,z4,z6]),(0,[z0,z1,z2,z1067,z3,z6]),(0,[z0,z1,z1068,z3,z4,z6]),(0,[z0,z2,z3,z4,z6,z970])]],
   [[(0,[z0,z1,z1069,z2,z3,z6]),(0,[z42,z0,z2,z4,z6,z348]),(0,[z0,z1,z2,z1070,z6,z8]),(0,[z0,z1,z2,z3,z1071,z6]),(0,[z0,z263,z2,z29,z4,z6]),(0,[z0,z2,z32,z4,z363,z6]),(0,[z0,z204,z2,z4,z11,z6]),(0,[z0,z1,z2,z4,z6,z1072])],[],[(0,[z0,z1,z2,z1073,z4,z6]),(0,[z0,z1,z2,z661,z11,z6]),(0,[z0,z1074,z2,z3,z4,z6]),(0,[z42,z0,z1,z368,z2,z6])],[(0,[z64,z0,z2,z149,z11,z6]),(0,[z0,z204,z2,z309,z4,z6]),(0,[z0,z1,z2,z720,z100,z6]),(0,[z0,z1,z2,z4,z1075,z6]),(0,[z0,z1076,z2,z3,z4,z6])],[(0,[z0,z1,z1077,z2,z4,z6]),(0,[z0,z1,z2,z1078,z4,z6]),(0,[z0,z1,z2,z3,z4,z1079]),(0,[z53,z0,z1,z2,z11,z6]),(0,[z0,z1,z2,z1080,z4,z6]),(0,[z41,z499,z2,z3,z4,z107]),(0,[z41,z42,z1,z2,z4,z107]),(0,[z1081,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z11,z986])],[(0,[z0,z1,z2,z1082,z4,z6]),(0,[z356,z0,z209,z1,z4,z6]),(0,[z0,z279,z1,z2,z4,z6]),(0,[z0,z1,z2,z1083,z4,z6]),(0,[z1084,z0,z1,z2,z4,z6])],[(0,[z0,z1085,z2,z3,z4,z6]),(0,[z53,z1,z2,z227,z54,z6]),(0,[z0,z1,z2,z11,z6,z525]),(0,[z0,z1,z2,z50,z11,z35])],[(0,[z1086,z0,z1,z2,z4,z6]),(0,[z1,z2,z715,z3,z4,z6]),(0,[z0,z1,z140,z2,z227,z6]),(0,[z0,z97,z1,z258,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z1087]),(0,[z0,z1,z2,z265,z11,z6]),(0,[z26,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z4,z1088,z6]),(0,[z0,z1,z2,z1089,z4,z6]),(0,[z33,z0,z1,z2,z3,z34])],[(0,[z0,z1,z2,z3,z40,z6]),(0,[z1,z2,z3,z832,z54,z6]),(0,[z0,z1,z2,z413,z11,z6]),(0,[z0,z1,z2,z268,z11,z6])],[(0,[z74,z0,z1,z2,z143,z6]),(0,[z1090,z1,z2,z3,z4,z6]),(0,[z796,z0,z1,z2,z50,z6])],[(0,[z0,z1,z2,z1091,z4,z6]),(0,[z53,z1,z2,z54,z11,z6]),(0,[z0,z1,z3,z6,z8,z190]),(0,[z0,z581,z18,z3,z4,z6]),(0,[z0,z1,z1092,z2,z3,z6]),(0,[z0,z1,z2,z235,z11,z6]),(0,[z28,z0,z1,z2,z143,z6]),(0,[z0,z1,z2,z3,z1093,z6]),(0,[z0,z1,z2,z367,z11,z6])],[(0,[z1094,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z432,z11,z6]),(0,[z0,z56,z2,z3,z4,z24]),(0,[z0,z1,z2,z70,z394,z6]),(0,[z0,z1,z2,z239,z11,z6])],[(0,[z17,z0,z215,z3,z4,z6]),(0,[z0,z56,z215,z3,z4,z6]),(0,[z0,z1,z490,z4,z11,z6]),(0,[z0,z1,z1095,z3,z4,z6]),(0,[z53,z1,z158,z2,z3,z6]),(0,[z0,z2,z1096,z3,z4,z6]),(0,[z0,z1,z1097,z2,z4,z6]),(0,[z0,z1,z113,z309,z72,z6]),(0,[z0,z1,z3,z4,z39,z755])],[(0,[z0,z189,z2,z3,z4,z6]),(0,[z48,z0,z1,z100,z11,z6]),(0,[z0,z1,z2,z3,z35,z752])],[(0,[z0,z390,z2,z4,z11,z6]),(0,[z0,z1,z2,z1098,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z1099,z6]),(0,[z0,z1,z3,z4,z39,z118]),(0,[z632,z0,z1,z2,z11,z6]),(0,[z42,z0,z1,z2,z50,z35]),(0,[z0,z1100,z2,z3,z4,z6])],[(0,[z0,z2,z3,z4,z6,z1101]),(0,[z42,z0,z1,z148,z4,z6]),(0,[z0,z1,z113,z3,z72,z6]),(0,[z0,z279,z1,z71,z2,z6]),(0,[z0,z2,z888,z4,z11,z6])],[(0,[z0,z1,z2,z3,z1102,z6]),(0,[z0,z1,z2,z1103,z4,z6]),(0,[z164,z0,z1,z2,z11,z6]),(0,[z14,z1,z2,z4,z6,z23]),(0,[z121,z512,z1,z2,z62,z6]),(0,[z0,z1,z2,z11,z6,z8]),(0,[z0,z1104,z2,z3,z4,z6]),(0,[z184,z0,z1,z2,z4,z79]),(0,[z0,z1,z2,z3,z4,z714])],[(0,[z0,z1105,z2,z3,z4,z6]),(0,[z813,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z100,z363,z6])],[(0,[z0,z1,z490,z3,z4,z6]),(0,[z0,z1,z2,z3,z1106,z6]),(0,[z117,z1,z174,z4,z11,z6]),(0,[z121,z53,z1,z2,z11,z6])],[(0,[z0,z2,z3,z4,z6,z1107]),(0,[z0,z1,z2,z447,z11,z6]),(0,[z0,z96,z718,z3,z4,z6]),(0,[z0,z1,z2,z11,z6,z563]),(0,[z0,z877,z2,z3,z4,z6])],[(0,[z16,z0,z2,z3,z4,z638]),(0,[z0,z1,z2,z1108,z3,z6]),(0,[z734,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1109,z4,z6]),(0,[z0,z1,z2,z1110,z4,z6]),(0,[z0,z1,z2,z243,z11,z6]),(0,[z0,z728,z2,z3,z4,z6])],[(0,[z328,z0,z1,z2,z4,z89])]],
   [[(0,[z0,z1003,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1111,z6]),(0,[z0,z2,z3,z4,z6,z1112]),(0,[z0,z1,z2,z4,z233,z60])],[(0,[z0,z1,z2,z1113,z4,z6]),(0,[z0,z549,z82,z3,z4,z6]),(0,[z0,z1114,z2,z3,z4,z6]),(0,[z0,z1,z2,z4,z1070,z6]),(0,[z0,z1,z2,z4,z11,z1019])],[(0,[z0,z1,z2,z3,z4,z1115]),(0,[z51,z889,z2,z3,z4,z6]),(0,[z0,z2,z423,z4,z11,z6]),(0,[z0,z30,z1,z419,z11,z6]),(0,[z0,z1,z2,z310,z11,z6]),(0,[z0,z2,z1116,z3,z4,z6])],[(0,[z0,z1,z148,z3,z4,z6]),(0,[z0,z1,z2,z1117,z4,z6]),(0,[z91,z0,z1,z4,z167,z123])],[(0,[z0,z1,z2,z4,z1118,z6]),(0,[z0,z1,z2,z1119,z4,z6]),(0,[z0,z2,z1120,z3,z4,z6]),(0,[z133,z1,z2,z709,z4,z6])],[(0,[z0,z1,z2,z1121,z4,z6]),(0,[z14,z1,z2,z15,z4,z6]),(0,[z0,z2,z1122,z3,z4,z6]),(0,[z0,z1,z2,z4,z1123,z6]),(0,[z0,z1,z2,z3,z1124,z6]),(0,[z0,z113,z32,z3,z72,z6]),(0,[z0,z1,z863,z2,z4,z6]),(0,[z0,z2,z1030,z4,z11,z6])],[(0,[z0,z1,z1125,z3,z4,z6]),(0,[z0,z446,z2,z29,z4,z6]),(0,[z91,z0,z1,z3,z4,z123]),(0,[z135,z0,z1,z2,z3,z34])],[(0,[z0,z1126,z2,z3,z4,z6]),(0,[z499,z0,z2,z4,z11,z6]),(0,[z0,z1,z2,z1127,z4,z6]),(0,[z0,z2,z717,z130,z4,z6]),(0,[z0,z1,z2,z419,z11,z6]),(0,[z16,z0,z2,z3,z4,z744])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 525) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 525).take 530) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1055).take 131) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1186)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [525, 530, 131] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 122).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 122).take 118).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 240).take 16).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [122, 118, 16] = true :=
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

end PEqualNP.Outside.L_meta_86283

theorem PEqualNP.Outside.L_meta_86283 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241896 * 2 ^ 32 + 4008231040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241896 * 2 ^ 32 + 4008231040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_86283.solve