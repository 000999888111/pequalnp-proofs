import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83209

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
  Nat.testBit (4278124270 * 2 ^ 32 + 4277862056) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0000400002004094#64 ++ 0x0000100000801025#64 ++ 0xefbba2112621c1ff#64 ++ 0xfbeee8844988707f#64 : BitVec 256),
   (0x030580204859224a#64 ++ 0xc0c1600812164892#64 ++ 0xdf776462d8d9264e#64 ++ 0xb7ddd918b6364993#64 : BitVec 256),
   (0x22110084e00a2860#64 ++ 0x8884402138028a18#64 ++ 0xbaeef98ce11e3871#64 ++ 0xeebbbe6338478e1c#64 : BitVec 256),
   (0x08480e0b01a01500#64 ++ 0x02120382c0680540#64 ++ 0x79e1fe0f01e03f83#64 ++ 0x9e787f83c0780fe0#64 : BitVec 256),
   (0x4c6e0f7001f58003#64 ++ 0x131b83dc007d6000#64 ++ 0xf81feff001ffc000#64 ++ 0x7e07fbfc007ff000#64 : BitVec 256),
   (0x70700fdfb4000000#64 ++ 0x1c1c03f7ed000000#64 ++ 0x07ffeffffe000000#64 ++ 0x01fffbffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [14, 12]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0000400002004094 0x0000100000801025 0x208882112620c1b1 0x482220844988306c

def z1 : W := mkw 0x0000400002004094 0x0000100000801025 0x861a00102601c07c 0x618680040980701f

def z2 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf776462d8d9264e 0xb7ddd918b6364993

def z3 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e1fe0f01e03f83 0x9e787f83c0780fe0

def z4 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbaeef98ce11e3871 0xeebbbe6338478e1c

def z5 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81feff001ffc000 0x7e07fbfc007ff000

def z6 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07ffeffffe000000 0x01fffbffff800000

def z7 : W := mkw 0x0000000000000000 0x0000000000000000 0x07bba21126000000 0x01eee88449800000

def z8 : W := mkw 0x0000400002004094 0x0000100000801025 0xefbba2112621c1ff 0xfbeee8844988707f

def z9 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xd8444462d8d9264e 0xb6111118b6364993

def z10 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x78405c0e01e03f83 0x9e10170380780fe0

def z11 : W := mkw 0x084c0e2b01f11502 0x0213038ac07c4540 0xf9f7fe6f01f93f83 0xbe7dff9bc07e4fe0

def z12 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7901ee0301e00782 0x1e407b80c07801e0

def z13 : W := mkw 0x0f0f802049fda24b 0xc3c3e008127f6892 0xff776462d9ffe64e 0xffddd918b67ff993

def z14 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xffffe673fef9e7ff 0xfffff99cffbe79ff

def z15 : W := mkw 0x0b4d8e2b49f9374a 0xc2d3638ad27e4dd2 0xfff7fe6fd9f93fcf 0xbffdff9bf67e4ff3

def z16 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x1044598cc11e3800 0x0411166330478e00

def z17 : W := mkw 0x2a590e8fe1aa3d60 0x8a9643a3f86a8f58 0xfbefff8fe1fe3ff3 0xfefbffe3f87f8ffc

def z18 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x077f65f2fe000000 0x01dfd97cbf800000

def z19 : W := mkw 0x0000000000000000 0x0000000000000000 0x38e0f80c01003801 0x8e383e0300400e00

def z20 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf8fffffc01fff801 0xfe3fffff007ffe00

def z21 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x02000000e0000070 0x008000003800001c

def z22 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x901e4df001dfc000 0x6407937c0077f000

def z23 : W := mkw 0x0000400002004094 0x0000100000801025 0x451102110621c18e 0x1144408441887063

def z24 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0xfffbfe1f27e1ffff 0xfffeff87c9f87fff

def z25 : W := mkw 0x0000000000000000 0x0000000000000000 0xf81feb90013fc000 0x7e07fae4004ff000

def z26 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x071f07f3fe000000 0x01c7c1fcff800000

def z27 : W := mkw 0x0000000000000000 0x0000000000000000 0xcf3320000001004e 0xb3ccc80000004013

def z28 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x300ccff001fec000 0x4c0333fc007fb000

def z29 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0xfffffb9de73ff9ff 0xfffffee779cffe7f

def z30 : W := mkw 0x0000400002004094 0x0000100000801025 0x6fa1a201262001ff 0x9be868804988007f

def z31 : W := mkw 0x4426017000558003 0x1109805c00156000 0x801e01f0001fc000 0x6007807c0007f000

def z32 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x07fba21ffe000000 0x01fee887ff800000

def z33 : W := mkw 0x0000000000000000 0x0000000000000000 0xb80ee980011e0000 0x6e03ba6000478000

def z34 : W := mkw 0x010480200851020a 0x4041200802144082 0x4511046218c1060e 0x1144411886304183

def z35 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x00888b9d26000000 0x002222e749800000

def z36 : W := mkw 0x30100084b4000000 0x0c0400212d000000 0x06000000fe000000 0x018000003f800000

def z37 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf9ffffff01ffff83 0xfe7fffffc07fffe0

def z38 : W := mkw 0x4426017000558003 0x1109805c00156000 0x001000700001c000 0x0004001c00007000

def z39 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x07eee98ffe000000 0x01fbba63ff800000

def z40 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xd800000000d9264e 0xb600000000364993

def z41 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x7fffffffffe03f83 0x9ffffffffff80fe0

def z42 : W := mkw 0x0004002000510002 0x0001000800144000 0xd817646000d90000 0x3605d91800364000

def z43 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x061e01f0fe000000 0x0187807c3f800000

def z44 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x820e0180e01e0070 0x608380603807801c

def z45 : W := mkw 0x231580a4e85b2a6a 0xc8c560293a16ca9a 0xfffffdeef9df3e7f 0xffffff7bbe77cf9f

def z46 : W := mkw 0x08480e0001a00000 0x0212038000680000 0x7801ee0001e00000 0x1e007b8000780000

def z47 : W := mkw 0x703001dfb4000000 0x1c0c0077ed000000 0x07fe01fffe000000 0x01ff807fff800000

def z48 : W := mkw 0x4c2e017001f58003 0x130b805c007d6000 0xf81e01f001ffc000 0x7e07807c007ff000

def z49 : W := mkw 0x0000000000000000 0x0000000000000000 0x5961640200c02602 0x9658590080300980

def z50 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfbeffd8ee1de3e73 0xfefbff63b8778f9c

def z51 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x02e0100ce0003871 0x80b8040338000e1c

def z52 : W := mkw 0x4f6f8f7049fda24b 0xd3dbe3dc127f6892 0xff7feff2d9ffe64e 0xffdffbfcb67ff993

def z53 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x05f1ee7f1e000000 0x017c7b9fc7800000

def z54 : W := mkw 0x0000000000000000 0x0000000000000000 0x06160060d8000000 0x0185801836000000

def z55 : W := mkw 0x0000400b02005594 0x00001002c0801565 0x07e0100f26003fff 0x81f80403c9800fff

def z56 : W := mkw 0x231580a4e85b2a6a 0xc8c560293a16ca9a 0xdf777deed9df3e4e 0xb7dddf7bb677cf93

def z57 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x4011067000e1c000 0x1004419c00387000

def z58 : W := mkw 0x4c6e4f7003f5c097 0x131b93dc00fd7025 0xffbfeff127ffc1ff 0xffeffbfc49fff07f

def z59 : W := mkw 0x0000000000000000 0x0000000000000000 0xefb3a201002101cf 0xbbece88040084073

def z60 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x051feff31e000000 0x0147fbfcc7800000

def z61 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07f1067ffe000000 0x01fc419fff800000

def z62 : W := mkw 0x0000400002004094 0x0000100000801025 0x07a00001260001ff 0x81e800004980007f

def z63 : W := mkw 0x40600f5000000000 0x101803d400000000 0x00088b9000000000 0x000222e400000000

def z64 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x4101060300e00782 0x10404180c03801e0

def z65 : W := mkw 0x0c4e0e2b01f59503 0x0313838ac07d6540 0xf9e1fe0f01ffff83 0xfe787f83c07fffe0

def z66 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xcfffeffffe01004e 0xb3fffbffff804013

def z67 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7ffbfe1f27e03f83 0x9ffeff87c9f80fe0

def z68 : W := mkw 0x663701f4e05fa863 0x998dc07d3817ea18 0xbafef9fce11ff871 0xeebfbe7f3847fe1c

def z69 : W := mkw 0x72710fdff40a2860 0x9c9c43f7fd028a18 0xbfffffffff1e3871 0xefffffffffc78e1c

def z70 : W := mkw 0x0004002000510002 0x0001000800144000 0x1004446000d80000 0x0401111800360000

def z71 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x17644462d8d8264e 0x85d91118b6360993

def z72 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x01e5efefd8000000 0x00797bfbf6000000

def z73 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0x07e0100de60039ff 0x81f8040379800e7f

def z74 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x01e1ee0f00000000 0x00787b83c0000000

def z75 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0xf800000001ffc000 0x7e000000007ff000

def z76 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x10044de001de0000 0x0401137800778000

def z77 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7ff7fe6fd9e03f83 0x9ffdff9bf6780fe0

def z78 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xbfffefffff1e0000 0x6ffffbffffc78000

def z79 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x12e4598ce11e3871 0x84b9166338478e1c

def z80 : W := mkw 0x010480200851020a 0x4041200802144082 0x041000601801000c 0x0104001806004003

def z81 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xc7170462d8d9064e 0x31c5c118b6364193

def z82 : W := mkw 0x20100084a0020820 0x0804002128008208 0x2088998c21061831 0x482226630841860c

def z83 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x051106731e000000 0x0144419cc7800000

def z84 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x10444462d8d82600 0x04111118b6360980

def z85 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x86160060d819004c 0x2185801836064013

def z86 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x20809a0d01201981 0x0820268340480660

def z87 : W := mkw 0x0000000000000000 0x0000000000000000 0x2008898001060000 0x4802226000418000

def z88 : W := mkw 0x0301800048082248 0xc0c0600012020892 0x07600002d800264e 0x81d80000b6000993

def z89 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0x20088b900126c000 0x480222e40049b000

def z90 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x78809a0d01e03f83 0x9e20268340780fe0

def z91 : W := mkw 0x0201000040082040 0x8080400010020810 0x10444000c0182000 0x0411100030060800

def z92 : W := mkw 0x4c6a0f5b01a49501 0x131a83d6c0692540 0x20889b9d0126d981 0x482226e74049b660

def z93 : W := mkw 0x48680f5b01a01500 0x121a03d6c0680540 0x79ffffff01e03f83 0x9e7fffffc0780fe0

def z94 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0x7fe1fe0f27e03fff 0x9ff87f83c9f80fff

def z95 : W := mkw 0x0808000001a01500 0x0202000000680540 0x7800100001e03f83 0x9e00040000780fe0

def z96 : W := mkw 0x70704fdfb6004094 0x1c1c13f7ed801025 0xefffeffffe21c1ff 0xfbfffbffff88707f

def z97 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x38e4f98cc11e3801 0x8e393e6330478e00

def z98 : W := mkw 0x0000000000000000 0x0000000000000000 0x07776462d8000000 0x01ddd918b6000000

def z99 : W := mkw 0x0000400002004094 0x0000100000801025 0xe80000000021c1ff 0xfa0000000008707f

def z100 : W := mkw 0x0000400002004094 0x0000100000801025 0xe88882112621c1ff 0xfa2220844988707f

def z101 : W := mkw 0x0000400002004094 0x0000100000801025 0xafaaa001260001ff 0xebeaa8004980007f

def z102 : W := mkw 0x02010000400a2860 0x8080400010028a18 0xb8001000011e3871 0xee00040000478e1c

def z103 : W := mkw 0x0000000000000000 0x0000000000000000 0x6fbba21126200183 0x9beee88449880060

def z104 : W := mkw 0x2a190084e1aa3d60 0x8a864021386a8f58 0xfaeef98ce1fe3ff3 0xfebbbe63387f8ffc

def z105 : W := mkw 0x3010408fb6004094 0x0c041023ed801025 0xeffba21ffe21c1ff 0xfbfee887ff88707f

def z106 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0x79e9fe1f27e0ffb3 0xde7a7f87c9f83fec

def z107 : W := mkw 0x6e7f0fffe1ffbd63 0x9b9fc3fff87fef58 0xfbffffffe1fffff3 0xfefffffff87ffffc

def z108 : W := mkw 0x0808000001a01500 0x0202000000680540 0x4000000000e00782 0x10000000003801e0

def z109 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x07e0000ffe000000 0x01f80003ff800000

def z110 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x02eef98ce0003871 0x80bbbe6338000e1c

def z111 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x0000046000c00000 0x0000011800300000

def z112 : W := mkw 0x03058020485b2a6a 0xc0c160081216ca9a 0xf800100001df3e7f 0xfe0004000077cf9f

def z113 : W := mkw 0x0000000000000000 0x0000000000000000 0xe81ba2100021c000 0x7a06e88400087000

def z114 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9fbfe1f01e1ff83 0xfe7eff87c0787fe0

def z115 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xefffeffffe21c000 0x7bfffbffff887000

def z116 : W := mkw 0x72710fdff40a2860 0x9c9c43f7fd028a18 0x87ffeffffe1e0070 0x61fffbffff87801c

def z117 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x07f7ee6fd8000000 0x01fdfb9bf6000000

def z118 : W := mkw 0x73758ffffc5b2a6a 0xdcdd63ffff16ca9a 0xffffffffffdf3e7f 0xfffffffffff7cf9f

def z119 : W := mkw 0x0808000b01a01500 0x02020002c0680540 0x79e0100f01e03f83 0x9e780403c0780fe0

def z120 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x17776462d8d82600 0x05ddd918b6360980

def z121 : W := mkw 0x20100084a0000000 0x0804002128000000 0x020e0180e0000000 0x0083806038000000

def z122 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xf800000000f9e7ff 0xfe000000003e79ff

def z123 : W := mkw 0x0000400002004094 0x0000100000801025 0xaebaa0102601c07d 0xebaea8040980701f

def z124 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x065e4dfefe000000 0x0197937fbf800000

def z125 : W := mkw 0x0000000000000000 0x0000000000000000 0x801a00100001c000 0x6006800400007000

def z126 : W := mkw 0x0000000000000000 0x0000000000000000 0x07a0000126000000 0x01e8000049800000

def z127 : W := mkw 0x73758ffffc59224a 0xdcdd63ffff164892 0x87ffeffffe19004c 0x21fffbffff864013

def z128 : W := mkw 0x20100084a0020820 0x0804002128008208 0xb88ef98c211e1831 0x6e23be630847860c

def z129 : W := mkw 0x03058020485b2a6a 0xc0c160081216ca9a 0xff777462d9df3e7f 0xffdddd18b677cf9f

def z130 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf600002d8d9264e 0xb7d80000b6364993

def z131 : W := mkw 0x7c7a0fdfb5a48001 0x1f1e83f7ed692000 0x20888b9d2726c000 0x482222e749c9b000

def z132 : W := mkw 0x0000400002004094 0x0000100000801025 0xc71b02112621c1fe 0x71c6c0844988707f

def z133 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x01e0100f00003f83 0x80780403c0000fe0

def z134 : W := mkw 0x02014000420a68f4 0x8080500010829a3d 0xf8001000013ff9ff 0xfe000400004ffe7f

def z135 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x79e9ff9f27e03f83 0x9e7a7fe7c9f80fe0

def z136 : W := mkw 0x0000000b00000000 0x00000002c0000000 0x01e0000f00000000 0x00780003c0000000

def z137 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xff3feff001ffc04e 0xffcffbfc007ff013

def z138 : W := mkw 0x20100084a0020820 0x0804002128008208 0x0080100c20001831 0x002004030800060c

def z139 : W := mkw 0x40600f5000000000 0x101803d400000000 0x001feff000000000 0x0007fbfc00000000

def z140 : W := mkw 0x0000400002004094 0x0000100000801025 0x6db1a2110621c18f 0x9b6c688441887063

def z141 : W := mkw 0x0000000000000000 0x0000000000000000 0x2080980c01001801 0x0820260300400600

def z142 : W := mkw 0x0000400002004094 0x0000100000801025 0xa69a82112621c1fd 0x69a6a0844988707f

def z143 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0xf80ee98001ffc000 0x7e03ba60007ff000

def z144 : W := mkw 0x0000400002004094 0x0000100000801025 0xfffbe61326e1e7ff 0xfffef984c9b879ff

def z145 : W := mkw 0x7a790fdff5aa3d60 0x9e9e43f7fd6a8f58 0xfffffffffffe3ff3 0xffffffffffff8ffc

def z146 : W := mkw 0x0000000000000000 0x0000000000000000 0x061a001026000000 0x0186800409800000

def z147 : W := mkw 0x74760fffb4558003 0x1d1d83ffed156000 0x87ffeffffe1fc000 0x61fffbffff87f000

def z148 : W := mkw 0x0000000000000000 0x0000000000000000 0xaaaaa00020000071 0xeaaaa8000800001c

def z149 : W := mkw 0x4d6e8f7009f5820b 0x535ba3dc027d6082 0xfd1feff219ffc60e 0x7f47fbfc867ff183

def z150 : W := mkw 0x58680f5b15a01500 0x161a03d6c5680540 0x7df1fe7f1fe03f83 0x9f7c7f9fc7f80fe0

def z151 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xdf7f6472fed9e67e 0xf7dfd91cbfb6799f

def z152 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x41e1160f00e03f83 0x90784583c0380fe0

def z153 : W := mkw 0x20100084a0000000 0x0804002128000000 0x02eee98ce0000000 0x00bbba6338000000

def z154 : W := mkw 0x0000000000000000 0x0000000000000000 0x800e0180001e0000 0x6003806000078000

def z155 : W := mkw 0x0000400002004094 0x0000100000801025 0x47b102112621c1ff 0x91ec40844988707f

def z156 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfbebfe0f21e03ff3 0xfefaff83c8780ffc

def z157 : W := mkw 0x0000000000000000 0x0000000000000000 0x001ba21000000000 0x0006e88400000000

def z158 : W := mkw 0x4422015000048001 0x1108805400012000 0x000801900006c000 0x400200640001b000

def z159 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x7811ee7001e1c000 0x1e047b9c00787000

def z160 : W := mkw 0x2a590e8fe1aa3d60 0x8a9643a3f86a8f58 0xbaeefb8de13e39f1 0xeebbbee3784f8e7c

def z161 : W := mkw 0x73758ffffc59224a 0xdcdd63ffff164892 0xdfffeffffed9264e 0xb7fffbffffb64993

def z162 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x47ffeffffee00782 0x11fffbffffb801e0

def z163 : W := mkw 0x40600f5b00000000 0x101803d6c0000000 0x01ffefff00000000 0x007ffbffc0000000

def z164 : W := mkw 0x0000400002004094 0x0000100000801025 0xe9a1a2010021c1ff 0xfa6868804008707f

def z165 : W := mkw 0x723101d4f40a2860 0x9c8c40753d028a18 0xbefef9fcff1e3871 0xefbfbe7f3fc78e1c

def z166 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x69e1ee0f00200183 0x9a787b83c0080060

def z167 : W := mkw 0x0000000000000000 0x0000000000000000 0x3800100001003801 0x8e00040000400e00

def z168 : W := mkw 0x0000000000000000 0x0000000000000000 0x69a1a20100200183 0x9a68688040080060

def z169 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x07776673de000000 0x01ddd99cf7800000

def z170 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x59e1740f00c03f83 0x96785d03c0300fe0

def z171 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xff7feff2d9ffc000 0x7fdffbfcb67ff000

def z172 : W := mkw 0x20100084a0020820 0x0804002128008208 0x38e8f98c21063831 0xce3a3e6308418e0c

def z173 : W := mkw 0x3010008fb4001500 0x0c040023ed000540 0x07e0100ffe003f83 0x81f80403ff800fe0

def z174 : W := mkw 0x0000000000000000 0x0000000000000000 0x07ffe673fe000000 0x01fff99cff800000

def z175 : W := mkw 0x7c7e0fffb5f59503 0x1f1f83ffed7d6540 0xffffffffffffff83 0xffffffffffffffe0

def z176 : W := mkw 0x3211008ff40a2860 0x8c844023fd028a18 0x07e0100ffe003871 0x81f80403ff800e1c

def z177 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x10405c0e01c03e00 0x0410170380700f80

def z178 : W := mkw 0x4020015000000000 0x1008005400000000 0x001e01f000000000 0x0007807c00000000

def z179 : W := mkw 0x0201000040082040 0x8080400010020810 0xbaeee000e0182071 0xeebbb8003806081c

def z180 : W := mkw 0x0000400002004094 0x0000100000801025 0x00800001260001b1 0x002000004980006c

def z181 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x00444deed8000000 0x0011137bb6000000

def z182 : W := mkw 0x73718fdffc082248 0xdcdc63f7ff020892 0x07ffeffffe00264e 0x81fffbffff800993

def z183 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x3fffffffff003801 0x8fffffffffc00e00

def z184 : W := mkw 0x40600f5000000000 0x101803d400000000 0x07bfeff126000000 0x01effbfc49800000

def z185 : W := mkw 0x7c7e4fffb7f5c097 0x1f1f93ffedfd7025 0xffffefffffffc1ff 0xfffffbfffffff07f

def z186 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xde160060d8d9264e 0xb785801836364993

def z187 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf85ffffe01fffe00 0x7e17ffff807fff80

def z188 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdfffe673fed9264e 0xb7fff99cffb64993

def z189 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0x10445dee01de3e00 0x0411177b80778f80

def z190 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x6fffeffffe200183 0x9bfffbffff880060

def z191 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0x1000000001de0000 0x0400000000778000

def z192 : W := mkw 0x4426017000558003 0x1109805c00156000 0xd81f65f000dfc000 0x7607d97c0037f000

def z193 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0xb80eeb90013ec000 0x6e03bae4004fb000

def z194 : W := mkw 0x0000000000000000 0x0000000000000000 0xcf776462d801004e 0xb3ddd918b6004013

def z195 : W := mkw 0x0301c0004a0862dc 0xc0c07000128218b7 0x07e00003fe0027ff 0x81f80000ff8009ff

def z196 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0x4511061306e1c78e 0x11444184c1b871e3

def z197 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xcf372060d819004e 0xb3cdc81836064013

def z198 : W := mkw 0x08480e0001a00000 0x0212038000680000 0x20008a0001200000 0x0800228000480000

def z199 : W := mkw 0x7c7e0fffb5f58003 0x1f1f83ffed7d6000 0xffffefffffffc000 0x7ffffbfffffff000

def z200 : W := mkw 0x0c0e402003f5c097 0x0303900800fd7025 0xffbba21127ffc1ff 0xffeee88449fff07f

def z201 : W := mkw 0x0305802b4859374a 0xc0c1600ad2164dd2 0xdff7746fd8d93fcf 0xb7fddd1bf6364ff3

def z202 : W := mkw 0x6e7f0ff4e1ffa863 0x9b9fc3fd387fea18 0xfafffffce1fff871 0xfebfffff387ffe1c

def z203 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0xefbba61326e1c7ff 0xfbeee984c9b871ff

def z204 : W := mkw 0x2315c0a4ea5b6afe 0xc8c570293a96dabf 0xffffffffffffffff 0xffffffffffffffff

def z205 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xb80eede001de0000 0x6e03bb7800778000

def z206 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z207 : W := mkw 0x3311808ffc082248 0xccc46023ff020892 0x07e0000ffe00264e 0x81f80003ff800993

def z208 : W := mkw 0x20500e8fa0000000 0x081403a3e8000000 0x03efef8fe0000000 0x00fbfbe3f8000000

def z209 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x10445deed9c03e00 0x0411177bb6700f80

def z210 : W := mkw 0x08480e0b01a00000 0x02120382c0680000 0x79e1ee0f01e00000 0x1e787b83c0780000

def z211 : W := mkw 0x5020015014000000 0x1408005405000000 0x041000701e000000 0x0104001c07800000

def z212 : W := mkw 0x4c6e4f7b03f5d597 0x131b93dec0fd7565 0xffffffff27ffffff 0xffffffffc9ffffff

def z213 : W := mkw 0x0000000000000000 0x0000000000000000 0x79e1fa0d01203983 0x9e787e8340480e60

def z214 : W := mkw 0x0004002000510002 0x0001000800144000 0x8016006000190000 0x2005801800064000

def z215 : W := mkw 0x71748fffbc51020a 0x5c5d23ffef144082 0x47ffeffffec1060e 0x11fffbffffb04183

def z216 : W := mkw 0x0a09000041aa3d60 0x82824000106a8f58 0xf800100001fe3ff3 0xfe000400007f8ffc

def z217 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x41e1ee0f00e00782 0x10787b83c03801e0

def z218 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0x0000098001060000 0x0000026000418000

def z219 : W := mkw 0x5c6e0f7b15f58003 0x171b83dec57d6000 0x451106731ee1c000 0x1144419cc7b87000

def z220 : W := mkw 0x4426017000558003 0x1109805c00156000 0xe81fa3f0003fc000 0x7a07e8fc000ff000

def z221 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf97feff201ffe602 0xfe5ffbfc807ff980

def z222 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x06fee9fcfe000000 0x01bfba7f3f800000

def z223 : W := mkw 0x0000000000000000 0x0000000000000000 0x2088800020000031 0x482220000800000c

def z224 : W := mkw 0x4c6a4f5003a4c095 0x131a93d400e93025 0x20888b912726c1b1 0x482222e449c9b06c

def z225 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb888998c211e3871 0xee22266308478e1c

def z226 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfabfeff021ffc071 0xfeaffbfc087ff01c

def z227 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xffbfeff127ffc000 0x7feffbfc49fff000

def z228 : W := mkw 0x0000000000000000 0x0000000000000000 0xebaba201202001f3 0xfaeae8804808007c

def z229 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x87760062d819264e 0xa1dd8018b6064993

def z230 : W := mkw 0x0808000001a00000 0x0202000000680000 0x7800000001e00000 0x1e00000000780000

def z231 : W := mkw 0x0000000000000000 0x0000000000000000 0x000ee98000000000 0x0003ba6000000000

def z232 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x50154ff001ffc000 0x140553fc007ff000

def z233 : W := mkw 0x0c4e0e2001f58003 0x03138388007d6000 0xf801ee0001ffc000 0x7e007b80007ff000

def z234 : W := mkw 0x40604f5002004094 0x101813d400801025 0xefbfeff12621c1ff 0xfbeffbfc4988707f

def z235 : W := mkw 0x0808000001a01500 0x0202000000680540 0x7961740201e03f83 0x9e585d0080780fe0

def z236 : W := mkw 0x0000000000000000 0x0000000000000000 0x861200000001004c 0x2184800000004013

def z237 : W := mkw 0x231580a4e85b2a6a 0xc8c560293a16ca9a 0x861e01e0f81f007c 0x618780783e07c01f

def z238 : W := mkw 0x0000000000000000 0x0000000000000000 0xcfbba2112601004e 0xb3eee88449804013

def z239 : W := mkw 0x0000400002004094 0x0000100000801025 0xee1ba2102621c07c 0x7b86e8840988701f

def z240 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x069e8bfdfe000000 0x01a7a2ff7f800000

def z241 : W := mkw 0x0000000000000000 0x0000000000000000 0xeabba2102021c071 0xfaaee8840808701c

def z242 : W := mkw 0x231580a4e85b2a6a 0xc8c560293a16ca9a 0xbaeefdeef9de3e71 0xeebbbf7bbe778f9c

def z243 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf8044de001ffc000 0x7e011378007ff000

def z244 : W := mkw 0x703041d4b6004094 0x1c0c10752d801025 0xefbfa3f1fe21c1ff 0xfbefe8fc7f88707f

def z245 : W := mkw 0x70700fdfb4020820 0x1c1c03f7ed008208 0x20889b9d27061831 0x482226e749c1860c

def z246 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x59617c0e01c03e02 0x96585f0380700f80

def z247 : W := mkw 0x58680f5b15a01500 0x161a03d6c5680540 0x451106731ee00782 0x1144419cc7b801e0

def z248 : W := mkw 0x010480200851020a 0x4041200802144082 0xcf33246218c1064e 0xb3ccc91886304193

def z249 : W := mkw 0x0000400002004094 0x0000100000801025 0xefffe673fe21c1ff 0xfbfff99cff88707f

def z250 : W := mkw 0x0000400002004094 0x0000100000801025 0x47bba2112621c18e 0x11eee88449887063

def z251 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x401feff000e1c000 0x1007fbfc00387000

def z252 : W := mkw 0x7b7d8ffffdf9374a 0xdedf63ffff7e4dd2 0xfffffffffff93fcf 0xbffffffffffe4ff3

def z253 : W := mkw 0x28580e8fa1a21d20 0x0a1603a3e8688748 0x20889b8d212619b1 0x482226e34849866c

def z254 : W := mkw 0x0000000000000000 0x0000000000000000 0x01a1a20100000000 0x0068688040000000

def z255 : W := mkw 0x231580a4e85b2a6a 0xc8c560293a16ca9a 0x10445deed9de3e00 0x0411177bb6778f80

def z256 : W := mkw 0x0004002000510002 0x0001000800144000 0xd977646200d92602 0xb65dd91880364980

def z257 : W := mkw 0x094c8e2b09f1170a 0x4253238ac27c45c2 0x4511066318e1078e 0x11444198c63841e3

def z258 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x82ee118ce01e3871 0xe0bb846338078e1c

def z259 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x39e0f80f01003f83 0x8e783e03c0400fe0

def z260 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07e88b9ffe000000 0x01fa22e7ff800000

def z261 : W := mkw 0x221500a4e05b2862 0x888540293816ca18 0xfafffdece1df3871 0xfebfff7b3877ce1c

def z262 : W := mkw 0x0301800048082248 0xc0c0600012020892 0xcf732002d801264e 0xb3dcc800b6004993

def z263 : W := mkw 0x0201000040082040 0x8080400010020810 0x9a666000c0182040 0xa699980030060810

def z264 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x07f7646ffe000000 0x01fdd91bff800000

def z265 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x59e1ee0f00c02602 0x96787b83c0300980

def z266 : W := mkw 0x02010000400a2860 0x8080400010028a18 0xb8e0f80c011e3871 0xee383e0300478e1c

def z267 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x51415e0f01e03f82 0x14505783c0780fe0

def z268 : W := mkw 0x0000400002004094 0x0000100000801025 0xee1a00102621c1ff 0xfb8680040988707f

def z269 : W := mkw 0x0808400003a05594 0x0202100000e81565 0xffbbb21127e1ffff 0xffeeec8449f87fff

def z270 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x82eee98ce01e0070 0x60bbba633807801c

def z271 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x47710462d8c1264e 0x91dc4118b6304993

def z272 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf89ffffd01ffd981 0x7e27ffff407ff660

def z273 : W := mkw 0x0000000000000000 0x0000000000000000 0xa800000000000071 0xea0000000000001c

def z274 : W := mkw 0x6c7e0ff4a1f78823 0x1b1f83fd287de208 0xf89ffffc21ffd831 0x7e27ffff087ff60c

def z275 : W := mkw 0x20100084a0020820 0x0804002128008208 0x22eef98ce1061831 0x48bbbe633841860c

def z276 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x05554fffde000000 0x015553fff7800000

def z277 : W := mkw 0x4f6f8f7b49fdb74b 0xd3dbe3ded27f6dd2 0xffffffffd9ffffcf 0xfffffffff67ffff3

def z278 : W := mkw 0x4d6e8f7009f5820b 0x535ba3dc027d6082 0x4511067218e1c60e 0x1144419c86387183

def z279 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xffffe462f8d9267f 0xfffff918be36499f

def z280 : W := mkw 0x40600f5000000000 0x101803d400000000 0x0011067000000000 0x0004419c00000000

def z281 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x07bfa3f1fe000000 0x01efe8fc7f800000

def z282 : W := mkw 0x0000400002004094 0x0000100000801025 0x050000010600018e 0x0140000041800063

def z283 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x0040000ed8000000 0x00100003b6000000

def z284 : W := mkw 0x40600f5000000000 0x101803d400000000 0x00044de000000000 0x0001137800000000

def z285 : W := mkw 0x0000000000000000 0x0000000000000000 0x01a0000100000183 0x8068000040000060

def z286 : W := mkw 0x0000000000000000 0x0000000000000000 0x0161640200000000 0x0058590080000000

def z287 : W := mkw 0x7c7a0fdfb5a48001 0x1f1e83f7ed692000 0x27ffefffff26c000 0x49fffbffffc9b000

def z288 : W := mkw 0x1000000b14000000 0x04000002c5000000 0x050000031e000000 0x01400000c7800000

def z289 : W := mkw 0x0000400002004094 0x0000100000801025 0x200000000020c1b1 0x480000000008306c

def z290 : W := mkw 0x0000000000000000 0x0000000000000000 0x79e1e60300e02783 0x9e787980c03809e0

def z291 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x005feffed8000000 0x0017fbffb6000000

def z292 : W := mkw 0x0000400002004094 0x0000100000801025 0x69a9a2112620c1b3 0xda6a68844988306c

def z293 : W := mkw 0x70740fffb4510002 0x1c1d03ffed144000 0xdfffeffffed90000 0x37fffbffffb64000

def z294 : W := mkw 0x4c6e0f7001f59503 0x131b83dc007d6540 0xf81ffff001ffff83 0xfe07fffc007fffe0

def z295 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x0008019026000000 0x0002006409800000

def z296 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x3ae0f80ce1003871 0x8eb83e0338400e1c

def z297 : W := mkw 0x0a490e0b41aa3d60 0x82924382d06a8f58 0xf9e1fe0f01fe3ff3 0xfe787f83c07f8ffc

def z298 : W := mkw 0x0000400002004094 0x0000100000801025 0x041000100601c00c 0x0104000401807003

def z299 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x9a666462d8d82640 0xa6999918b6360990

def z300 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0x79f1fe7f01e1ff83 0x9e7c7f9fc0787fe0

def z301 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07e44deffe000000 0x01f9137bff800000

def z302 : W := mkw 0x0000000000000000 0x0000000000000000 0xb8eef98c011e3801 0xee3bbe6300478e00

def z303 : W := mkw 0x4c6e4f7003f5c097 0x131b93dc00fd7025 0xfd1feff107ffc18e 0x7f47fbfc41fff063

def z304 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x02eeeb9de6000000 0x00bbbae779800000

def z305 : W := mkw 0x0000400002004094 0x0000100000801025 0xcf3322110621c1ce 0xb3ccc88441887073

def z306 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x9ae6700ce0183871 0xa6b99c0338060e1c

def z307 : W := mkw 0x0000000000000000 0x0000000000000000 0xe9bba2110021c183 0xfa6ee88440087060

def z308 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x05998fff3e000000 0x016663ffcf800000

def z309 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xfff7fc6ed9d93e4f 0xbffdff1bb6764f93

def z310 : W := mkw 0x40640f7000510002 0x101903dc00144000 0xd81feff000d90000 0x3607fbfc00364000

def z311 : W := mkw 0x4e6f0f7041ffa863 0x939bc3dc107fea18 0xf81ffff001fff871 0xfe07fffc007ffe1c

def z312 : W := mkw 0x0000400002004094 0x0000100000801025 0xfffbfa1d2721f9ff 0xfffefe8749c87e7f

def z313 : W := mkw 0x7c7e0ff4b5f58003 0x1f1f83fd2d7d6000 0xfe1feff0ffffc000 0x7f87fbfc3ffff000

def z314 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xafffeffffe000071 0xebfffbffff80001c

def z315 : W := mkw 0x0000000000000000 0x0000000000000000 0xbaeaf80c21003871 0xeebabe0308400e1c

def z316 : W := mkw 0x0406002000558003 0x0101800800156000 0x80000000001fc000 0x600000000007f000

def z317 : W := mkw 0x0000400b02005594 0x00001002c0801565 0xeffbb21f2621ffff 0xfbfeec87c9887fff

def z318 : W := mkw 0x331580affc59224a 0xccc5602bff164892 0xdff7646ffed9264e 0xb7fdd91bffb64993

def z319 : W := mkw 0x47278170485da24b 0xd1c9e05c12176892 0xdf7f65f2d8dfe64e 0xf7dfd97cb637f993

def z320 : W := mkw 0x6e7b0fd4e1aea861 0x9b9ec3f5386baa18 0xbaeefb9ce13ef871 0xeebbbee7384fbe1c

def z321 : W := mkw 0x51648f7b1c51020a 0x545923dec7144082 0x451106731ec1060e 0x1144419cc7b04183

def z322 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x30c0de0f01e03f81 0x0c303783c0780fe0

def z323 : W := mkw 0x0004002000510002 0x0001000800144000 0xf81fe67000f9c000 0x7e07f99c003e7000

def z324 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xd8176de001df0000 0x3605db780077c000

def z325 : W := mkw 0x0c0e402003f5c097 0x0303900800fd7025 0xf800000001ffc1ff 0xfe000000007ff07f

def z326 : W := mkw 0x23118084e80a2a68 0xc8c460213a028a9a 0xbfeef98ef91e3e7f 0xeffbbe63be478f9f

def z327 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xc01f07f000ffc000 0x7007c1fc003ff000

def z328 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xaaaea180e01e0071 0xeaaba8603807801c

def z329 : W := mkw 0x72710fdff40a2860 0x9c9c43f7fd028a18 0xbaeefdeef91e3871 0xeebbbf7bbe478e1c

def z330 : W := mkw 0x7375cffffe5962de 0xdcdd73ffff9658b7 0xffffeffffef9e7ff 0xfffffbffffbe79ff

def z331 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbffffb9de71e3871 0xeffffee779c78e1c

def z332 : W := mkw 0x0004002000510002 0x0001000800144000 0xd800000000d90000 0x3600000000364000

def z333 : W := mkw 0x0c0e002001f59503 0x03038008007d6540 0xf800100001ffff83 0xfe000400007fffe0

def z334 : W := mkw 0x0808000001a01500 0x0202000000680540 0x78e0f80c01e03f83 0x9e383e0300780fe0

def z335 : W := mkw 0x40600f5000000000 0x101803d400000000 0x077feff2d8000000 0x01dffbfcb6000000

def z336 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xa28e998ce11e1871 0x68a3a6633847861c

def z337 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x17ffffffffc03e00 0x05fffffffff00f80

def z338 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x21e09a0f01203f83 0x88782683c0480fe0

def z339 : W := mkw 0x0104c0200a51429e 0x40413008029450a7 0x451106731ee1c78e 0x1144419cc7b871e3

def z340 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x000401e0d8000000 0x0001007836000000

def z341 : W := mkw 0x02014000420a68f4 0x8080500010829a3d 0xffbbb211273ff9ff 0xffeeec8449cffe7f

def z342 : W := mkw 0x02010000400a2860 0x8080400010028a18 0xb80ef980011e3871 0xee03be6000478e1c

def z343 : W := mkw 0x44660f7000558003 0x111983dc00156000 0x801feff0001fc000 0x6007fbfc0007f000

def z344 : W := mkw 0x0000000000000000 0x0000000000000000 0xef3ba2100021c04e 0xfbcee88400087013

def z345 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x009feffd26000000 0x0027fbff49800000

def z346 : W := mkw 0x663701f4e05fa863 0x998dc07d3817ea18 0x821e01f0e01fc070 0x6087807c3807f01c

def z347 : W := mkw 0x20100084a0000000 0x0804002128000000 0x02e0000ce0000000 0x00b8000338000000

def z348 : W := mkw 0x70704fdfb6004094 0x1c1c13f7ed801025 0x07ffeffffe0001ff 0x81fffbffff80007f

def z349 : W := mkw 0x2a594e8fe3aa7df4 0x8a9653a3f8ea9f7d 0xffffff9fe7ffffff 0xffffffe7f9ffffff

def z350 : W := mkw 0x0000000000000000 0x0000000000000000 0xa80aa00000000000 0x6a02a80000000000

def z351 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff7fe672d8f9e64e 0xffdff99cb63e7993

def z352 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x0000020100200180 0x0000008040080060

def z353 : W := mkw 0x2a590e84e1aa2860 0x8a9643a1386a8a18 0xfaefff8ce1fe3871 0xfebbffe3387f8e1c

def z354 : W := mkw 0x2e1f00a4e1ffa863 0x8b87c029387fea18 0xfaeef98ce1fff871 0xfebbbe63387ffe1c

def z355 : W := mkw 0x0000000000000000 0x0000000000000000 0x5801640000c00000 0x1600590000300000

def z356 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0xf81ba21001ffc000 0x7e06e884007ff000

def z357 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf8088b9001ffc000 0x7e0222e4007ff000

def z358 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x55554462d8d9260e 0x15555118b6364983

def z359 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x01e9ef9f26000000 0x007a7be7c9800000

def z360 : W := mkw 0x4426017000558003 0x1109805c00156000 0xb81ee9f0011fc000 0x6e07ba7c0047f000

def z361 : W := mkw 0x0000400002004094 0x0000100000801025 0xefa000012621c1ff 0xfbe800004988707f

def z362 : W := mkw 0x010480200851020a 0x4041200802144082 0x5d71646218c1260e 0x975c591886304983

def z363 : W := mkw 0x0301800b48083748 0xc0c06002d2020dd2 0x07e0100fd8003fcf 0x81f80403f6000ff3

def z364 : W := mkw 0x72710fdff4082040 0x9c9c43f7fd020810 0x9fffeffffe182040 0xa7fffbffff860810

def z365 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x924e598ce11e3870 0x6493966338478e1c

def z366 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0x000002100020c000 0x0000008400083000

def z367 : W := mkw 0x0201000040082040 0x8080400010020810 0x02600000c0002040 0x8098000030000810

def z368 : W := mkw 0x0201000040082040 0x8080400010020810 0xdb676402c0d82642 0xb6d9d900b0360990

def z369 : W := mkw 0x3211008ff40a2860 0x8c844023fd028a18 0xbfeef98fff1e3871 0xeffbbe63ffc78e1c

def z370 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x96564462d8d9264c 0x25959118b6364993

def z371 : W := mkw 0x0000000000000000 0x0000000000000000 0x4921200000000002 0x9248480000000000

def z372 : W := mkw 0x43658f704859224a 0xd0d963dc12164892 0xdf7feff2d8d9264e 0xb7dffbfcb6364993

def z373 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0xefbbba1d2721d9ff 0xfbeeee8749c8767f

def z374 : W := mkw 0x48680f5001a00000 0x121a03d400680000 0x781feff001e00000 0x1e07fbfc00780000

def z375 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xda666000c0d9264e 0xb699980030364993

def z376 : W := mkw 0x2a590e8fe1aa3d60 0x8a9643a3f86a8f58 0xbaeefd8ee1de3e71 0xeebbbf63b8778f9c

def z377 : W := mkw 0x00404e0b02004094 0x00101382c0801025 0xeffbee1f2621c1ff 0xfbfefb87c988707f

def z378 : W := mkw 0x0000400002004094 0x0000100000801025 0xe81ba2100021c1ff 0xfa06e8840008707f

def z379 : W := mkw 0x70700fdfb4020820 0x1c1c03f7ed008208 0x27ffffffff061831 0x49ffffffffc1860c

def z380 : W := mkw 0x0000000000000000 0x0000000000000000 0x4101020100200182 0x1040408040080060

def z381 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7901160301e03f83 0x9e404580c0780fe0

def z382 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0x20889a1d2720d9b1 0x4822268749c8366c

def z383 : W := mkw 0x2a590e8fe1aa3d60 0x8a9643a3f86a8f58 0x7be1fe0fe1e03ff3 0x9ef87f83f8780ffc

def z384 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x30ccd98ce11e3831 0x4c33366338478e0c

def z385 : W := mkw 0x20100084a0000000 0x0804002128000000 0x07ffeb9de6000000 0x01fffae779800000

def z386 : W := mkw 0x6e7f0ff4e1ffa863 0x9b9fc3fd387fea18 0xf85ffffcc1fff800 0x7e17ffff307ffe00

def z387 : W := mkw 0x0808400003a05594 0x0202100000e81565 0xf800100001e1ffff 0xfe00040000787fff

def z388 : W := mkw 0x4c6e4f7003f5c097 0x131b93dc00fd7025 0xf81feff001ffc1ff 0xfe07fbfc007ff07f

def z389 : W := mkw 0x0000000000000000 0x0000000000000000 0x401102100021c000 0x1004408400087000

def z390 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfafffb9ce13ff871 0xfebffee7384ffe1c

def z391 : W := mkw 0x0000000000000000 0x0000000000000000 0xbaaee980211e0071 0xeeabba600847801c

def z392 : W := mkw 0x084c0e2001f10002 0x02130388007c4000 0xf817ee6001f90000 0x3e05fb98007e4000

def z393 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0x4000000000e1c000 0x1000000000387000

def z394 : W := mkw 0x5c6e0f7b15f58003 0x171b83dec57d6000 0xfd1feff31fffc000 0x7f47fbfcc7fff000

def z395 : W := mkw 0x0104c0200a51429e 0x40413008029450a7 0xefbba6733ee1c7ff 0xfbeee99ccfb871ff

def z396 : W := mkw 0x0808000001a01500 0x0202000000680540 0x1000100001c03e00 0x0400040000700f80

def z397 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfffff98ce11f387f 0xfffffe633847ce1f

def z398 : W := mkw 0x0004002000510002 0x0001000800144000 0xf81fede001df0000 0x7e07fb780077c000

def z399 : W := mkw 0x23118084e80a2a68 0xc8c460213a028a9a 0x07e0100ef8003e7f 0x81f80403be000f9f

def z400 : W := mkw 0x0c0a000001a48001 0x0302800000692000 0x200000000126c000 0x480000000049b000

def z401 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf9bfeff101ffc183 0xfe6ffbfc407ff060

def z402 : W := mkw 0x0301800048082248 0xc0c0600012020892 0x06000000d800004c 0x0180000036000013

def z403 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0x201feff00126c000 0x4807fbfc0049b000

def z404 : W := mkw 0x0b4d8e2b49f9374a 0xc2d3638ad27e4dd2 0xdf776663d8f927ce 0xb7ddd998f63e49f3

def z405 : W := mkw 0x7c7e0fffb5f58003 0x1f1f83ffed7d6000 0x10444deed9de0000 0x0411137bb6778000

def z406 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x0000098c00000000 0x0000026300000000

def z407 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x0000046218000000 0x0000011886000000

def z408 : W := mkw 0x20100084a0000000 0x0804002128000000 0xaaeee98ce0000071 0xeabbba633800001c

def z409 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xba0e1180e11e3871 0xee83846038478e1c

def z410 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0x4111067300e1c782 0x1044419cc03871e0

def z411 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb844598cc11e3871 0xee11166330478e1c

def z412 : W := mkw 0x0301c0004a0862dc 0xc0c07000128218b7 0xeffba213fe21e7ff 0xfbfee884ff8879ff

def z413 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x00040180c01e0000 0x0001006030078000

def z414 : W := mkw 0x2a590e8fe1aa3d60 0x8a9643a3f86a8f58 0x79e5ff8fc1fe3f83 0x9e797fe3f07f8fe0

def z415 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0x79e5ffef01fe3f83 0x9e797ffbc07f8fe0

def z416 : W := mkw 0x6c7e0ff4a1f58003 0x1b1f83fd287d6000 0xfaffeffce1ffc000 0x7ebffbff387ff000

def z417 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf91feff301ffc782 0x7e47fbfcc07ff1e0

def z418 : W := mkw 0x70700fdfb4001500 0x1c1c03f7ed000540 0x07fffffffe003f83 0x81ffffffff800fe0

def z419 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xba0ee980e11e0070 0x6e83ba603847801c

def z420 : W := mkw 0x78780fdfb5a00000 0x1e1e03f7ed680000 0x7fffefffffe00000 0x1ffffbfffff80000

def z421 : W := mkw 0x0000400002004094 0x0000100000801025 0x000800102600c030 0x400200040980300c

def z422 : W := mkw 0x0000000000000000 0x0000000000000000 0x1040440200c02600 0x0410110080300980

def z423 : W := mkw 0x0000000000000000 0x0000000000000000 0x3800e80001000000 0x0e003a0000400000

def z424 : W := mkw 0x50604f5b16004094 0x141813d6c5801025 0xefbba6733e21c1ff 0xfbeee99ccf88707f

def z425 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x69e1b20f00203f83 0x9a786c83c0080fe0

def z426 : W := mkw 0x70704fdfb6004094 0x1c1c13f7ed801025 0x20888b9d2620c1b1 0x482222e74988306c

def z427 : W := mkw 0x50604f5b16004094 0x141813d6c5801025 0x451106731e21c18e 0x1144419cc7887063

def z428 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x0100000300000782 0x00400000c00001e0

def z429 : W := mkw 0x4f6f8f7049fda24b 0xd3dbe3dc127f6892 0xf81feff001ffe64e 0xfe07fbfc007ff993

def z430 : W := mkw 0x7c7e0fffb5f58003 0x1f1f83ffed7d6000 0x17ffefffffde0000 0x05fffbfffff78000

def z431 : W := mkw 0x73758ffffc59224a 0xdcdd63ffff164892 0x10444deed8d82600 0x0411137bb6360980

def z432 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x5fffeffffec02602 0x97fffbffffb00980

def z433 : W := mkw 0x0301800048082248 0xc0c0600012020892 0x9f666002d818264e 0xa7d99800b6060993

def z434 : W := mkw 0x4426017000558003 0x1109805c00156000 0x000401e0001e0000 0x0001007800078000

def z435 : W := mkw 0x02010000400a2860 0x8080400010028a18 0xbaaab000211e3871 0xeeaaac0008478e1c

def z436 : W := mkw 0x0000000000000000 0x0000000000000000 0x0511046218000000 0x0144411886000000

def z437 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x22e8998ce1063871 0xc8ba266338418e1c

def z438 : W := mkw 0x0000000000000000 0x0000000000000000 0x10044980011e0000 0x0401126000478000

def z439 : W := mkw 0x0004002000510002 0x0001000800144000 0xdf776462d8d90000 0x37ddd918b6364000

def z440 : W := mkw 0x4e6f0f7041fda043 0x939bc3dc107f6810 0xfa7feff0c1ffe040 0xfe9ffbfc307ff810

def z441 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfbeffb8de13e39f3 0xfefbfee3784f8e7c

def z442 : W := mkw 0x0000000000000000 0x0000000000000000 0x0160000200002602 0x8058000080000980

def z443 : W := mkw 0x4c6a0f5b01a49501 0x131a83d6c0692540 0x79e9ff9f01e6ff83 0xde7a7fe7c079bfe0

def z444 : W := mkw 0x08480e0001a01500 0x0212038000680540 0x7801fe0001e03f83 0x9e007f8000780fe0

def z445 : W := mkw 0x4f6f8f7049fda24b 0xd3dbe3dc127f6892 0xf85feff2d9ffe600 0x7e17fbfcb67ff980

def z446 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9efff8f01fe3f83 0xfe7bffe3c07f8fe0

def z447 : W := mkw 0x40600f5000000000 0x101803d400000000 0xb81feff0011e0000 0x6e07fbfc00478000

def z448 : W := mkw 0x0000000000000000 0x0000000000000000 0x0733200000000000 0x01ccc80000000000

def z449 : W := mkw 0x0000000000000000 0x0000000000000000 0x1040580c01003800 0x0410160300400e00

def z450 : W := mkw 0x0301800048082248 0xc0c0600012020892 0x5f616402d8c0264e 0x97d85900b6300993

def z451 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x39e1fe0f01003801 0x8e787f83c0400e00

def z452 : W := mkw 0x0000000000000000 0x0000000000000000 0x07600002d8000000 0x01d80000b6000000

def z453 : W := mkw 0x62710fd4e00a2860 0x989c43f538028a18 0xbafffffce11e3871 0xeebfffff38478e1c

def z454 : W := mkw 0x4f6f8f7049fda24b 0xd3dbe3dc127f6892 0xdf776de2d9df264e 0xb7dddb78b677c993

def z455 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x20889b9d27201981 0x082226e749c80660

def z456 : W := mkw 0x7e7f0ffff5ffa863 0x9f9fc3fffd7fea18 0xfffffffffffff871 0xfffffffffffffe1c

def z457 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0x861e0070fe19c07c 0x6187801c3f86701f

def z458 : W := mkw 0x0000000000000000 0x0000000000000000 0xafbba21126000071 0xebeee8844980001c

def z459 : W := mkw 0x4c6e4f7003f5c097 0x131b93dc00fd7025 0xf89feff127ffc1b1 0x7e27fbfc49fff06c

def z460 : W := mkw 0x02010000400a2860 0x8080400010028a18 0x10001000011e3800 0x0400040000478e00

def z461 : W := mkw 0x0000000000000000 0x0000000000000000 0x820a000020000070 0x608280000800001c

def z462 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x60198ff001e7c000 0x580663fc0079f000

def z463 : W := mkw 0x02010000400a2860 0x8080400010028a18 0x80000000001e0070 0x600000000007801c

def z464 : W := mkw 0x0000400002004094 0x0000100000801025 0x27bba2112620c1b1 0x49eee8844988306c

def z465 : W := mkw 0x72714fdff60a68f4 0x9c9c53f7fd829a3d 0xffffffffff3ff9ff 0xffffffffffcffe7f

def z466 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb84ef98cc11e3800 0x6e13be6330478e00

def z467 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x11e1fe0f01c03e00 0x04787f83c0700f80

def z468 : W := mkw 0x30500e8fb4000000 0x0c1403a3ed000000 0x07e1ee0ffe000000 0x01f87b83ff800000

def z469 : W := mkw 0x0205002040592042 0x8081400810164810 0xda776460c0d92040 0xb69dd91830364810

def z470 : W := mkw 0x0000000000000000 0x0000000000000000 0x6801a20000200000 0x1a00688000080000

def z471 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0xfaeef98ce13ff9ff 0xfebbbe63384ffe7f

def z472 : W := mkw 0x0000000000000000 0x0000000000000000 0x28a0a00000000001 0x8a28280000000000

def z473 : W := mkw 0x2a590e8fe1aa3d60 0x8a9643a3f86a8f58 0x10445d8ec1de3e00 0x04111763b0778f80

def z474 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x00040060d8180000 0x0001001836060000

def z475 : W := mkw 0x20100084a0000000 0x0804002128000000 0x0088898c20000000 0x0022226308000000

def z476 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x27ffffffff201981 0x09ffffffffc80660

def z477 : W := mkw 0x02010000400a2860 0x8080400010028a18 0xba667000c11e3871 0xee999c0030478e1c

def z478 : W := mkw 0x2211008fe00a3d60 0x88844023f8028f58 0x03e0100fe0003ff3 0x80f80403f8000ffc

def z479 : W := mkw 0x231580a4e85b2a6a 0xc8c560293a16ca9a 0xdff7746ef8d93e7f 0xb7fddd1bbe364f9f

def z480 : W := mkw 0x0000400002004094 0x0000100000801025 0x800000000001c07c 0x600000000000701f

def z481 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xa01e8bf0013fc000 0x6807a2fc004ff000

def z482 : W := mkw 0x08480e0001a00000 0x0212038000680000 0x4001060000e00000 0x1000418000380000

def z483 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0xbefef99ce71ff87d 0xefbfbe6739c7fe1f

def z484 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0xe81bab900127c000 0x7a06eae40049f000

def z485 : W := mkw 0x20100084a0000000 0x0804002128000000 0x0044498cc0000000 0x0011126330000000

def z486 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x0080100d00001981 0x0020040340000660

def z487 : W := mkw 0x0000000000000000 0x0000000000000000 0x2080820100200181 0x0820208040080060

def z488 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x12eef98ce11e3800 0x04bbbe6338478e00

def z489 : W := mkw 0x0000000000000000 0x0000000000000000 0x5800000000c02602 0x9600000000300980

def z490 : W := mkw 0x20104084a2004094 0x0804102128801025 0xefffeb9de621c1ff 0xfbfffae77988707f

def z491 : W := mkw 0x08480e0001a00000 0x0212038000680000 0x10004c0001c00000 0x0400130000700000

def z492 : W := mkw 0x60700fd4a0000000 0x181c03f528000000 0x02ffeffce0000000 0x00bffbff38000000

def z493 : W := mkw 0x4c6e4f7003f5c097 0x131b93dc00fd7025 0xefbba67126e1c1ff 0xfbeee99c49b8707f

def z494 : W := mkw 0x4c6e4f7003f5c097 0x131b93dc00fd7025 0x4511067106e1c18e 0x1144419c41b87063

def z495 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x7805efe001fe0000 0x1e017bf8007f8000

def z496 : W := mkw 0x0000400002004094 0x0000100000801025 0x060000002600007c 0x018000000980001f

def z497 : W := mkw 0x0000000000000000 0x0000000000000000 0x0511021106000000 0x0144408441800000

def z498 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf33200000d9264e 0xb7ccc80000364993

def z499 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x21e1fe0f01201981 0x08787f83c0480660

def z500 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xdff76463fed927ff 0xb7fdd918ffb649ff

def z501 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xe81ba67000e1c000 0x7a06e99c00387000

def z502 : W := mkw 0x0201000040082040 0x8080400010020810 0x9800000000182040 0xa600000000060810

def z503 : W := mkw 0x0000000000000000 0x0000000000000000 0x00e0100c00003801 0x8038040300000e00

def z504 : W := mkw 0x6e7f0ff4e1ffa863 0x9b9fc3fd387fea18 0xfa1feff0e1ffc070 0x7e87fbfc387ff01c

def z505 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x38e0fa0d01203981 0x8e383e8340480e60

def z506 : W := mkw 0x20100084a0000000 0x0804002128000000 0x07ffedeef8000000 0x01fffb7bbe000000

def z507 : W := mkw 0x010480200851020a 0x4041200802144082 0x0000046218c00600 0x0000011886300180

def z508 : W := mkw 0x0808000001a01500 0x0202000000680540 0x2000100001201981 0x0800040000480660

def z509 : W := mkw 0x0b0d802049f9374a 0xc2c36008127e4dd2 0xf800100001f93fcf 0xbe000400007e4ff3

def z510 : W := mkw 0x0b498e0b49a83748 0xc2d26382d26a0dd2 0x7fe1fe0fd9e03fcf 0x9ff87f83f6780ff3

def z511 : W := mkw 0x70700fd4b4000000 0x1c1c03f52d000000 0x061feff0fe000000 0x0187fbfc3f800000

def z512 : W := mkw 0x733581f4fc59224a 0xdccd607d3f164892 0xdf7f65f2fed9264e 0xb7dfd97cbfb64993

def z513 : W := mkw 0x0201000040082040 0x8080400010020810 0x9f776462d8182040 0xa7ddd918b6060810

def z514 : W := mkw 0x7c7e0fffb5f58003 0x1f1f83ffed7d6000 0x47ffeffffee1c000 0x11fffbffffb87000

def z515 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x0000180c01001800 0x0000060300400600

def z516 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0xbaeefb9de73ef9f1 0xeebbbee779cfbe7c

def z517 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x800000000019004c 0x2000000000064013

def z518 : W := mkw 0x0000000000000000 0x0000000000000000 0xb8000000011e0000 0x6e00000000478000

def z519 : W := mkw 0x0301800048082248 0xc0c0600012020892 0x00400002d8002600 0x00100000b6000980

def z520 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbffffdeef91e3871 0xefffff7bbe478e1c

def z521 : W := mkw 0x73758ffffc59224a 0xdcdd63ffff164892 0x17ffeffffed82600 0x05fffbffffb60980

def z522 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xd817667000f9c000 0x3605d99c003e7000

def z523 : W := mkw 0x70704fdfb6004094 0x1c1c13f7ed801025 0x27ffeffffe20c1b1 0x49fffbffff88306c

def z524 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x61819e0f01e01f83 0x18606783c07807e0

def z525 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x0040100e00003e00 0x0010040380000f80

def z526 : W := mkw 0x40600f5000000000 0x101803d400000000 0xe81feff00021c000 0x7a07fbfc00087000

def z527 : W := mkw 0x6f7f8ff4e9ffaa6b 0xdbdfe3fd3a7fea9a 0xfffffffef9fffe7f 0xffffffffbe7fff9f

def z528 : W := mkw 0x231580a4e85b2a6a 0xc8c560293a16ca9a 0xdf7f65e2f8df267e 0xf7dfd978be37c99f

def z529 : W := mkw 0x0000000000000000 0x0000000000000000 0xe80000000021c000 0x7a00000000087000

def z530 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x87776462d819004c 0x21ddd918b6064013

def z531 : W := mkw 0x0b4d8e2049f9224a 0xc2d36388127e4892 0xff77ee62d9f9264e 0xbfddfb98b67e4993

def z532 : W := mkw 0x53658f7b5c59224a 0xd4d963ded7164892 0xdf776673ded9264e 0xb7ddd99cf7b64993

def z533 : W := mkw 0x0000400002004094 0x0000100000801025 0xcfb32001260101ff 0xb3ecc8004980407f

def z534 : W := mkw 0x010480200851020a 0x4041200802144082 0x47776462d8c1060e 0x11ddd918b6304183

def z535 : W := mkw 0x20100084a0020820 0x0804002128008208 0x0008018020060030 0x400200600801800c

def z536 : W := mkw 0x70704fdfb6004094 0x1c1c13f7ed801025 0xefbbab9d2621c1ff 0xfbeeeae74988707f

def z537 : W := mkw 0x0000400002004094 0x0000100000801025 0x659982112621c1bf 0x596660844988706f

def z538 : W := mkw 0x442641700255c097 0x1109905c00957025 0xefbfa3f1263fc1ff 0xfbefe8fc498ff07f

def z539 : W := mkw 0x4c6e0f7b01f58003 0x131b83dec07d6000 0xf9ffefff01ffc000 0x7e7ffbffc07ff000

def z540 : W := mkw 0x0b0d802049f9374a 0xc2c36008127e4dd2 0xff777462d9f93fcf 0xbfdddd18b67e4ff3

def z541 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xdf776673def9e7ce 0xb7ddd99cf7be79f3

def z542 : W := mkw 0x0000000000000000 0x0000000000000000 0x02aaa00020000000 0x00aaa80008000000

def z543 : W := mkw 0x08480e0001a00000 0x0212038000680000 0x78e1fe0c01e03801 0x9e387f8300780e00

def z544 : W := mkw 0x0201000040082040 0x8080400010020810 0xbae6f80cc1183841 0xaeb9be0330460e10

def z545 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xfff7e663d8f927cf 0xbffdf998f63e49f3

def z546 : W := mkw 0x0000400002004094 0x0000100000801025 0xffbfeb91273fc1ff 0xffeffae449cff07f

def z547 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x11e05c0f01c03f83 0x84781703c0700fe0

def z548 : W := mkw 0x231580a4e85b2a6a 0xc8c560293a16ca9a 0xfaeef98ce1df3e7f 0xfebbbe633877cf9f

def z549 : W := mkw 0x7c7e0fffb5f58003 0x1f1f83ffed7d6000 0xf89feffd27ffc000 0x7e27fbff49fff000

def z550 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbae0100ce11e3871 0xeeb8040338478e1c

def z551 : W := mkw 0x0004002000510002 0x0001000800144000 0xdf37646000d9004e 0xb7cdd91800364013

def z552 : W := mkw 0x0000000000000000 0x0000000000000000 0x00444462d8000000 0x00111118b6000000

def z553 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xd961640200d9264e 0xb658590080364993

def z554 : W := mkw 0x0000000000000000 0x0000000000000000 0xefbba0002001007f 0xfbeee8000800401f

def z555 : W := mkw 0x0000000000000000 0x0000000000000000 0x072000000000004e 0x81c8000000000013

def z556 : W := mkw 0x0b4d8e2b49f9374a 0xc2d3638ad27e4dd2 0xf9e1fe0f01f93fcf 0xbe787f83c07e4ff3

def z557 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x9a6e6180e01e2070 0xe69b98603807881c

def z558 : W := mkw 0x0000000000000000 0x0000000000000000 0x6800000000200183 0x9a00000000080060

def z559 : W := mkw 0x010480200851020a 0x4041200802144082 0x4000000000c1060e 0x1000000000304183

def z560 : W := mkw 0x0201000040082040 0x8080400010020810 0xdf776000c019204e 0xb7ddd80030064813

def z561 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x00404c0e00000000 0x0010130380000000

def z562 : W := mkw 0x0000000000000000 0x0000000000000000 0x02a0000020000071 0x80a800000800001c

def z563 : W := mkw 0x2b5d8eafe9fb3f6a 0xcad763abfa7ecfda 0xffffffeff9ff3fff 0xfffffffbfe7fcfff

def z564 : W := mkw 0x0808000001a01500 0x0202000000680540 0x79a1b20101e03f83 0x9e686c8040780fe0

def z565 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07776deed8000000 0x01dddb7bb6000000

def z566 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xde176460d8d9004c 0x3785d91836364013

def z567 : W := mkw 0x0000400002004094 0x0000100000801025 0x27a882112620c1ff 0xc9ea20844988307f

def z568 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xffbba21126f9e7ff 0xffeee88449be79ff

def z569 : W := mkw 0x3010408fb6004094 0x0c041023ed801025 0x07e0000ffe0001ff 0x81f80003ff80007f

def z570 : W := mkw 0x4f6f8f7049fda24b 0xd3dbe3dc127f6892 0xdf776672d8f9e64e 0xb7ddd99cb63e7993

def z571 : W := mkw 0x22110084e0082040 0x8884402138020810 0x9aeee98ce0182040 0xa6bbba6338060810

def z572 : W := mkw 0x20100084a0000000 0x0804002128000000 0x3aeef98ce1003801 0x8ebbbe6338400e00

def z573 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x00cccffffe000000 0x003333ffff800000

def z574 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07bbab9d26000000 0x01eeeae749800000

def z575 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x0000040200c00600 0x0000010080300180

def z576 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x07bba6733e000000 0x01eee99ccf800000

def z577 : W := mkw 0x20100084a0020820 0x0804002128008208 0xaaaab98c21061871 0xeaaaae630841861c

def z578 : W := mkw 0x0000000000000000 0x0000000000000000 0x0088821126000000 0x0022208449800000

def z579 : W := mkw 0x0000000000020820 0x0000000000008208 0x2000100001061831 0x480004000041860c

def z580 : W := mkw 0x0004402002514096 0x0001100800945025 0xffbfe67126f9c1ff 0xffeff99c49be707f

def z581 : W := mkw 0x442641700255c097 0x1109905c00957025 0x861e01f0261fc07c 0x6187807c0987f01f

def z582 : W := mkw 0x0000400002004094 0x0000100000801025 0x00000000000001ff 0x800000000000007f

def z583 : W := mkw 0x0000400002004094 0x0000100000801025 0xaaaaa2112620c1f1 0xeaaaa8844988307c

def z584 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0xbfeef98de71e39ff 0xeffbbe6379c78e7f

def z585 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x9e766060d819204c 0xa79d981836064813

def z586 : W := mkw 0x0000000000000000 0x0000000000000000 0x451100000001000e 0x1144400000004003

def z587 : W := mkw 0x0000000000000000 0x0000000000000000 0xefbba2112621c000 0x7beee88449887000

def z588 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7881fe0d01e01981 0x1e207f8340780660

def z589 : W := mkw 0x03458e2b4859224a 0xc0d1638ad2164892 0xdff7ee6fd8d9264e 0xb7fdfb9bf6364993

def z590 : W := mkw 0x02010000400a2860 0x8080400010028a18 0x0000100000003871 0x8000040000000e1c

def z591 : W := mkw 0x0e0f002041ffa863 0x8383c008107fea18 0xf800100001fff871 0xfe000400007ffe1c

def z592 : W := mkw 0x70704fdfb6004094 0x1c1c13f7ed801025 0x47ffeffffe21c18e 0x11fffbffff887063

def z593 : W := mkw 0x0000000000000000 0x0000000000000000 0x9806600000180000 0x2601980000060000

def z594 : W := mkw 0x0000000000000000 0x0000000000000000 0x00e0e80c00000000 0x00383a0300000000

def z595 : W := mkw 0x0000000000000000 0x0000000000000000 0x5f776462d8c02602 0x97ddd918b6300980

def z596 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xff776462d8f9e7ff 0xffddd918b63e79ff

def z597 : W := mkw 0x0000400002004094 0x0000100000801025 0xef3320000021c1ff 0xfbccc8000008707f

def z598 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x0101060300000000 0x00404180c0000000

def z599 : W := mkw 0x4f6f8f7049fda24b 0xd3dbe3dc127f6892 0xfe1feff0d9ffc04c 0x7f87fbfc367ff013

def z600 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0xefbfa391e63fc1ff 0xfbefe8e4798ff07f

def z601 : W := mkw 0x2211008fe00a3d60 0x88844023f8028f58 0xbbeef98fe11e3ff3 0xeefbbe63f8478ffc

def z602 : W := mkw 0x0100800008000208 0x4040200002000082 0x050000021800060e 0x0140000086000183

def z603 : W := mkw 0x0000000000000000 0x0000000000000000 0xc813200000010000 0x3204c80000004000

def z604 : W := mkw 0x70704fdfb6004094 0x1c1c13f7ed801025 0x87ffeffffe01c07c 0x61fffbffff80701f

def z605 : W := mkw 0x73758ffffc59224a 0xdcdd63ffff164892 0xdf776deed8d9264e 0xb7dddb7bb6364993

def z606 : W := mkw 0x28580e8fa1a21d20 0x0a1603a3e8688748 0x79e9ff8f21e63fb3 0xde7a7fe3c8798fec

def z607 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfff3fe0f01e13fcf 0xbffcff83c0784ff3

def z608 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0xf817646001ffc000 0x7e05d918007ff000

def z609 : W := mkw 0x0000000000001500 0x0000000000000540 0x0000100000003f83 0x8000040000000fe0

def z610 : W := mkw 0x72710fdff40a2860 0x9c9c43f7fd028a18 0x10445deed91e3800 0x0411177bb6478e00

def z611 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xefbfa271fe39c1ff 0xfbefe89c7f8e707f

def z612 : W := mkw 0x0000400002004094 0x0000100000801025 0x87bba2112601c07c 0x61eee8844980701f

def z613 : W := mkw 0x231580a4e859224a 0xc8c560293a164892 0xdfffedeef8d9264e 0xb7fffb7bbe364993

def z614 : W := mkw 0x28580e8fa1a01500 0x0a1603a3e8680540 0x7befff8fe1e03f83 0x9efbffe3f8780fe0

def z615 : W := mkw 0x0000400002004094 0x0000100000801025 0xe89ba2112621c1b1 0x7a26e8844988706c

def z616 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff7fede2d9df264e 0xffdffb78b677c993

def z617 : W := mkw 0x0000400002004094 0x0000100000801025 0x000002110620c180 0x0000008441883060

def z618 : W := mkw 0x78784fdfb7a05594 0x1e1e13f7ede81565 0xffffffffffe1ffff 0xfffffffffff87fff

def z619 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0x7df1fe1f07e1ff8f 0x9f7c7f87c1f87fe3

def z620 : W := mkw 0x0000000000000000 0x0000000000000000 0x0017646000000000 0x0005d91800000000

def z621 : W := mkw 0x4c6e4f7003f5c097 0x131b93dc00fd7025 0xfe1feff027ffc07c 0x7f87fbfc09fff01f

def z622 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7841fe0e01e03e00 0x1e107f8380780f80

def z623 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdd11046218d9264e 0xb744411886364993

def z624 : W := mkw 0x0301800048082248 0xc0c0600012020892 0x000000000000264e 0x8000000000000993

def z625 : W := mkw 0x72710fdff40a2860 0x9c9c43f7fd028a18 0x07fffffffe003871 0x81ffffffff800e1c

def z626 : W := mkw 0x0000000000000000 0x0000000000000000 0x79e1fc0e01c03e03 0x9e787f0380700f80

def z627 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x38e0fc0e01c03e01 0x8e383f0380700f80

def z628 : W := mkw 0x0004002000510002 0x0001000800144000 0x4011046000c10000 0x1004411800304000

def z629 : W := mkw 0x0000400002004094 0x0000100000801025 0xed1102110621c1ff 0xfb4440844188707f

def z630 : W := mkw 0x0000000000000000 0x0000000000000000 0x02666000c0000000 0x0099980030000000

def z631 : W := mkw 0x7c7e0fffb5f58003 0x1f1f83ffed7d6000 0xf85feffed9ffc000 0x7e17fbffb67ff000

def z632 : W := mkw 0x0000000000000000 0x0000000000000000 0x8a22200000000040 0xa288880000000010

def z633 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x59656462d8d82602 0x96595918b6360980

def z634 : W := mkw 0x08480e0001a00000 0x0212038000680000 0x79a1ee0101e00183 0x9e687b8040780060

def z635 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x79e5ffefd9e03f83 0x9e797ffbf6780fe0

def z636 : W := mkw 0x723101d4f40a2860 0x9c8c40753d028a18 0x861e01f0fe1e0070 0x6187807c3f87801c

def z637 : W := mkw 0x0000000000000000 0x0000000000000000 0x200882100020c000 0x4802208400083000

def z638 : W := mkw 0x20100084a0020820 0x0804002128008208 0x0000198c01061800 0x0000066300418600

def z639 : W := mkw 0x00400e0b00001500 0x00100382c0000540 0x01e1fe0f00003f83 0x80787f83c0000fe0

def z640 : W := mkw 0x08480e0001a00000 0x0212038000680000 0xf81bee1001e1c000 0x7e06fb8400787000

def z641 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0x861e0190e61fc07c 0x618780643987f01f

def z642 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x0000021106000000 0x0000008441800000

def z643 : W := mkw 0x20104084a20248b4 0x080410212880922d 0xefbbbb9d2727d9ff 0xfbeeeee749c9f67f

def z644 : W := mkw 0x733581f4fc59224a 0xdccd607d3f164892 0x861e01f0fe19004c 0x2187807c3f864013

def z645 : W := mkw 0x0a490e0b41a83540 0x82924382d06a0d50 0xfbe7fe0fc1f83fc3 0xbef9ff83f07e0ff0

def z646 : W := mkw 0x72710fdff40a2860 0x9c9c43f7fd028a18 0xbaeefb9de71e3871 0xeebbbee779c78e1c

def z647 : W := mkw 0x094c8e2b09f1170a 0x4253238ac27c45c2 0x7df1fe6f19e13f8f 0x9f7c7f9bc6784fe3

def z648 : W := mkw 0x20104084a20248b4 0x080410212880922d 0x20889b9d2726d9b1 0x482226e749c9b66c

def z649 : W := mkw 0x743601f4b4558003 0x1d0d807d2d156000 0x861e01f0fe1fc000 0x6187807c3f87f000

def z650 : W := mkw 0x08484e0003a04094 0x0212138000e81025 0xffbbee1127e1c1ff 0xffeefb8449f8707f

def z651 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x69a1a60300e00783 0x9a686980c03801e0

def z652 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0xf9e1fe0f01e1ffff 0xfe787f83c0787fff

def z653 : W := mkw 0x02014000420860d4 0x8080500010821835 0xffffe211e639e1ff 0xfffff884798e787f

def z654 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x69a1ba0d01201983 0x9a686e8340480660

def z655 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xd8576462d8d92600 0x3615d918b6364980

def z656 : W := mkw 0x20100084a0000000 0x0804002128000000 0xbaeee98ce11e0000 0x6ebbba6338478000

def z657 : W := mkw 0x6e7f0ff4e1ffa863 0x9b9fc3fd387fea18 0xbaeefdece1de3871 0xeebbbf7b38778e1c

def z658 : W := mkw 0x22510e8fe00a2860 0x889443a3f8028a18 0xbbefff8fe11e3871 0xeefbffe3f8478e1c

def z659 : W := mkw 0x6e7f0ff4e1ffa863 0x9b9fc3fd387fea18 0x10445decc1de3800 0x0411177b30778e00

def z660 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf811067001ffc000 0x7e04419c007ff000

def z661 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x9a66798cc11e3840 0xa6999e6330478e10

def z662 : W := mkw 0x231580a4e85b2a6a 0xc8c560293a16ca9a 0xbefef9ecf91f387d 0xefbfbe7b3e47ce1f

def z663 : W := mkw 0x0000000000000000 0x0000000000000000 0x4101040200c00602 0x1040410080300180

def z664 : W := mkw 0x00400e0000000000 0x0010038000000000 0x0001ee0000000000 0x00007b8000000000

def z665 : W := mkw 0x0000000000000000 0x0000000000000000 0x1860600000002000 0x8618180000000800

def z666 : W := mkw 0x08480e0001a00000 0x0212038000680000 0x7961ee0201e02602 0x9e587b8080780980

def z667 : W := mkw 0x0000400002004094 0x0000100000801025 0xed1ba2110621c18e 0x7b46e88441887063

def z668 : W := mkw 0x0000400002004094 0x0000100000801025 0xeaaaa0002021c1ff 0xfaaaa8000808707f

def z669 : W := mkw 0x47278170485da24b 0xd1c9e05c12176892 0x861e01f0d81fc04c 0x6187807c3607f013

def z670 : W := mkw 0x010480200851020a 0x4041200802144082 0xdd17646218d9060e 0x3745d91886364183

def z671 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x07fbee1f26000000 0x01fefb87c9800000

def z672 : W := mkw 0x6e7f4ff4e3ffe8f7 0x9b9fd3fd38fffa3d 0xfffffffde7fff9ff 0xffffffff79fffe7f

def z673 : W := mkw 0x0201000040082040 0x8080400010020810 0x82060000c0180040 0x2081800030060010

def z674 : W := mkw 0x0000000000000000 0x0000000000000000 0xdf73640200c1264e 0xb7dcd90080304993

def z675 : W := mkw 0x0000400002004094 0x0000100000801025 0xcf3b20102601c07e 0xf3cec8040980701f

def z676 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x00808a0d00000000 0x0020228340000000

def z677 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x1000000000d82600 0x0400000000360980

def z678 : W := mkw 0x703041d4b6004094 0x1c0c10752d801025 0x861e01f0fe01c07c 0x6187807c3f80701f

def z679 : W := mkw 0x0b4d8e2b49f9374a 0xc2d3638ad27e4dd2 0x79e5fe6fd9f83f83 0x9e797f9bf67e0fe0

def z680 : W := mkw 0x0201000040082040 0x8080400010020810 0xba6ee980c11e2040 0xee9bba6030478810

def z681 : W := mkw 0x72710fdff40a2860 0x9c9c43f7fd028a18 0x17ffffffff1e3800 0x05ffffffffc78e00

def z682 : W := mkw 0x0000400002004094 0x0000100000801025 0x87ba00112601c1ff 0xe1ee80044980707f

def z683 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x0040100cc0003800 0x0010040330000e00

def z684 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x101feff001de0000 0x0407fbfc00778000

def z685 : W := mkw 0x0f0f802049fda24b 0xc3c3e008127f6892 0xf800000001ffe64e 0xfe000000007ff993

def z686 : W := mkw 0x08480e0001a00000 0x0212038000680000 0xf80fef8001fe0000 0x7e03fbe0007f8000

def z687 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x5961660300e02782 0x96585980c03809e0

def z688 : W := mkw 0x7f7f8ffffdfda24b 0xdfdfe3ffff7f6892 0xffffefffffffe64e 0xfffffbfffffff993

def z689 : W := mkw 0x0b4d8e2b49f9374a 0xc2d3638ad27e4dd2 0xdf777c6ed9d93e4e 0xb7dddf1bb6764f93

def z690 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xaaeab00ce0003871 0xeabaac0338000e1c

def z691 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x0080000d26000000 0x0020000349800000

def z692 : W := mkw 0x0000000000000000 0x0000000000000000 0xc80000000001004e 0xb200000000004013

def z693 : W := mkw 0x0301800048082248 0xc0c0600012020892 0x07776462d800264e 0x81ddd918b6000993

def z694 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xd817646000d9264e 0xb605d91800364993

def z695 : W := mkw 0x0000400002004094 0x0000100000801025 0x400000000021c18e 0x1000000000087063

def z696 : W := mkw 0x6c7a0fd4a1a68821 0x1b1e83f52869a208 0x20889b9c2126d831 0x482226e70849b60c

def z697 : W := mkw 0x4f6f8f7049fda24b 0xd3dbe3dc127f6892 0x10444de2d9de2600 0x04111378b6778980

def z698 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x02eeedeef8000000 0x00bbbb7bbe000000

def z699 : W := mkw 0x0b4d8e2b49f9374a 0xc2d3638ad27e4dd2 0x10445c6ed9d83e00 0x0411171bb6760f80

def z700 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0x7809ef9001e6c000 0x5e027be40079b000

def z701 : W := mkw 0x0000400002004094 0x0000100000801025 0x07bba211260001ff 0x81eee8844980007f

def z702 : W := mkw 0x0b4dce2b4bf977de 0xc2d3738ad2fe5df7 0xfffffe7ffff9ffff 0xffffff9ffffe7fff

def z703 : W := mkw 0x4c6a4f5003a4c095 0x131a93d400e93025 0xefbbab912727c1ff 0xfbeeeae449c9f07f

def z704 : W := mkw 0x4f6fcf704bfde2df 0xd3dbf3dc12ff78b7 0xffffeff3ffffe7ff 0xfffffbfcfffff9ff

def z705 : W := mkw 0x38580e8fb5a01500 0x0e1603a3ed680540 0x7fe1fe0fffe03f83 0x9ff87f83fff80fe0

def z706 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0xeffbb21de621f9ff 0xfbfeec8779887e7f

def z707 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfaeffb8ce13e3871 0xfebbfee3384f8e1c

def z708 : W := mkw 0x4c6e4f7003f5c097 0x131b93dc00fd7025 0x17a44de127de01ff 0x85e9137849f7807f

def z709 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x79e1fc0f01c03f83 0x9e787f03c0700fe0

def z710 : W := mkw 0x4426017b00559503 0x1109805ec0156540 0x81fe11ff001fff83 0xe07f847fc007ffe0

def z711 : W := mkw 0x70704fdfb6004094 0x1c1c13f7ed801025 0xe8444deed821c1ff 0xfa11137bb608707f

def z712 : W := mkw 0x4c6e0f7001f59503 0x131b83dc007d6540 0xf9bffff101ffff83 0xfe6ffffc407fffe0

def z713 : W := mkw 0x0000400002004094 0x0000100000801025 0xefa882112621c1ff 0xfbea20844988707f

def z714 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdff7ec6ed8d9264e 0xb7fdfb1bb6364993

def z715 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07e5efeffe000000 0x01f97bfbff800000

def z716 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xbfffffffff1e3801 0xefffffffffc78e00

def z717 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79819e0f01e03f83 0x9e606783c0780fe0

def z718 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xefffeffffe2001f3 0xfbfffbffff88007c

def z719 : W := mkw 0x20100084a0020820 0x0804002128008208 0xa08e998c211e1831 0x6823a6630847860c

def z720 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x165e5dfeffc03e00 0x0597977fbff00f80

def z721 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x6fbfa3f1fe200183 0x9befe8fc7f880060

def z722 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfa3feff001ffc040 0xfe8ffbfc007ff010

def z723 : W := mkw 0x4422015000048001 0x1108805400012000 0x800e0190001ec000 0x600380640007b000

def z724 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x07ffebfdfe000000 0x01fffaff7f800000

def z725 : W := mkw 0x0000400002004094 0x0000100000801025 0xef776462d821c1ff 0xfbddd918b608707f

def z726 : W := mkw 0x4c2e017001f58003 0x130b805c007d6000 0xf81ee9f001ffc000 0x7e07ba7c007ff000

def z727 : W := mkw 0x4426017000558003 0x1109805c00156000 0xc01f03f0003fc000 0x7007c0fc000ff000

def z728 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x9f666462d8d8264e 0xa7d99918b6360993

def z729 : W := mkw 0x4c2e017001f58003 0x130b805c007d6000 0xf808019001ffc000 0x7e020064007ff000

def z730 : W := mkw 0x44660f7b00558003 0x111983dec0156000 0x81ffefff001fc000 0x607ffbffc007f000

def z731 : W := mkw 0x010480200851020a 0x4041200802144082 0x47170462d8c1060e 0x11c5c118b6304183

def z732 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x07be01f1fe000000 0x01ef807c7f800000

def z733 : W := mkw 0x4426017000558003 0x1109805c00156000 0x800401e0001fc000 0x600100780007f000

def z734 : W := mkw 0x0000400002004094 0x0000100000801025 0xee9a82112621c1ff 0xfba6a0844988707f

def z735 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07ffeffffe000183 0x81fffbffff800060

def z736 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x5fffeffffee02782 0x97fffbffffb809e0

def z737 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x47fffffffee03f83 0x91ffffffffb80fe0

def z738 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7941fe0f01e03f82 0x1e507f83c0780fe0

def z739 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x060401e0fe000000 0x018100783f800000

def z740 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x5f656462d8d8264e 0x97d95918b6360993

def z741 : W := mkw 0x4d6e8f7009f5820b 0x535ba3dc027d6082 0xf81feff219ffc600 0x7e07fbfc867ff180

def z742 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf99fffff01ffdf83 0x7e67ffffc07ff7e0

def z743 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff777462d9d93e4f 0xbfdddd18b6764f93

def z744 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xa01feff0013fc000 0x6807fbfc004ff000

def z745 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xaaaeb98ce11e1871 0xeaabae633847861c

def z746 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf97ffffe01fffe02 0xfe5fffff807fff80

def z747 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbaeefd8ee1de3e71 0xeebbbf63b8778f9c

def z748 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbae8998ce11e3871 0xeeba266338478e1c

def z749 : W := mkw 0x30100084b4000000 0x0c0400212d000000 0x07776462fe000000 0x01ddd918bf800000

def z750 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x07ffe7f3fe000000 0x01fff9fcff800000

def z751 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9ffff9f01ffff83 0xfe7fffe7c07fffe0

def z752 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x061fa3f0fe000000 0x0187e8fc3f800000

def z753 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x31e1fe0f01e03f81 0x0c787f83c0780fe0

def z754 : W := mkw 0x4c6a0f5b01a49501 0x131a83d6c0692540 0x79e1ff8f01e63f83 0x9e787fe3c0798fe0

def z755 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdff7746ed8d93e4f 0xb7fddd1bb6364f93

def z756 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb8ccd98ce11e3871 0xee33366338478e1c

def z757 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x061e03f1fe000000 0x018780fc7f800000

def z758 : W := mkw 0x48680f5b01a01500 0x121a03d6c0680540 0x79e9ff9f01e03f83 0x9e7a7fe7c0780fe0

def z759 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xd9656462d8d9264e 0xb6595918b6364993

def z760 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x17e45defffc03f83 0x85f9177bfff00fe0

def z761 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x5f7f65f2fec02602 0x97dfd97cbfb00980

def z762 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81feff001ffc071 0xfe07fbfc007ff01c

def z763 : W := mkw 0x38580e8fb5a01500 0x0e1603a3ed680540 0x7ff7fe6fffe03f83 0x9ffdff9bfff80fe0

def z764 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x075f4ffffe000000 0x01d7d3ffff800000

def z765 : W := mkw 0x7c7a0fd4b5a48001 0x1f1e83f52d692000 0x261e8bf0ff26c000 0x4987a2fc3fc9b000

def z766 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x471f07f3fee00782 0x11c7c1fcffb801e0

def z767 : W := mkw 0x4426017000558003 0x1109805c00156000 0xf81febf0013fc000 0x7e07fafc004ff000

def z768 : W := mkw 0x703001d4b4020820 0x1c0c00752d008208 0x061e01f0fe060030 0x4187807c3f81800c

def z769 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x071feff3fe000000 0x01c7fbfcff800000

def z770 : W := mkw 0x0000000000000000 0x0000000000000000 0x7fffe673fee02783 0x9ffff99cffb809e0

def z771 : W := mkw 0x2a594e8fe3aa7df4 0x8a9653a3f8ea9f7d 0x7fe1fe0fe7e03fff 0x9ff87f83f9f80fff

def z772 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xbfffefffff1e0071 0xeffffbffffc7801c

def z773 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x10405e0f01e03f80 0x04101783c0780fe0

def z774 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x077e01f2fe000000 0x01df807cbf800000

def z775 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf85feff2d9ffc000 0x7e17fbfcb67ff000

def z776 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0xb81feff0013ec000 0x6e07fbfc004fb000

def z777 : W := mkw 0x703001d4b4020820 0x1c0c00752d008208 0x269e99fcff061831 0x49a7a67f3fc1860c

def z778 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x10c4598ce11e3831 0x0431166338478e0c

def z779 : W := mkw 0x73758ffffc59224a 0xdcdd63ffff164892 0xd8888b9d26d9264e 0xb62222e749b64993

def z780 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x71c1de0f01e03f83 0x1c707783c0780fe0

def z781 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xdfffeffffec1264e 0xb7fffbffffb04993

def z782 : W := mkw 0x4c6e0f7b01f58003 0x131b83dec07d6000 0xf9ffefff01ffe602 0xfe7ffbffc07ff980

def z783 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x1244598ce11e3870 0x0491166338478e1c

def z784 : W := mkw 0x4f6b8f5049aca249 0xd3dae3d4126b2892 0x27688b92d926e64e 0xc9da22e4b649b993

def z785 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x47ffeffffe200182 0x11fffbffff880060

def z786 : W := mkw 0x32110084f40a2860 0x8c8440213d028a18 0xbeeef98cff1e3871 0xefbbbe633fc78e1c

def z787 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x8fffeffffe000040 0xa3fffbffff800010

def z788 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0x79edffff01feff83 0xde7b7fffc07fbfe0

def z789 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x27ffeffffe20c000 0x49fffbffff883000

def z790 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xcf372462d8d9064e 0xb3cdc918b6364193

def z791 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07e0046ffe000000 0x01f8011bff800000

def z792 : W := mkw 0x703001dfb4000000 0x1c0c0077ed000000 0x07ff65fffe000000 0x01ffd97fff800000

def z793 : W := mkw 0x4c6a0f5b01a49501 0x131a83d6c0692540 0xf9efff9f01feff83 0xfe7bffe7c07fbfe0

def z794 : W := mkw 0x00400e0b00001500 0x00100382c0000540 0x59e1fe0f00c03f83 0x96787f83c0300fe0

def z795 : W := mkw 0x23118084e80a2a68 0xc8c460213a028a9a 0xfffff98ef91f3e7f 0xfffffe63be47cf9f

def z796 : W := mkw 0x0000400002004094 0x0000100000801025 0xefbfe6712621c1ff 0xfbeff99c4988707f

def z797 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x87ffeffffe01c000 0x61fffbffff807000

def z798 : W := mkw 0x4c6a0f5b01a49501 0x131a83d6c0692540 0xf9fbff9f01e7ff83 0xfe7effe7c079ffe0

def z799 : W := mkw 0x4c2e017001f58003 0x130b805c007d6000 0xf81fa3f001ffc000 0x7e07e8fc007ff000

def z800 : W := mkw 0x211480a4a8530a2a 0x484520292a14c28a 0x65999dee39c71e3f 0x5966677b8e71c78f

def z801 : W := mkw 0x0000400002004094 0x0000100000801025 0xfffffb9d273ff9ff 0xfffffee749cffe7f

def z802 : W := mkw 0x5c6e0f7b15f59503 0x171b83dec57d6540 0xfd1feff31fffc782 0x7f47fbfcc7fff1e0

def z803 : W := mkw 0x0000400002004094 0x0000100000801025 0xa08882112621c1fd 0x682220844988707f

def z804 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x041401f0de000000 0x0105007c37800000

def z805 : W := mkw 0x4426017000558003 0x1109805c00156000 0x901e49f0011fc000 0x6407927c0047f000

def z806 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbefef9ecf91e3871 0xefbfbe7b3e478e1c

def z807 : W := mkw 0x70700fdfb4001500 0x1c1c03f7ed000540 0x07fffffffe001981 0x01ffffffff800660

def z808 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x861e01f0fe01c000 0x6187807c3f807000

def z809 : W := mkw 0x0000400002004094 0x0000100000801025 0x471102112621c1fe 0x11c440844988707f

def z810 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf805efe001ffc000 0x7e017bf8007ff000

def z811 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9f3fe0f01e13f83 0xbe7cff83c0784fe0

def z812 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x87ffeffffe000070 0x61fffbffff80001c

def z813 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x6fffffffff201983 0x9bffffffffc80660

def z814 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x17ffffffff003800 0x05ffffffffc00e00

def z815 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf9fffffd01fff983 0xfe7fffff407ffe60

def z816 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xba8e998ce11e3871 0xeea3a66338478e1c

def z817 : W := mkw 0x70700fdfb4020820 0x1c1c03f7ed008208 0x3fffffffff063831 0xcfffffffffc18e0c

def z818 : W := mkw 0x58680f5b15a01500 0x161a03d6c5680540 0x7ff7fe7fdfe03f83 0x9ffdff9ff7f80fe0

def z819 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x47776462d8c1264e 0x91ddd918b6304993

def z820 : W := mkw 0x0000000000000000 0x0000000000000000 0xdf776462d8c1264e 0xb7ddd918b6304993

def z821 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbafffdece11e3871 0xeebfff7b38478e1c

def z822 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0xfffffffffffe3f83 0xffffffffffff8fe0

def z823 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf8176de001ffc000 0x7e05db78007ff000

def z824 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x97776462d8d9264c 0x25ddd918b6364993

def z825 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x3ae4f98ce11e3871 0x8eb93e6338478e1c

def z826 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xcfffeffffe010000 0x33fffbffff804000

def z827 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf777c6ed9d93e4e 0xb7dddf1bb6764f93

def z828 : W := mkw 0x4426017000558003 0x1109805c00156000 0x861e01f0d81fc000 0x6187807c3607f000

def z829 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0x30ccc673fef8e7b1 0x4c33319cffbe39ec

def z830 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0x800000000019c07c 0x600000000006701f

def z831 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0xf81fede001ffc000 0x7e07fb78007ff000

def z832 : W := mkw 0x0000400002004094 0x0000100000801025 0xeaaaa2112621c1ff 0xfaaaa8844988707f

def z833 : W := mkw 0x70700fdfb4001500 0x1c1c03f7ed000540 0x5ffffffffec03f83 0x97ffffffffb00fe0

def z834 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfe1feff0d9ffc000 0x7f87fbfc367ff000

def z835 : W := mkw 0x5d6e8f7b1df5820b 0x575ba3dec77d6082 0xfd1feff31fffc60e 0x7f47fbfcc7fff183

def z836 : W := mkw 0x0000400002004094 0x0000100000801025 0xfffbe2112621e1ff 0xfffef8844988787f

def z837 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07ffeffffe000071 0x81fffbffff80001c

def z838 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdd554462d8d9264e 0xb7555118b6364993

def z839 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xefffeffffe21c183 0xfbfffbffff887060

def z840 : W := mkw 0x03058020485b2a6a 0xc0c160081216ca9a 0xdf776462d8df267e 0xf7ddd918b637c99f

def z841 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdff76462f8d9267f 0xb7fdd918be36499f

def z842 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x59e0100f00c03f83 0x96780403c0300fe0

def z843 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7ffffe7fffe03f83 0x9fffff9ffff80fe0

def z844 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbae4598ce11e3871 0xeeb9166338478e1c

def z845 : W := mkw 0x0000400002004094 0x0000100000801025 0x67b982112621c1ff 0xd9ee60844988707f

def z846 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x06decffffe000000 0x01b7b3ffff800000

def z847 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb8cef98ce11e3831 0x6e33be6338478e0c

def z848 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xba4ef98ce11e3870 0x6e93be6338478e1c

def z849 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf8198ff001ffc000 0x7e0663fc007ff000

def z850 : W := mkw 0x4c6a0f5b01a49501 0x131a83d6c0692540 0x79e1fe1f01e0ff83 0x9e787f87c0783fe0

def z851 : W := mkw 0x5c6e0f7015f58003 0x171b83dc057d6000 0xfc1feff01fffc000 0x7f07fbfc07fff000

def z852 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0xf804498001ffc000 0x7e011260007ff000

def z853 : W := mkw 0x52610f5b540a2860 0x949843d6d5028a18 0xbd1116731f1e3871 0xef44459cc7c78e1c

def z854 : W := mkw 0x4c2e017001f58003 0x130b805c007d6000 0x901e01f001dfc000 0x6407807c0077f000

def z855 : W := mkw 0x2315c0a4ea5b6afe 0xc8c570293a96dabf 0x861e01f0fe1fc07c 0x6187807c3f87f01f

def z856 : W := mkw 0x4426017000558003 0x1109805c00156000 0x001401f0001fc000 0x0005007c0007f000

def z857 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x30809a0d01e03f81 0x0c20268340780fe0

def z858 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x17ffeffffec02600 0x05fffbffffb00980

def z859 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff7fe462d8d9264e 0xffdff918b6364993

def z860 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0xf808898001ffc000 0x7e022260007ff000

def z861 : W := mkw 0x0b4dce2b4bf977de 0xc2d3738ad2fe5df7 0xf9e1fe0f01f9ffff 0xfe787f83c07e7fff

def z862 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf85ffffe01ffff83 0xfe17ffff807fffe0

def z863 : W := mkw 0x5c6e0f7b15f58003 0x171b83dec57d6000 0xff7feff3dfffc000 0x7fdffbfcf7fff000

def z864 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf7f6472d8d9e64e 0xf7dfd91cb6367993

def z865 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x31e0de0f01e03f83 0x8c783783c0780fe0

def z866 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x3088998c211e3831 0x4c22266308478e0c

def z867 : W := mkw 0x0000400002004094 0x0000100000801025 0xefbbab912727c1ff 0xfbeeeae449c9f07f

def z868 : W := mkw 0x78780fdfb5a00000 0x1e1e03f7ed680000 0x7fffefffffe02602 0x9ffffbfffff80980

def z869 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x57754462d8d9264e 0x95dd5118b6364993

def z870 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x065e49fcfe000000 0x0197927f3f800000

def z871 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf97feff201ffc000 0x7e5ffbfc807ff000

def z872 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf176462d8d9064e 0x37c5d918b6364193

def z873 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x14544462d8d9260c 0x05151118b6364983

def z874 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x061ee9f0fe000000 0x0187ba7c3f800000

def z875 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf710462d8d9264e 0xb7dc4118b6364993

def z876 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfe1feff027ffc000 0x7f87fbfc09fff000

def z877 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xefffeffffe21c04e 0xfbfffbffff887013

def z878 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbafef99ce11ff871 0xeebfbe673847fe1c

def z879 : W := mkw 0x03058020485b2a6a 0xc0c160081216ca9a 0xff7ffde2d9df3e7f 0xffdfff78b677cf9f

def z880 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x3fffffffffc03e01 0x8ffffffffff00f80

def z881 : W := mkw 0x2a590e8fe1aa3d60 0x8a9643a3f86a8f58 0xc30f0783e0fe07f2 0x70c3c1e0f83f81fc

def z882 : W := mkw 0x30500e8fb4000000 0x0c1403a3ed000000 0x07f7ee6ffe000000 0x01fdfb9bff800000

def z883 : W := mkw 0x5c6e0f7b15f58003 0x171b83dec57d6000 0xfdffefff1fffc000 0x7f7ffbffc7fff000

def z884 : W := mkw 0x0000400002004094 0x0000100000801025 0xe9a9a2112621c1ff 0xfa6a68844988707f

def z885 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdff7e663d8d9264e 0xb7fdf998f6364993

def z886 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e5ff8f01fe3f83 0x9e797fe3c07f8fe0

def z887 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07fe8bfffe000000 0x01ffa2ffff800000

def z888 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xd81f67f000ffc000 0x7607d9fc003ff000

def z889 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07f1ee7ffe000000 0x01fc7b9fff800000

def z890 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x065e45f2fe000000 0x0197917cbf800000

def z891 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x11e1fe0f01c03f83 0x84787f83c0700fe0

def z892 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81feff001ffc04e 0xfe07fbfc007ff013

def z893 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x06feedfefe000000 0x01bfbb7fbf800000

def z894 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0xf80e018001ffc000 0x7e038060007ff000

def z895 : W := mkw 0x58680f5b15a01500 0x161a03d6c5680540 0x7ffbfe7f3fe03f83 0x9ffeff9fcff80fe0

def z896 : W := mkw 0x0b4d8e2b49f9374a 0xc2d3638ad27e4dd2 0xa6969a6dd93919cd 0x29a5a69b764e4673

def z897 : W := mkw 0x20100084a0020820 0x0804002128008208 0xb8eef98c211e3831 0xee3bbe6308478e0c

def z898 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x78e0fa0d01e03f83 0x9e383e8340780fe0

def z899 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81feff001ffe602 0xfe07fbfc007ff980

def z900 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x16444462d8d8264c 0x05911118b6360993

def z901 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x07600462d8c0264e 0x81d80118b6300993

def z902 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf81feff101ffc180 0x7e07fbfc407ff060

def z903 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfffffb9ce13ff87f 0xfffffee7384ffe1f

def z904 : W := mkw 0x20100084a0020820 0x0804002128008208 0xbaaef98c211e1871 0xeeabbe630847861c

def z905 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x4141160f00e03f82 0x10504583c0380fe0

def z906 : W := mkw 0x4c6e0f7b01f58003 0x131b83dec07d6000 0xffffefff27ffc000 0x7ffffbffc9fff000

def z907 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfbefff8f21fe3ff3 0xfefbffe3c87f8ffc

def z908 : W := mkw 0x4422015000048001 0x1108805400012000 0xb80ee990011ec000 0x6e03ba640047b000

def z909 : W := mkw 0x18480e0b15a01500 0x06120382c5680540 0x7de1fe0f1fe03f83 0x9f787f83c7f80fe0

def z910 : W := mkw 0x0000400002004094 0x0000100000801025 0x861a02112621c1fc 0x618680844988707f

def z911 : W := mkw 0x0406002000558003 0x0101800800156000 0xb80ee980011fc000 0x6e03ba600047f000

def z912 : W := mkw 0x0000400002004094 0x0000100000801025 0xffbba21126e1e7ff 0xffeee88449b879ff

def z913 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81e4df001ffc000 0x7e07937c007ff000

def z914 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xda666462d8d9264e 0xb6999918b6364993

def z915 : W := mkw 0x3c1e00afb5f58003 0x0f07802bed7d6000 0xffe0000fffffc000 0x7ff80003fffff000

def z916 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x3044598cc11e3831 0x4c11166330478e0c

def z917 : W := mkw 0x4c6e0f7001f59503 0x131b83dc007d6540 0xf8fffffc01ffff83 0xfe3fffff007fffe0

def z918 : W := mkw 0x0000000000000000 0x0000000000000000 0x07776673de000000 0x01ddd99cf7800000

def z919 : W := mkw 0x5c6e0f7b15f58003 0x171b83dec57d6000 0xffbfeff33fffc000 0x7feffbfccffff000

def z920 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xffffe673d8f9e7cf 0xfffff99cf63e79f3

def z921 : W := mkw 0x4c2e017001f59503 0x130b805c007d6540 0xf81e11f001ffff83 0xfe07847c007fffe0

def z922 : W := mkw 0x0406002000558003 0x0101800800156000 0x800e0180001fc000 0x600380600007f000

def z923 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf776672d8f9e64e 0xb7ddd99cb63e7993

def z924 : W := mkw 0x03058020485b2a6a 0xc0c160081216ca9a 0xdf777462d9df3e4e 0xb7dddd18b677cf93

def z925 : W := mkw 0x703001dfb4000000 0x1c0c0077ed000000 0x071e01f3fe000000 0x01c7807cff800000

def z926 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x07ffe673fe000000 0x01fff99cff800000

def z927 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x07710673de000000 0x01dc419cf7800000

def z928 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07110673fe000000 0x01c4419cff800000

def z929 : W := mkw 0x70700fd4b4000000 0x1c1c03f52d000000 0x061f07f0fe000000 0x0187c1fc3f800000

def z930 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf89ffffc01ffd801 0x7e27ffff007ff600

def z931 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x27ffffffff001801 0x09ffffffffc00600

def z932 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x3fffefffff000000 0x0ffffbffffc00000

def z933 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xefffeffffe21c071 0xfbfffbffff88701c

def z934 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x51e15e0f01e03f83 0x94785783c0780fe0

def z935 : W := mkw 0x4426017000558003 0x1109805c00156000 0x000c01f0001ec000 0x4003007c0007b000

def z936 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7df1fe0f01e13f8f 0x9f7c7f83c0784fe3

def z937 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x501feff001ffc000 0x1407fbfc007ff000

def z938 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf9e9ff9f01ffff83 0xfe7a7fe7c07fffe0

def z939 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xa2eef98ce11e1871 0x68bbbe633847861c

def z940 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf80eeb9001ffc000 0x7e03bae4007ff000

def z941 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xc11f07f300ffc782 0x7047c1fcc03ff1e0

def z942 : W := mkw 0x4d6e8f7b09f5970b 0x535ba3dec27d65c2 0xfdffffff19ffff8f 0xff7fffffc67fffe3

def z943 : W := mkw 0x7c7a0fdfb5a48001 0x1f1e83f7ed692000 0xbfffefffff3ec000 0x6ffffbffffcfb000

def z944 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0xbe1ee9f0ff1e0000 0x6f87ba7c3fc78000

def z945 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfffffb8de13f39ff 0xfffffee3784fce7f

def z946 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x27ffefffff060000 0x49fffbffffc18000

def z947 : W := mkw 0x30100084b4000000 0x0c0400212d000000 0x06160060fe000000 0x018580183f800000

def z948 : W := mkw 0x4426017000558003 0x1109805c00156000 0x801f65f0001fc000 0x6007d97c0007f000

def z949 : W := mkw 0x0000400002004094 0x0000100000801025 0x6fb1a2112621c1ff 0x9bec68844988707f

def z950 : W := mkw 0x07078020485da24b 0xc1c1e00812176892 0xdf776462d8dfe64e 0xf7ddd918b637f993

def z951 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x000c01f0fe000000 0x0003007c3f800000

def z952 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfffbfe0f21e13fff 0xfffeff83c8784fff

def z953 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xcf732462d8c1264e 0xb3dcc918b6304993

def z954 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7be7fe0fc1e03f83 0x9ef9ff83f0780fe0

def z955 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf7fede2d8d9264e 0xb7dffb78b6364993

def z956 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79a1ba0d01e03f83 0x9e686e8340780fe0

def z957 : W := mkw 0x02010000400a2860 0x8080400010028a18 0xb8eef98c011e3871 0xee3bbe6300478e1c

def z958 : W := mkw 0x6e7f0ff4e1ffa863 0x9b9fc3fd387fea18 0x42f1167ce0e1f871 0x90bc459f38387e1c

def z959 : W := mkw 0x3010008fb4001500 0x0c040023ed000540 0x5ff7746ffec03f83 0x97fddd1bffb00fe0

def z960 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xfffffdeed9df3e4f 0xffffff7bb677cf93

def z961 : W := mkw 0x0000400002004094 0x0000100000801025 0xe79b82112621c1ff 0x79e6e0844988707f

def z962 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7bebfe0f21e03f83 0x9efaff83c8780fe0

def z963 : W := mkw 0x4426017000558003 0x1109805c00156000 0xb8fef9fc011ff801 0xee3fbe7f0047fe00

def z964 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x10405c0e01c03f83 0x8410170380700fe0

def z965 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x3fffffffff203981 0x8fffffffffc80e60

def z966 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x41e1fe0f00e03f83 0x90787f83c0380fe0

def z967 : W := mkw 0x08484e0b03a05594 0x02121382c0e81565 0x965a5c1e27c1fe7c 0x6596970789f07f9f

def z968 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07f98ffffe000000 0x01fe63ffff800000

def z969 : W := mkw 0x20100084a0020820 0x0804002128008208 0xb888998c211e1831 0x6e2226630847860c

def z970 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x07e4446ffe000000 0x01f9111bff800000

def z971 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x27ffffffff203f83 0x89ffffffffc80fe0

def z972 : W := mkw 0x4426017000558003 0x1109805c00156000 0xc81f21f0001fc000 0x7207c87c0007f000

def z973 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x17ffefffff1e0000 0x05fffbffffc78000

def z974 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x30405c0e01e03f81 0x0c10170380780fe0

def z975 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81f07f001ffc000 0x7e07c1fc007ff000

def z976 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xde564462d8d9264e 0xb7959118b6364993

def z977 : W := mkw 0x4426017000558003 0x1109805c00156000 0x87bfa3f1261fc000 0x61efe8fc4987f000

def z978 : W := mkw 0x4426017000558003 0x1109805c00156000 0xaabea1f0201fc071 0xeaafa87c0807f01c

def z979 : W := mkw 0x78780fdfb5a00000 0x1e1e03f7ed680000 0x7fffffffffe03801 0x9ffffffffff80e00

def z980 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf89feff127ffc000 0x7e27fbfc49fff000

def z981 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb800198c011e3871 0xee00066300478e1c

def z982 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xfffffc6ef9d93e7f 0xffffff1bbe764f9f

def z983 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x6fffeffffee00783 0x9bfffbffffb801e0

def z984 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfffffb9de73e39f3 0xfffffee779cf8e7c

def z985 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf9bffffd01ffd983 0xfe6fffff407ff660

def z986 : W := mkw 0x010480200851020a 0x4041200802144082 0xcf776462d8c1064e 0xb3ddd918b6304193

def z987 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xa09e9bfd013fd981 0x6827a6ff404ff660

def z988 : W := mkw 0x703001dfb4001500 0x1c0c0077ed000540 0x07fe11fffe003f83 0x81ff847fff800fe0

def z989 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x78e0fc0e01e03f83 0x9e383f0380780fe0

def z990 : W := mkw 0x70700fdfb4020820 0x1c1c03f7ed008208 0x07fffffffe001831 0x01ffffffff80060c

def z991 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfbbfeff121ffc1f3 0xfeeffbfc487ff07c

def z992 : W := mkw 0x0808000b01a01500 0x02020002c0680540 0x11e0100f01c03f83 0x84780403c0700fe0

def z993 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x15444462d8d8260e 0x05511118b6360983

def z994 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb2ced98ce11e3871 0x6cb3b66338478e1c

def z995 : W := mkw 0x4c6e0f7b01f58003 0x131b83dec07d6000 0xf91feff301ffc000 0x7e47fbfcc07ff000

def z996 : W := mkw 0x44660f7000558003 0x111983dc00156000 0x801f07f0001fc000 0x6007c1fc0007f000

def z997 : W := mkw 0x7c7a0fdfb5a48001 0x1f1e83f7ed692000 0x07ffeffffe20c000 0x01fffbffff883000

def z998 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07fba67ffe000000 0x01fee99fff800000

def z999 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x200c8bf0013ec000 0x480322fc004fb000

def z1000 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xe80000000039c1ff 0xfa000000000e707f

def z1001 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79efff8f01e03f83 0x9e7bffe3c0780fe0

def z1002 : W := mkw 0x0305c0204a5b6afe 0xc0c170081296dabf 0xf800100001ffffff 0xfe000400007fffff

def z1003 : W := mkw 0x7c7a0fdfb5a48001 0x1f1e83f7ed692000 0x07ffefffff060000 0x01fffbffffc18000

def z1004 : W := mkw 0x70700fdfb4020820 0x1c1c03f7ed008208 0x07ffeffffe060030 0x41fffbffff81800c

def z1005 : W := mkw 0x78780fd4b5a00000 0x1e1e03f52d680000 0x7e1feff0ffe00000 0x1f87fbfc3ff80000

def z1006 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x7ff1fe7fffe03f83 0x9ffc7f9ffff80fe0

def z1007 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x59617e0f01e03f82 0x96585f83c0780fe0

def z1008 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xe81fabf0013fc000 0x7a07eafc004ff000

def z1009 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07eeedeffe000000 0x01fbbb7bff800000

def z1010 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e9ff8f01e63f83 0xde7a7fe3c0798fe0

def z1011 : W := mkw 0x703001dfb4000000 0x1c0c0077ed000000 0x07f0007ffe000000 0x01fc001fff800000

def z1012 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xd01f4ff001ffc000 0x7407d3fc007ff000

def z1013 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfaeffd8ce1de3871 0xfebbff6338778e1c

def z1014 : W := mkw 0x783801d4b5a01500 0x1e0e00752d680540 0x7e1e11f0ffe03f83 0x9f87847c3ff80fe0

def z1015 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x07ffffffff001800 0x01ffffffffc00600

def z1016 : W := mkw 0x0000400002004094 0x0000100000801025 0xed9982112621c1ff 0xfb6660844988707f

def z1017 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xc7776462d8d9064e 0x31ddd918b6364193

def z1018 : W := mkw 0x010480200851020a 0x4041200802144082 0x5f776462d8c1260e 0x97ddd918b6304983

def z1019 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0xb8088b90013ec000 0x6e0222e4004fb000

def z1020 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x02eeeffffe000000 0x00bbbbffff800000

def z1021 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x41e1140f00c03f83 0x90784503c0300fe0

def z1022 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0x06000000e600007c 0x018000003980001f

def z1023 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x077f67f3fe000000 0x01dfd9fcff800000

def z1024 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf89ffffd01ffff83 0xfe27ffff407fffe0

def z1025 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xfbffffff21fffff3 0xfeffffffc87ffffc

def z1026 : W := mkw 0x48680f5b01a01500 0x121a03d6c0680540 0x79f1fe7f01e03f83 0x9e7c7f9fc0780fe0

def z1027 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0x51555fff01ffff82 0x145557ffc07fffe0

def z1028 : W := mkw 0x0000400002004094 0x0000100000801025 0xeffba2132621e7ff 0xfbfee884c98879ff

def z1029 : W := mkw 0x4c6e4f7b03f5d597 0x131b93dec0fd7565 0x4511067306e1c78e 0x1144419cc1b871e3

def z1030 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf85feff201ffe600 0x7e17fbfc807ff980

def z1031 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x38ecf98ce11e3831 0xce3b3e6338478e0c

def z1032 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x05f5efffde000000 0x017d7bfff7800000

def z1033 : W := mkw 0x03058020485b2a6a 0xc0c160081216ca9a 0xdf777462d8d93e7f 0xb7dddd18b6364f9f

def z1034 : W := mkw 0x70700fd4b4000000 0x1c1c03f52d000000 0x061e8bf0fe000000 0x0187a2fc3f800000

def z1035 : W := mkw 0x08480e0001a01500 0x0212038000680540 0x78e1fe0c01e03f83 0x9e387f8300780fe0

def z1036 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdd576462d8d9260e 0x3755d918b6364983

def z1037 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9e1fe0f01e13fcf 0xbe787f83c0784ff3

def z1038 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x51e1fe0f01e03f82 0x14787f83c0780fe0

def z1039 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x7fffffffffe03e00 0x1ffffffffff80f80

def z1040 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfffffb9de71f387f 0xfffffee779c7ce1f

def z1041 : W := mkw 0x4d6e8f7009f5820b 0x535ba3dc027d6082 0xff7feff2d9ffc60e 0x7fdffbfcb67ff183

def z1042 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x07f6006ffe000000 0x01fd801bff800000

def z1043 : W := mkw 0x23118084e80a2a68 0xc8c460213a028a9a 0xbeeef98cf91e387d 0xefbbbe633e478e1f

def z1044 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x5f716462d8c1264e 0x97dc5918b6304993

def z1045 : W := mkw 0x0808000b01a01500 0x02020002c0680540 0x79e0f80f01e03f83 0x9e783e03c0780fe0

def z1046 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x801e09f0011fc000 0x6007827c0047f000

def z1047 : W := mkw 0x0000400002004094 0x0000100000801025 0xefbbba1d2721d9ff 0xfbeeee8749c8767f

def z1048 : W := mkw 0x0000400002004094 0x0000100000801025 0xc7bba2112621c1fe 0x71eee8844988707f

def z1049 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0x55555b9dc73ff98e 0x155556e771cffe63

def z1050 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb8e8f98c211e3871 0xee3a3e6308478e1c

def z1051 : W := mkw 0x0000000000000000 0x0000000000000000 0xbaeef98c211e3871 0xeebbbe6308478e1c

def z1052 : W := mkw 0x70700fdfb4020820 0x1c1c03f7ed008208 0xbfffffffff1e1831 0x6fffffffffc7860c

def z1053 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x07ffeffffec00600 0x01fffbffffb00180

def z1054 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf8445dee01ffff83 0xfe11177b807fffe0

def z1055 : W := mkw 0x58680f5b15a01500 0x161a03d6c5680540 0x79e1fe6f19e03f83 0x9e787f9bc6780fe0

def z1056 : W := mkw 0x0000400002004094 0x0000100000801025 0xfffbfe1f27e1ffff 0xfffeff87c9f87fff

def z1057 : W := mkw 0x4c2e017001f58003 0x130b805c007d6000 0xa01e01f0013fc000 0x6807807c004ff000

def z1058 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x701dcff001ffc000 0x5c0773fc007ff000

def z1059 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf800098001ffc000 0x7e000260007ff000

def z1060 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfffffd8ee1df3e7f 0xffffff63b877cf9f

def z1061 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0xffffffffffe1ff83 0xfffffffffff87fe0

def z1062 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x79e1f60f00e03f83 0x9e787d83c0380fe0

def z1063 : W := mkw 0x2311c084ea0a6afc 0xc8c470213a829abf 0x07e0100ffe003fff 0x81f80403ff800fff

def z1064 : W := mkw 0x23118084e80a2a68 0xc8c460213a028a9a 0xffeffd8ef9de3e7f 0xfffbff63be778f9f

def z1065 : W := mkw 0x0808000b01a01500 0x02020002c0680540 0x41e0100f00e03f83 0x90780403c0380fe0

def z1066 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e9fe0f21e03fb3 0xde7a7f83c8780fec

def z1067 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x57776462d8d9260e 0x15ddd918b6364983

def z1068 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x071f05f2fe000000 0x01c7c17cbf800000

def z1069 : W := mkw 0x4426017000558003 0x1109805c00156000 0x861e01f0001fc04c 0x6187807c0007f013

def z1070 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79617c0e01e03f83 0x9e585f0380780fe0

def z1071 : W := mkw 0x03058020485b2a6a 0xc0c160081216ca9a 0xfffff462f9df3e7f 0xfffffd18be77cf9f

def z1072 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xffffe672f8f9e67f 0xfffff99cbe3e799f

def z1073 : W := mkw 0x0000400002004094 0x0000100000801025 0xefbfa391263fc1ff 0xfbefe8e4498ff07f

def z1074 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xb01ecff001ffc000 0x6c07b3fc007ff000

def z1075 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0xffffffffffe03ff3 0xfffffffffff80ffc

def z1076 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf81feff201ffc600 0x7e07fbfc807ff180

def z1077 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x59e1760f00e03f83 0x96785d83c0380fe0

def z1078 : W := mkw 0x7c7a0fdfb5a49501 0x1f1e83f7ed692540 0x27ffffffff26d981 0x49ffffffffc9b660

def z1079 : W := mkw 0x0c4e0e2b01f59503 0x0313838ac07d6540 0xf9efff8f01ffff83 0xfe7bffe3c07fffe0

def z1080 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbaeefdeef91e3871 0xeebbbf7bbe478e1c

def z1081 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9e7fe0f01f83f83 0xbe79ff83c07e0fe0

def z1082 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x90044de001dfc000 0x640113780077f000

def z1083 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x861e01f0fe01004c 0x2187807c3f804013

def z1084 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf8dfffff01ffff81 0x7e37ffffc07fffe0

def z1085 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e09a0f01e03f83 0x9e782683c0780fe0

def z1086 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x17ffffffffc03f83 0x85fffffffff00fe0

def z1087 : W := mkw 0x4c6e0f7b01f58003 0x131b83dec07d6000 0xffffefffd9ffc000 0x7ffffbfff67ff000

def z1088 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07fe4dfffe000000 0x01ff937fff800000

def z1089 : W := mkw 0x40600f5000000000 0x101803d400000000 0xf81feff0013fc000 0x7e07fbfc004ff000

def z1090 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xffffefffff3fc000 0x7ffffbffffcff000

def z1091 : W := mkw 0x7c7a0fdfb5a48001 0x1f1e83f7ed692000 0x7fffefffffe6c000 0x5ffffbfffff9b000

def z1092 : W := mkw 0x0000400002004094 0x0000100000801025 0xef1b02112621c1ff 0xfbc6c0844988707f

def z1093 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9e1fe0f01fe3f83 0xfe787f83c07f8fe0

def z1094 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x01e0140f00c03f83 0x80780503c0300fe0

def z1095 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf97feff301ffe782 0xfe5ffbfcc07ff9e0

def z1096 : W := mkw 0x23118084e80a2a68 0xc8c460213a028a9a 0xbffffdeef91e3e7f 0xefffff7bbe478f9f

def z1097 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0xf80fef9001fec000 0x7e03fbe4007fb000

def z1098 : W := mkw 0x4c6e0f7001f59503 0x131b83dc007d6540 0xf81ffff001ffd981 0x7e07fffc007ff660

def z1099 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfbfffb9de13ff9f3 0xfefffee7784ffe7c

def z1100 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xefffeffffe2101cf 0xbbfffbffff884073

def z1101 : W := mkw 0x0808000001a01500 0x0202000000680540 0x79e1fa0d01e03f83 0x9e787e8340780fe0

def z1102 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x47ffeffffe21c000 0x11fffbffff887000

def z1103 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfffbfe1f27e13fcf 0xbffeff87c9f84ff3

def z1104 : W := mkw 0x1000000b14000000 0x04000002c5000000 0x07776463de000000 0x01ddd918f7800000

def z1105 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x07170673de000000 0x01c5c19cf7800000

def z1106 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x067e61f0fe000000 0x019f987c3f800000

def z1107 : W := mkw 0x0000400002004094 0x0000100000801025 0xe89ba2112621c1ff 0xfa26e8844988707f

def z1108 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf80ccff001ffc000 0x7e0333fc007ff000

def z1109 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xffbfeff021ffc07f 0xffeffbfc087ff01f

def z1110 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xa0088b90013fc000 0x680222e4004ff000

def z1111 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x9a6e798ce11e3870 0xe69b9e6338478e1c

def z1112 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbbeef98ee11e3e73 0xeefbbe63b8478f9c

def z1113 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x50405c0e01e03f82 0x1410170380780fe0

def z1114 : W := mkw 0x00400e0b00000000 0x00100382c0000000 0x07ffee7ffe000000 0x01fffb9fff800000

def z1115 : W := mkw 0x4426017000558003 0x1109805c00156000 0xa81ea1f0001fc000 0x6a07a87c0007f000

def z1116 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x10c05c0f01c03f81 0x04301703c0700fe0

def z1117 : W := mkw 0x0000400002004094 0x0000100000801025 0xefbfa271fe21c1ff 0xfbefe89c7f88707f

def z1118 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9e1fe0f01e1ff83 0xfe787f83c0787fe0

def z1119 : W := mkw 0x0000000000000000 0x0000000000000000 0xf80ee980013fc000 0x7e03ba60004ff000

def z1120 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf9fffffe01fffe03 0xfe7fffff807fff80

def z1121 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x47110462d8c1064e 0x11c44118b6304193

def z1122 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x4fffeffffe000002 0x93fffbffff800000

def z1123 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xff3feff001ffc000 0x7fcffbfc007ff000

def z1124 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf89feff101ffc181 0x7e27fbfc407ff060

def z1125 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf9ffffff01ffd981 0x7e7fffffc07ff660

def z1126 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x57ffffffffe03f82 0x15fffffffff80fe0

def z1127 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79fbfe1f01e03f83 0x9e7eff87c0780fe0

def z1128 : W := mkw 0x78780fdfb5a21d20 0x1e1e03f7ed688748 0x7fffffffffe63fb3 0xdffffffffff98fec

def z1129 : W := mkw 0x70700fdfb4001500 0x1c1c03f7ed000540 0x6ffffffffe203f83 0x9bffffffff880fe0

def z1130 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdfffe462f8d9264e 0xb7fff918be364993

def z1131 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x10044ff001fec000 0x040113fc007fb000

def z1132 : W := mkw 0x0808000001a01500 0x0202000000680540 0x78e0100c01e03f83 0x9e38040300780fe0

def z1133 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7800180c01e03f83 0x9e00060300780fe0

def z1134 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf7f6462f8d9267e 0xf7dfd918be36499f

def z1135 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf7fe672d8d9264e 0xb7dff99cb6364993

def z1136 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x3efef9fcff003801 0x8fbfbe7f3fc00e00

def z1137 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x90444462d8d9264c 0x24111118b6364993

def z1138 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x008c8bfdfe000000 0x002322ff7f800000

def z1139 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x04544dfede000000 0x0115137fb7800000

def z1140 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x39e0fc0f01c03f83 0x8e783f03c0700fe0

def z1141 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x079f8ffffe000000 0x01e7e3ffff800000

def z1142 : W := mkw 0x74720fdfb4048001 0x1d1c83f7ed012000 0x07ffeffffe06c000 0x41fffbffff81b000

def z1143 : W := mkw 0x0000400002004094 0x0000100000801025 0xeffbea1d2621c1ff 0xfbfefa874988707f

def z1144 : W := mkw 0x78780fdfb5a00000 0x1e1e03f7ed680000 0x47ffeffffee00000 0x11fffbffffb80000

def z1145 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0x30ccdfff01feff81 0x4c3337ffc07fbfe0

def z1146 : W := mkw 0x4c6e0f7b01f58003 0x131b83dec07d6000 0xf85feffe01ffc000 0x7e17fbff807ff000

def z1147 : W := mkw 0x743201d4b4048001 0x1d0c80752d012000 0x061e01f0fe06c000 0x4187807c3f81b000

def z1148 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x27ffeffffe200181 0x09fffbffff880060

def z1149 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x45150462d8d9060e 0x11454118b6364183

def z1150 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xd8176ff001ffc000 0x3605dbfc007ff000

def z1151 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07f54ffffe000000 0x01fd53ffff800000

def z1152 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xffbfeff127ffc183 0xffeffbfc49fff060

def z1153 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x7df5ffffdfe03f83 0x9f7d7ffff7f80fe0

def z1154 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79f1fe1f01e1ff83 0x9e7c7f87c0787fe0

def z1155 : W := mkw 0x0000400002004094 0x0000100000801025 0xffbbea112721c1ff 0xffeefa8449c8707f

def z1156 : W := mkw 0x452681700855820b 0x5149a05c02156082 0xc51f05f218dfc60e 0x7147c17c8637f183

def z1157 : W := mkw 0x4426017000558003 0x1109805c00156000 0x80080190001fc000 0x600200640007f000

def z1158 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf644462d8d9264e 0xb7d91118b6364993

def z1159 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x401507f000ffc000 0x100541fc003ff000

def z1160 : W := mkw 0x70700fdfb4020820 0x1c1c03f7ed008208 0xafffffffff061871 0xebffffffffc1861c

def z1161 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x86160462d8d9064c 0x21858118b6364193

def z1162 : W := mkw 0x452681700855820b 0x5149a05c02156082 0x841e01f0181fc00c 0x6107807c0607f003

def z1163 : W := mkw 0x78784fdfb7a05594 0x1e1e13f7ede81565 0x20889b9d2720d9b1 0x482226e749c8366c

def z1164 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x32ecd98ce11e3871 0xccbb366338478e1c

def z1165 : W := mkw 0x0808000001a01500 0x0202000000680540 0x7840580c01e03f83 0x9e10160300780fe0

def z1166 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x9044598cc11e3870 0x6411166330478e1c

def z1167 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x45510462d8c1260e 0x11544118b6304983

def z1168 : W := mkw 0x0000400002004094 0x0000100000801025 0xcf3b22112621c1fe 0xf3cec8844988707f

def z1169 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x05554673de000000 0x0155519cf7800000

def z1170 : W := mkw 0x0000000b00001500 0x00000002c0000540 0x11e0540f00c03f83 0x84781503c0300fe0

def z1171 : W := mkw 0x4426017000558003 0x1109805c00156000 0xe9bfa3f1003fc183 0xfa6fe8fc400ff060

def z1172 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfffbfe1f27e1ff83 0xfffeff87c9f87fe0

def z1173 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff776462d8f927cf 0xbfddd918b63e49f3

def z1174 : W := mkw 0x0000000000000000 0x0000000000000000 0xb81ee990011fc000 0x6e07ba640047f000

def z1175 : W := mkw 0x0000400002004094 0x0000100000801025 0x47bba2112621c1ff 0x91eee8844988707f

def z1176 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfafffffc21fff871 0xfebfffff087ffe1c

def z1177 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf170462d8d9264e 0xb7c5c118b6364993

def z1178 : W := mkw 0x5c6e0f7b15f59503 0x171b83dec57d6540 0xfdffffff1fffff83 0xff7fffffc7ffffe0

def z1179 : W := mkw 0x5020015014000000 0x1408005405000000 0x06160070de000000 0x0185801c37800000

def z1180 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07f7667ffe000000 0x01fdd99fff800000

def z1181 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81e8bf001ffc000 0x7e07a2fc007ff000

def z1182 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x06100070fe000000 0x0184001c3f800000

def z1183 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x073f21f0fe000000 0x01cfc87c3f800000

def z1184 : W := mkw 0x0808000001a01500 0x0202000000680540 0x79e1fc0e01e03f83 0x9e787f0380780fe0

def z1185 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x06feebfdfe000000 0x01bfbaff7f800000

def z1186 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xba8ef98ce11e1871 0x6ea3be633847861c

def z1187 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x06444deefe000000 0x0191137bbf800000

def z1188 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7ff3fe0f01e03f83 0x9ffcff83c0780fe0

def z1189 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x7815eff001ffc000 0x1e057bfc007ff000

def z1190 : W := mkw 0x44660f7000558003 0x111983dc00156000 0xd81feff000dfc000 0x7607fbfc0037f000

def z1191 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb88ef98c211e3871 0xee23be6308478e1c

def z1192 : W := mkw 0x7c7a0fdfb5a48001 0x1f1e83f7ed692000 0xefffefffff27c000 0x7bfffbffffc9f000

def z1193 : W := mkw 0x0c4e0e2001f58003 0x03138388007d6000 0xf80fef8001ffc000 0x7e03fbe0007ff000

def z1194 : W := mkw 0x4426017000558003 0x1109805c00156000 0xf81fe7f000ffc000 0x7e07f9fc003ff000

def z1195 : W := mkw 0x4c2e017001f58003 0x130b805c007d6000 0xf80401e001ffc000 0x7e010078007ff000

def z1196 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9ebfe0f01e03f83 0xfe7aff83c0780fe0

def z1197 : W := mkw 0x0301800048082248 0xc0c0600012020892 0x5f776462d8c0264e 0x97ddd918b6300993

def z1198 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xffffffff27ffff83 0xffffffffc9ffffe0

def z1199 : W := mkw 0x4c6e0f7001f59503 0x131b83dc007d6540 0xf81feff001ffc782 0x7e07fbfc007ff1e0

def z1200 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x59e17c0f01c03f83 0x96785f03c0700fe0

def z1201 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x7fe5ffefffe03f83 0x9ff97ffbfff80fe0

def z1202 : W := mkw 0x4d6e8f7009f5820b 0x535ba3dc027d6082 0xff3feff219ffc64e 0xffcffbfc867ff193

def z1203 : W := mkw 0x78780fdfb5a00000 0x1e1e03f7ed680000 0xffffeffffffe0000 0x7ffffbffffff8000

def z1204 : W := mkw 0x010480200851020a 0x4041200802144082 0xdf776462d8d9060e 0x37ddd918b6364183

def z1205 : W := mkw 0x0000000000000000 0x0000000000000000 0xb80eeb90013ec000 0x6e03bae4004fb000

def z1206 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e9fe1f27e03f83 0x9e7a7f87c9f80fe0

def z1207 : W := mkw 0x703001dfb4000000 0x1c0c0077ed000000 0x07e401effe000000 0x01f9007bff800000

def z1208 : W := mkw 0x7c7a0fdfb5a49501 0x1f1e83f7ed692540 0x7fffffffffe6ff83 0xdffffffffff9bfe0

def z1209 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbefef99ce71e3871 0xefbfbe6739c78e1c

def z1210 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x05ddcffffe000000 0x017773ffff800000

def z1211 : W := mkw 0x23118084e80a2a68 0xc8c460213a028a9a 0xbaeef98ce11e3e7f 0xeebbbe6338478f9f

def z1212 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xc7770462d8d9264e 0xb1ddc118b6364993

def z1213 : W := mkw 0x4426017000558003 0x1109805c00156000 0x801fa3f0001fc000 0x6007e8fc0007f000

def z1214 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0x300ccb90013ec000 0x4c0332e4004fb000

def z1215 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfbefff8fe1fe3ff3 0xfefbffe3f87f8ffc

def z1216 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf9bfeff101ffc000 0x7e6ffbfc407ff000

def z1217 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x069e89fcfe000000 0x01a7a27f3f800000

def z1218 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdfbba21126d9264e 0xb7eee88449b64993

def z1219 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x10144df001dfc000 0x0405137c0077f000

def z1220 : W := mkw 0x0808000001a01500 0x0202000000680540 0x7880980c01e03f83 0x9e20260300780fe0

def z1221 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf7f65e2d8df264e 0xf7dfd978b637c993

def z1222 : W := mkw 0x4d6e8f7b09f5970b 0x535ba3dec27d65c2 0xfd1feff319ffc78e 0x7f47fbfcc67ff1e3

def z1223 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf9ffefff01ffc782 0x7e7ffbffc07ff1e0

def z1224 : W := mkw 0x4426017000558003 0x1109805c00156000 0x901e45f000dfc000 0x6407917c0037f000

def z1225 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x1044598cc11e3871 0x8411166330478e1c

def z1226 : W := mkw 0x0000400002004094 0x0000100000801025 0xaebaa2112621c1fd 0xebaea8844988707f

def z1227 : W := mkw 0x0000000000000000 0x0000000000000000 0x79e1fe0f01e03f83 0x9e787f83c0780fe0

def z1228 : W := mkw 0x0004002000510002 0x0001000800144000 0xf81feff001ffc000 0x7e07fbfc007ff000

def z1229 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x077feff3de000000 0x01dffbfcf7800000

def z1230 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff776462d9df264e 0xffddd918b677c993

def z1231 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x32eef98ce11e3831 0x4cbbbe6338478e0c

def z1232 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x30ccdfffffe03f81 0x0c3337fffff80fe0

def z1233 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf91feff101ffc182 0x7e47fbfc407ff060

def z1234 : W := mkw 0x0c0e002001f59503 0x03038008007d6540 0xf8eef98c01ffff83 0xfe3bbe63007fffe0

def z1235 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0xf81feb90013fc000 0x7e07fae4004ff000

def z1236 : W := mkw 0x48680f5b01a01500 0x121a03d6c0680540 0x7fffffffd9e03f83 0x9ffffffff6780fe0

def z1237 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x9ae6798ce11e3871 0xa6b99e6338478e1c

def z1238 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x92ee598ce11e3871 0xe4bb966338478e1c

def z1239 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x17776462d8d8264e 0x85ddd918b6360993

def z1240 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x0551067fde000000 0x0154419ff7800000

def z1241 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf87feff001ffe000 0xfe1ffbfc007ff800

def z1242 : W := mkw 0x4426017000558003 0x1109805c00156000 0xa01e89f0011fc000 0x6807a27c0047f000

def z1243 : W := mkw 0x03058020485b2a6a 0xc0c160081216ca9a 0xfff7fc6ed9df3e7f 0xfffdff1bb677cf9f

def z1244 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x07ffeffffe200180 0x01fffbffff880060

def z1245 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0xee1fa3f0fe21c000 0x7b87e8fc3f887000

def z1246 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf8889b9d01ffff83 0xfe2226e7407fffe0

def z1247 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x50444462d8d9260e 0x14111118b6364983

def z1248 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfd1feff001ffc00e 0x7f47fbfc007ff003

def z1249 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x1fffeffffe002000 0x87fffbffff800800

def z1250 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x07ffedeffe000000 0x01fffb7bff800000

def z1251 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07fffffffe003801 0x81ffffffff800e00

def z1252 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfaeef98ce13ff871 0xfebbbe63384ffe1c

def z1253 : W := mkw 0x0808000b01a01500 0x02020002c0680540 0x79e1b20f01e03f83 0x9e786c83c0780fe0

def z1254 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07ffeffffe002602 0x81fffbffff800980

def z1255 : W := mkw 0x08480e0001a00000 0x0212038000680000 0xf81fef9001ffc000 0x7e07fbe4007ff000

def z1256 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbffff98ce11e3871 0xeffffe6338478e1c

def z1257 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x05444defde000000 0x0151137bf7800000

def z1258 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbbeef98de11e39f3 0xeefbbe6378478e7c

def z1259 : W := mkw 0x78780fdfb5a00000 0x1e1e03f7ed680000 0x7fffefffffe00183 0x9ffffbfffff80060

def z1260 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x01edeffffe000000 0x007b7bffff800000

def z1261 : W := mkw 0x44660f7000558003 0x111983dc00156000 0xe81feff0003fc000 0x7a07fbfc000ff000

def z1262 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf9ffffff01fffe00 0x7e7fffffc07fff80

def z1263 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x87ffeffffe1e0000 0x61fffbffff878000

def z1264 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xd7574462d8d9264e 0x35d5d118b6364993

def z1265 : W := mkw 0x0f0fc0204bfde2df 0xc3c3f00812ff78b7 0xf800000001ffe7ff 0xfe000000007ff9ff

def z1266 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf8154ff001ffc000 0x7e0553fc007ff000

def z1267 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x861e01f0fe1e0000 0x6187807c3f878000

def z1268 : W := mkw 0x4426017000558003 0x1109805c00156000 0x801ee9f0001fc000 0x6007ba7c0007f000

def z1269 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfe1feff001ffc04c 0x7f87fbfc007ff013

def z1270 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x00444fffde000000 0x001113fff7800000

def z1271 : W := mkw 0x0000000000000000 0x0000000000000000 0xf9fffb9d013ff983 0xfe7ffee7404ffe60

def z1272 : W := mkw 0x5c6e0f7b15f58003 0x171b83dec57d6000 0xf81feff219ffc000 0x7e07fbfc867ff000

def z1273 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfff7fe6fd9e13fcf 0xbffdff9bf6784ff3

def z1274 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7fe1fe0f27e03f83 0x9ff87f83c9f80fe0

def z1275 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb84ef98cc11e3871 0xee13be6330478e1c

def z1276 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf809ef9001ffc000 0x7e027be4007ff000

def z1277 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x87ffeffffe01004c 0x21fffbffff804013

def z1278 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xffffeff3ffffc000 0x7ffffbfcfffff000

def z1279 : W := mkw 0x5c6e0f7b15f58003 0x171b83dec57d6000 0xf81feff107ffc000 0x7e07fbfc41fff000

def z1280 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf95fffff01ffff82 0x7e57ffffc07fffe0

def z1281 : W := mkw 0x0000000000000000 0x0000000000000000 0x061e0070fe000000 0x0187801c3f800000

def z1282 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79f7fe6f01e03f83 0x9e7dff9bc0780fe0

def z1283 : W := mkw 0x4c6e0f7001f59503 0x131b83dc007d6540 0xf97ffff201ffff83 0xfe5ffffc807fffe0

def z1284 : W := mkw 0x0000400002004094 0x0000100000801025 0xeffba213fe21c1ff 0xfbfee884ff88707f

def z1285 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfbfbfe1f21e1fff3 0xfefeff87c8787ffc

def z1286 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0xffffffffffe13fcf 0xbffffffffff84ff3

def z1287 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0x02e0100ce00039ff 0x80b8040338000e7f

def z1288 : W := mkw 0x48680f5b01a01500 0x121a03d6c0680540 0x7fffffff27e03f83 0x9fffffffc9f80fe0

def z1289 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7fe1fe0fd9e03f83 0x9ff87f83f6780fe0

def z1290 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xe81fa7f000ffc000 0x7a07e9fc003ff000

def z1291 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e05c0f01e03f83 0x9e781703c0780fe0

def z1292 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x820e198ce11e1870 0x608386633847861c

def z1293 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbaaab98c211e3871 0xeeaaae6308478e1c

def z1294 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x97764462d8d9264e 0xa5dd9118b6364993

def z1295 : W := mkw 0x44660f7000558003 0x111983dc00156000 0x801e4df0001fc000 0x6007937c0007f000

def z1296 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x50044de001ffc000 0x14011378007ff000

def z1297 : W := mkw 0x0000000000000000 0x0000000000000000 0x077f6472fe000000 0x01dfd91cbf800000

def z1298 : W := mkw 0x0000400002004094 0x0000100000801025 0xa7bba2112621c1fd 0x69eee8844988707f

def z1299 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0x07a00001e60001ff 0x81e800007980007f

def z1300 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0x905e5dfe01dffe00 0x6417977f8077ff80

def z1301 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xffbfeff127ffc071 0xffeffbfc49fff01c

def z1302 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf9ffeff301ffe783 0xfe7ffbfcc07ff9e0

def z1303 : W := mkw 0x70700fdfb4001500 0x1c1c03f7ed000540 0x07fffffffe003e00 0x01ffffffff800f80

def z1304 : W := mkw 0x0c4a0e0b01a49501 0x03128382c0692540 0x79e1fe0f01e6ff83 0xde787f83c079bfe0

def z1305 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xf9e1e60300f9e7ff 0xfe787980c03e79ff

def z1306 : W := mkw 0x23118084e80a2a68 0xc8c460213a028a9a 0xbaeef98ef91e3e71 0xeebbbe63be478f9c

def z1307 : W := mkw 0x010480200851020a 0x4041200802144082 0x45554462d8c1060e 0x11555118b6304183

def z1308 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xb8e4f98cc11e3871 0xee393e6330478e1c

def z1309 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbfeef98de71e3871 0xeffbbe6379c78e1c

def z1310 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x7fffffffffe01981 0x1ffffffffff80660

def z1311 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf776de2d9df264e 0xb7dddb78b677c993

def z1312 : W := mkw 0x703001dfb4000000 0x1c0c0077ed000000 0x07fee9fffe000000 0x01ffba7fff800000

def z1313 : W := mkw 0x70700fd4b4000000 0x1c1c03f52d000000 0x06ffeffcfe000000 0x01bffbff3f800000

def z1314 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x301feff001fec000 0x4c07fbfc007fb000

def z1315 : W := mkw 0x0000400002004094 0x0000100000801025 0xffffe673fee1e7ff 0xfffff99cffb879ff

def z1316 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x069feffdfe000000 0x01a7fbff7f800000

def z1317 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x67ffffffffe01f83 0x19fffffffff807e0

def z1318 : W := mkw 0x20100084a0020820 0x0804002128008208 0xbaeef98ce11e1831 0x6ebbbe633847860c

def z1319 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x7fffefffffe00782 0x1ffffbfffff801e0

def z1320 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x7fffffffffc03e03 0x9ffffffffff00f80

def z1321 : W := mkw 0x0000000000000000 0x0000000000000000 0xe81fa390003fc000 0x7a07e8e4000ff000

def z1322 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfafff98ce11f3871 0xfebffe633847ce1c

def z1323 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x801e05f000dfc000 0x6007817c0037f000

def z1324 : W := mkw 0x70700fdfb4020820 0x1c1c03f7ed008208 0x07ffffffff061800 0x01ffffffffc18600

def z1325 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0xcf3f21f0fe01004e 0xb3cfc87c3f804013

def z1326 : W := mkw 0x0000400002004094 0x0000100000801025 0xefffe211e621c1ff 0xfbfff8847988707f

def z1327 : W := mkw 0x7c7a0fdfb5a68821 0x1f1e83f7ed69a208 0x27ffffffff26d831 0x49ffffffffc9b60c

def z1328 : W := mkw 0x010480200851020a 0x4041200802144082 0x47710462d8c1060e 0x11dc4118b6304183

def z1329 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x208c998ce11e1831 0x482326633847860c

def z1330 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7841fe0e01e03f83 0x9e107f8380780fe0

def z1331 : W := mkw 0x78780fdfb5a00000 0x1e1e03f7ed680000 0x27ffefffff200000 0x09fffbffffc80000

def z1332 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xffffe673fef927cf 0xbffff99cffbe49f3

def z1333 : W := mkw 0x48680f5b01a01500 0x121a03d6c0680540 0xf9ffffff01fe3f83 0xfe7fffffc07f8fe0

def z1334 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfffffdeef91f387f 0xffffff7bbe47ce1f

def z1335 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xba66798cc11e3871 0xee999e6330478e1c

def z1336 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf9bfeff301ffc783 0xfe6ffbfcc07ff1e0

def z1337 : W := mkw 0x20100084a0020820 0x0804002128008208 0x308cd98c211e1831 0x4c2336630847860c

def z1338 : W := mkw 0x4426017000558003 0x1109805c00156000 0xd81e01f000dfc000 0x7607807c0037f000

def z1339 : W := mkw 0x2211408fe20a7df4 0x88845023f8829f7d 0x07e0100fe6003fff 0x81f80403f9800fff

def z1340 : W := mkw 0x0000400002004094 0x0000100000801025 0xffbfe2112639c1ff 0xffeff884498e707f

def z1341 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xff7feff2d9ffc04e 0xffdffbfcb67ff013

def z1342 : W := mkw 0x4c6e0f7001f59503 0x131b83dc007d6540 0xf81ffff001fffe00 0x7e07fffc007fff80

def z1343 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x071f03f1fe000000 0x01c7c0fc7f800000

def z1344 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07bfabfdfe000000 0x01efeaff7f800000

def z1345 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xeafbb21ce021f871 0xfabeec8738087e1c

def z1346 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xff7feff2d9ffe602 0xffdffbfcb67ff980

def z1347 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf9e5ffef01ffff83 0xfe797ffbc07fffe0

def z1348 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x061f65f0fe000000 0x0187d97c3f800000

def z1349 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x065feffefe000000 0x0197fbffbf800000

def z1350 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdff76463fed9264e 0xb7fdd918ffb64993

def z1351 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x37ffffffffe03f81 0x0dfffffffff80fe0

def z1352 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x061e05f2fe000000 0x0187817cbf800000

def z1353 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x780deff001fec000 0x5e037bfc007fb000

def z1354 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf776673ded9264e 0xb7ddd99cf7b64993

def z1355 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x004c4dfefe000000 0x0013137fbf800000

def z1356 : W := mkw 0x4426017000558003 0x1109805c00156000 0x821e01f0201fc070 0x6087807c0807f01c

def z1357 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x55555fffdfe03f82 0x155557fff7f80fe0

def z1358 : W := mkw 0x4c6a0f5b01a49501 0x131a83d6c0692540 0x79ffffff01e6ff83 0xde7fffffc079bfe0

def z1359 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf8fffffd01fff981 0xfe3fffff407ffe60

def z1360 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07ff07fffe000000 0x01ffc1ffff800000

def z1361 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07bfa7f3fe000000 0x01efe9fcff800000

def z1362 : W := mkw 0x4d6e8f7009f5820b 0x535ba3dc027d6082 0xfc1feff019ffc00c 0x7f07fbfc067ff003

def z1363 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfffffdeef9de3e73 0xffffff7bbe778f9c

def z1364 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf8ffeffc01ffc000 0x7e3ffbff007ff000

def z1365 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbefef98ce11f387d 0xefbfbe633847ce1f

def z1366 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xb80eeff001fec000 0x6e03bbfc007fb000

def z1367 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x11405c0f01c03f82 0x04501703c0700fe0

def z1368 : W := mkw 0x40600f5000000000 0x101803d400000000 0x07ffeff3fe000000 0x01fffbfcff800000

def z1369 : W := mkw 0x20100084a0000000 0x0804002128000000 0x07ffeffffe000000 0x01fffbffff800000

def z1370 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e5fe6fd9e03f83 0x9e797f9bf6780fe0

def z1371 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x801e03f0003fc000 0x600780fc000ff000

def z1372 : W := mkw 0x44660f7000558003 0x111983dc00156000 0xb81feff0011fc000 0x6e07fbfc0047f000

def z1373 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbaeefb9ce13ef871 0xeebbbee7384fbe1c

def z1374 : W := mkw 0x0000400002004094 0x0000100000801025 0xbfaee981271e01ff 0xefebba6049c7807f

def z1375 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7be1fe0f21e03ff3 0x9ef87f83c8780ffc

def z1376 : W := mkw 0x50600f5b14000000 0x141803d6c5000000 0x07f7ee7fde000000 0x01fdfb9ff7800000

def z1377 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf91ffff301ffff83 0xfe47fffcc07fffe0

def z1378 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0xaebea1f0fe000071 0xebafa87c3f80001c

def z1379 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x61e19e0f01e03f83 0x98786783c0780fe0

def z1380 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x00c44deffe000000 0x0031137bff800000

def z1381 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfaeef98ce13e39f3 0xfebbbe63384f8e7c

def z1382 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x5d756462d8d9260e 0x975d5918b6364983

def z1383 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0x7fe1fa0de72039ff 0x9ff87e8379c80e7f

def z1384 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x100c4df001dec000 0x4403137c0077b000

def z1385 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf91feff201ffc602 0x7e47fbfc807ff180

def z1386 : W := mkw 0x4426017000558003 0x1109805c00156000 0x877f65f2d81fc000 0x61dfd97cb607f000

def z1387 : W := mkw 0x0000400002004094 0x0000100000801025 0xefb102112621c1ff 0xfbec40844988707f

def z1388 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbfffffffff1e3871 0xefffffffffc78e1c

def z1389 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf7f6472fed9264e 0xb7dfd91cbfb64993

def z1390 : W := mkw 0x5426017014558003 0x1509805c05156000 0x841e01f01e1fc000 0x6107807c0787f000

def z1391 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xffbfeff127ffc04e 0xffeffbfc49fff013

def z1392 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfffbfe1f01e1ffcf 0xfffeff87c0787ff3

def z1393 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfbe3fe0f01e03fc3 0xbef8ff83c0780ff0

def z1394 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xb81eebf0013fc000 0x6e07bafc004ff000

def z1395 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07eccffffe000000 0x01fb33ffff800000

def z1396 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xd81f6df001dfc000 0x7607db7c0077f000

def z1397 : W := mkw 0x4c6a0f5b01a49501 0x131a83d6c0692540 0xb8eefb9d013ef981 0xee3bbee7404fbe60

def z1398 : W := mkw 0x5020015014000000 0x1408005405000000 0x07776472de000000 0x01ddd91cb7800000

def z1399 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x5fffffffffc03e02 0x97fffffffff00f80

def z1400 : W := mkw 0x4426017000558003 0x1109805c00156000 0x861e01f0261fc000 0x6187807c0987f000

def z1401 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xe01f8ff001ffc000 0x7807e3fc007ff000

def z1402 : W := mkw 0x0000400002004094 0x0000100000801025 0xffbbe61126e1c1ff 0xffeef98449b8707f

def z1403 : W := mkw 0x4c2e017001f58003 0x130b805c007d6000 0xf81f65f001ffc000 0x7e07d97c007ff000

def z1404 : W := mkw 0x0000400002004094 0x0000100000801025 0xc7bb02112621c1ff 0xf1eec0844988707f

def z1405 : W := mkw 0x70700fdfb4001500 0x1c1c03f7ed000540 0x3fffffffff003f83 0x8fffffffffc00fe0

def z1406 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbaeefb8de13e39f1 0xeebbbee3784f8e7c

def z1407 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf85ffffc01fff800 0x7e17ffff007ffe00

def z1408 : W := mkw 0x0808000b01a01500 0x02020002c0680540 0x7840100e01e03f83 0x9e10040380780fe0

def z1409 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf89feff021ffc031 0x7e27fbfc087ff00c

def z1410 : W := mkw 0x48680f5b01a01500 0x121a03d6c0680540 0xf9ffffff01e1ff83 0xfe7fffffc0787fe0

def z1411 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfd1feff219ffc000 0x7f47fbfc867ff000

def z1412 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xfff7fe6fd9f93fcf 0xbffdff9bf67e4ff3

def z1413 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xa088998c211e1871 0x682226630847861c

def z1414 : W := mkw 0x78780fdfb5a00000 0x1e1e03f7ed680000 0x17ffefffffc00000 0x05fffbfffff00000

def z1415 : W := mkw 0x0000000000000000 0x0000000000000000 0x801e0190001fc000 0x600780640007f000

def z1416 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x06fe01fcfe000000 0x01bf807f3f800000

def z1417 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x2fffeffffe000001 0x8bfffbffff800000

def z1418 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x47f1167ffee03f83 0x91fc459fffb80fe0

def z1419 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x06bea1f0fe000000 0x01afa87c3f800000

def z1420 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7881fe0d01e03f83 0x9e207f8340780fe0

def z1421 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xa2ee998ce11e3871 0xe8bba66338478e1c

def z1422 : W := mkw 0x4d6e8f7009f5820b 0x535ba3dc027d6082 0xf81feff001ffc60e 0x7e07fbfc007ff183

def z1423 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xc01feff000ffc000 0x7007fbfc003ff000

def z1424 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfbeff98ce11e3873 0xfefbfe6338478e1c

def z1425 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xffffede2f9df267f 0xfffffb78be77c99f

def z1426 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x07ffedfefe000000 0x01fffb7fbf800000

def z1427 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff776462d8d9267f 0xffddd918b636499f

def z1428 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x061e09fcfe000000 0x0187827f3f800000

def z1429 : W := mkw 0x58680f5b15a01500 0x161a03d6c5680540 0x79e1fe1f07e03f83 0x9e787f87c1f80fe0

def z1430 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfaeef98ce11f387f 0xfebbbe633847ce1f

def z1431 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xff7feff201ffe64e 0xffdffbfc807ff993

def z1432 : W := mkw 0x0000000000000000 0x0000000000000000 0x07f76463fe000000 0x01fdd918ff800000

def z1433 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf81ffffc01ffd800 0x7e07ffff007ff600

def z1434 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x27ffeffffe000031 0x49fffbffff80000c

def z1435 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff77e662d8f9264e 0xbfddf998b63e4993

def z1436 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xb81eedf001dfc000 0x6e07bb7c0077f000

def z1437 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x07ffe67ffe000000 0x01fff99fff800000

def z1438 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfa7feff0c1ffc000 0x7e9ffbfc307ff000

def z1439 : W := mkw 0x0808000b01a01500 0x02020002c0680540 0x79e1740f01e03f83 0x9e785d03c0780fe0

def z1440 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xd8576462d8d9264e 0xb615d918b6364993

def z1441 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xba4e598ce11e3871 0xee93966338478e1c

def z1442 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xffffffff01ffffcf 0xffffffffc07ffff3

def z1443 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdf776663d8f927ce 0xb7ddd998f63e49f3

def z1444 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x92eef98ce11e3870 0x64bbbe6338478e1c

def z1445 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0x02e0100de60039f1 0x80b8040379800e7c

def z1446 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbbeffb8de11e3871 0xeefbfee378478e1c

def z1447 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xffffffffd9ffff83 0xfffffffff67fffe0

def z1448 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07776fffde000000 0x01dddbfff7800000

def z1449 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x78c1fe0f01e03f81 0x1e307f83c0780fe0

def z1450 : W := mkw 0x4c6e0f7b01f58003 0x131b83dec07d6000 0xf89feffd01ffc000 0x7e27fbff407ff000

def z1451 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf8bfeff001ffc001 0xfe2ffbfc007ff000

def z1452 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x6fffeffffe200000 0x1bfffbffff880000

def z1453 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbfeef98ef91e3871 0xeffbbe63be478e1c

def z1454 : W := mkw 0x0000400002004094 0x0000100000801025 0xee9ba2112621c1fd 0x7ba6e8844988707f

def z1455 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x79edffffffe03f83 0x9e7b7ffffff80fe0

def z1456 : W := mkw 0x703001dfb4000000 0x1c0c0077ed000000 0x07ffa3fffe000000 0x01ffe8ffff800000

def z1457 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfaeef98ce1de3e73 0xfebbbe6338778f9c

def z1458 : W := mkw 0x22114084e20a68f4 0x8884502138829a3d 0x06e0100ce600387d 0x81b8040339800e1f

def z1459 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x861e01f0fe000070 0x6187807c3f80001c

def z1460 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xde576462d8d9264c 0x3795d918b6364993

def z1461 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbbeffd8ee11e3871 0xeefbff63b8478e1c

def z1462 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbfeef98ce11e387f 0xeffbbe6338478e1f

def z1463 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e1160f01e03f83 0x9e784583c0780fe0

def z1464 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xffffe673fed9267f 0xfffff99cffb6499f

def z1465 : W := mkw 0x0000000000000000 0x0000000000000000 0x07bfa271fe000000 0x01efe89c7f800000

def z1466 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff77ec62d9d9264e 0xbfddfb18b6764993

def z1467 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81feff001ffc183 0xfe07fbfc007ff060

def z1468 : W := mkw 0x58680f5b15a01500 0x161a03d6c5680540 0x7dffffff1fe03f83 0x9f7fffffc7f80fe0

def z1469 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7fe1fe0f01e03fcf 0x9ff87f83c0780ff3

def z1470 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xd800000000d9e67e 0xf60000000036799f

def z1471 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0x79f5ffff01ffff83 0x9e7d7fffc07fffe0

def z1472 : W := mkw 0x48680f5b01a01500 0x121a03d6c0680540 0x79e5ffef01e03f83 0x9e797ffbc0780fe0

def z1473 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79e9fe1f01e0ff83 0xde7a7f87c0783fe0

def z1474 : W := mkw 0x70700fd4b4000000 0x1c1c03f52d000000 0x07bfeff1fe000000 0x01effbfc7f800000

def z1475 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x7fffffffff203983 0x9fffffffffc80e60

def z1476 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff776462d8f9e64e 0xffddd918b63e7993

def z1477 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfabfeff021ffc000 0x7eaffbfc087ff000

def z1478 : W := mkw 0x0b0dc0204bf977de 0xc2c3700812fe5df7 0xf800100001f9ffff 0xfe000400007e7fff

def z1479 : W := mkw 0x78780fdfb5a00000 0x1e1e03f7ed680000 0xffffefffffe1c000 0x7ffffbfffff87000

def z1480 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xefffeffffe01007f 0xfbfffbffff80401f

def z1481 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xff7feff2d9ffe64e 0xffdffbfcb67ff993

def z1482 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbaeefb9de71e3871 0xeebbbee779c78e1c

def z1483 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x9e766462d8d9264c 0xa79d9918b6364993

def z1484 : W := mkw 0x703001d4b4000000 0x1c0c00752d000000 0x069e83f1fe000000 0x01a7a0fc7f800000

def z1485 : W := mkw 0x0000400002004094 0x0000100000801025 0xefbba6733e21c1ff 0xfbeee99ccf88707f

def z1486 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x69e1b60f00e03f83 0x9a786d83c0380fe0

def z1487 : W := mkw 0x4c6e0f7b01f58003 0x131b83dec07d6000 0xf9ffefff01ffc183 0xfe7ffbffc07ff060

def z1488 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xbfffffffff003871 0xefffffffffc00e1c

def z1489 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x79415e0f01e03f83 0x9e505783c0780fe0

def z1490 : W := mkw 0x4426017000558003 0x1109805c00156000 0xe81e01f0003fc000 0x7a07807c000ff000

def z1491 : W := mkw 0x0000400002004094 0x0000100000801025 0xefbfeb912621c1ff 0xfbeffae44988707f

def z1492 : W := mkw 0x030580204859224a 0xc0c1600812164892 0x10444462d8d8264e 0x84111118b6360993

def z1493 : W := mkw 0x4c6e0f7b01f59503 0x131b83dec07d6540 0xf8fffffe01fffe01 0xfe3fffff807fff80

def z1494 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x30088b9001fec000 0x4c0222e4007fb000

def z1495 : W := mkw 0x4426017000558003 0x1109805c00156000 0xb81e01f0011fc000 0x6e07807c0047f000

def z1496 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0xafffeffffe000000 0x6bfffbffff800000

def z1497 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81ffff001fff801 0xfe07fffc007ffe00

def z1498 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x055fefffde000000 0x0157fbfff7800000

def z1499 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xd800000000f9e7ce 0xb6000000003e79f3

def z1500 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xffbfeff101ffc1cf 0xffeffbfc407ff073

def z1501 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf80eede001ffc000 0x7e03bb78007ff000

def z1502 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x12eef98ce11e3871 0x84bbbe6338478e1c

def z1503 : W := mkw 0x0000400002004094 0x0000100000801025 0xeffbe6132621c1ff 0xfbfef984c988707f

def z1504 : W := mkw 0x0808000b01a01500 0x02020002c0680540 0x7880100d01e03f83 0x9e20040340780fe0

def z1505 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x38e0fe0f01e03f81 0x8e383f83c0780fe0

def z1506 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x7fffeffffee02783 0x9ffffbffffb809e0

def z1507 : W := mkw 0x70700fd4b4000000 0x1c1c03f52d000000 0x077feff2fe000000 0x01dffbfcbf800000

def z1508 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7df1fe1f07e03f83 0x9f7c7f87c1f80fe0

def z1509 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0x104c598ce11e3830 0x4413166338478e0c

def z1510 : W := mkw 0x0000400002004094 0x0000100000801025 0xffbba211273fc1ff 0xffeee88449cff07f

def z1511 : W := mkw 0x3211408ff60a68f4 0x8c845023fd829a3d 0x07e0100ffe0039ff 0x81f80403ff800e7f

def z1512 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07ffeffffe00004e 0x81fffbffff800013

def z1513 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf81bab9001ffc000 0x7e06eae4007ff000

def z1514 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfd1feff107ffc000 0x7f47fbfc41fff000

def z1515 : W := mkw 0x0000400002004094 0x0000100000801025 0xa7ba82112621c1ff 0xe9eea0844988707f

def z1516 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xfff7e462d8d9264f 0xbffdf918b6364993

def z1517 : W := mkw 0x703001dfb4000000 0x1c0c0077ed000000 0x069e01fdfe000000 0x01a7807f7f800000

def z1518 : W := mkw 0x4d6e8f7009f5820b 0x535ba3dc027d6082 0xfd7feff219ffe60e 0xff5ffbfc867ff983

def z1519 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xffffe673fef9e64e 0xfffff99cffbe7993

def z1520 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xfffbfe1f27e03ff3 0xfffeff87c9f80ffc

def z1521 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x00dfeffffe000000 0x0037fbffff800000

def z1522 : W := mkw 0x44660f7000558003 0x111983dc00156000 0x801e8bf0001fc000 0x6007a2fc0007f000

def z1523 : W := mkw 0x4426017000558003 0x1109805c00156000 0x981e61f0001fc000 0x6607987c0007f000

def z1524 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x9fffeffffe180000 0x27fffbffff860000

def z1525 : W := mkw 0x0000400002004094 0x0000100000801025 0xef1ba2112621c1fe 0x7bc6e8844988707f

def z1526 : W := mkw 0x4c6e0f7b01f58003 0x131b83dec07d6000 0xf9ffffff01fff801 0xfe7fffffc07ffe00

def z1527 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x78c0de0f01e03f83 0x9e303783c0780fe0

def z1528 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x901feff001dfc000 0x6407fbfc0077f000

def z1529 : W := mkw 0x78780fdfb5a01500 0x1e1e03f7ed680540 0x269e9bfdff201981 0x09a7a6ff7fc80660

def z1530 : W := mkw 0x4426017000558003 0x1109805c00156000 0xa01e83f0003fc000 0x6807a0fc000ff000

def z1531 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0x30044de001fec000 0x4c011378007fb000

def z1532 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x47ffeffffe01000e 0x11fffbffff804003

def z1533 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xfa1feff021ffc070 0x7e87fbfc087ff01c

def z1534 : W := mkw 0x4426017000558003 0x1109805c00156000 0xd97f65f200dfe602 0xf65fd97c8037f980

def z1535 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xdff76463d8d927cf 0xb7fdd918f63649f3

def z1536 : W := mkw 0x0c0a000001a48001 0x0302800000692000 0xb80ee980013ec000 0x6e03ba60004fb000

def z1537 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xfffffb9de73ff871 0xfffffee779cffe1c

def z1538 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x077f6dfefe000000 0x01dfdb7fbf800000

def z1539 : W := mkw 0x22110084e00a2860 0x8884402138028a18 0xbafffb9ce11e3871 0xeebffee738478e1c

def z1540 : W := mkw 0x3010008fb4000000 0x0c040023ed000000 0x07f1046ffe000000 0x01fc411bff800000

def z1541 : W := mkw 0x4426017000558003 0x1109805c00156000 0xc01f05f000dfc000 0x7007c17c0037f000

def z1542 : W := mkw 0x78780fdfb5a21d20 0x1e1e03f7ed688748 0x27ffffffff2619b1 0x49ffffffffc9866c

def z1543 : W := mkw 0x4c6a0f5001a48001 0x131a83d400692000 0xa00e8b90013ec000 0x6803a2e4004fb000

def z1544 : W := mkw 0x0c0e002001f58003 0x03038008007d6000 0xf81feb9001ffc000 0x7e07fae4007ff000

def z1545 : W := mkw 0x70700fdfb4001500 0x1c1c03f7ed000540 0x07ffeffffe000782 0x01fffbffff8001e0

def z1546 : W := mkw 0x703001dfb4000000 0x1c0c0077ed000000 0x065e01fefe000000 0x0197807fbf800000

def z1547 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x5fffeffffec00000 0x17fffbffffb00000

def z1548 : W := mkw 0x4426017000558003 0x1109805c00156000 0xcf3f21f0001fc04e 0xf3cfc87c0007f013

def z1549 : W := mkw 0x58680f5b15a01500 0x161a03d6c5680540 0x5f776673dee02782 0x97ddd99cf7b809e0

def z1550 : W := mkw 0x4c6e0f7001f58003 0x131b83dc007d6000 0xf93feff001ffc002 0xfe4ffbfc007ff000

def z1551 : W := mkw 0x0305c0204a5962de 0xc0c17008129658b7 0xd800000000d927ff 0xb6000000003649ff

def z1552 : W := mkw 0x0000400002004094 0x0000100000801025 0xefbba61326e1c7ff 0xfbeee984c9b871ff

def z1553 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x47ffeffffec00602 0x11fffbffffb00180

def z1554 : W := mkw 0x0000400002004094 0x0000100000801025 0xeffbb21d2621f9ff 0xfbfeec8749887e7f

def z1555 : W := mkw 0x0000400002004094 0x0000100000801025 0xcfb322112621c1ff 0xb3ecc8844988707f

def z1556 : W := mkw 0x4426017000558003 0x1109805c00156000 0xf81fedf001dfc000 0x7e07fb7c0077f000

def z1557 : W := mkw 0x4c2e017001f58003 0x130b805c007d6000 0xc01e01f000ffc000 0x7007807c003ff000

def z1558 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x07f76deffe000000 0x01fddb7bff800000

def z1559 : W := mkw 0x70700fd4b4000000 0x1c1c03f52d000000 0x061e4df0fe000000 0x0187937c3f800000

def z1560 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0x7df1fe6f19e03f83 0x9f7c7f9bc6780fe0

def z1561 : W := mkw 0x70700fdfb4000000 0x1c1c03f7ed000000 0x051507f3de000000 0x014541fcf7800000

def z1562 : W := mkw 0x030580204859224a 0xc0c1600812164892 0xffffe663f8f927ff 0xfffff998fe3e49ff

def z1563 : W := mkw 0x08480e0b01a01500 0x02120382c0680540 0xf9e1fe0f01e03ff3 0xfe787f83c0780ffc

def z1564 : W := mkw 0x0000400002004094 0x0000100000801025 0xffbbb2112721f9ff 0xffeeec8449c87e7f

def z1565 : W := mkw 0x54660f7b14558003 0x151983dec5156000 0x851f07f31e1fc000 0x6147c1fcc787f000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z9,z3,z4,z5,z6]),(0,[z8,z2,z10,z3,z4,z5,z6]),(0,[z8,z2,z3,z11,z4,z5,z6]),(0,[z8,z2,z12,z3,z4,z5,z6]),(0,[z8,z2,z3,z13,z4,z5,z6])],[(0,[z8,z14,z3,z15,z4,z5,z6]),(0,[z8,z2,z3,z16,z17,z5,z6]),(1,[z8,z2,z3,z4,z5,z18]),(0,[z19,z8,z2,z3,z4,z20,z6]),(0,[z8,z2,z3,z21,z4,z5,z6])],[(1,[z8,z2,z3,z4,z22,z6]),(0,[z23,z2,z3,z24,z4,z5,z6]),(1,[z25,z8,z2,z3,z4,z6]),(0,[z19,z8,z2,z3,z4,z5,z26])],[(0,[z27,z8,z2,z3,z4,z28,z6])],[(0,[z8,z2,z3,z29,z17,z5,z6]),(0,[z30,z8,z2,z3,z4,z31,z6])],[(0,[z8,z2,z3,z4,z32,z5,z6]),(0,[z33,z8,z2,z3,z4,z31,z6])],[(0,[z8,z34,z3,z4,z5,z35,z6]),(0,[z8,z2,z3,z4,z36,z37,z6]),(0,[z8,z2,z3,z4,z38,z31,z6]),(0,[z8,z2,z3,z4,z39,z5,z6])],[(0,[z8,z40,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z17,z5,z41]),(0,[z8,z2,z3,z4,z5,z41,z41])],[(0,[z8,z42,z2,z3,z4,z31,z6]),(0,[z33,z8,z2,z3,z4,z5,z43])],[(0,[z8,z2,z3,z44,z45,z5,z6]),(0,[z8,z2,z46,z3,z4,z5,z47]),(0,[z8,z2,z3,z4,z48,z5,z6])],[(0,[z49,z8,z2,z3,z50,z5,z6]),(0,[z8,z2,z3,z51,z4,z52,z6])],[(0,[z8,z2,z3,z4,z45,z37,z6]),(0,[z8,z2,z3,z4,z5,z53,z6]),(0,[z8,z2,z3,z51,z4,z37,z6])],[(0,[z54,z8,z2,z3,z4,z5,z6])],[(0,[z49,z8,z2,z3,z4,z5,z43])],[(0,[z27,z8,z2,z3,z4,z5,z6]),(0,[z8,z55,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z56,z5,z6]),(0,[z8,z2,z3,z4,z57,z58,z6]),(0,[z59,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z60,z6])],[(0,[z33,z8,z2,z3,z4,z5,z61])]],
   [[(0,[z62,z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z63,z5,z6]),(0,[z8,z2,z64,z3,z4,z37,z6]),(0,[z8,z2,z3,z65,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z66]),(1,[z8,z2,z67,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z68,z6]),(0,[z8,z2,z3,z4,z5,z43,z69])],[(0,[z8,z70,z2,z3,z4,z5,z6]),(1,[z8,z71,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z72,z6]),(0,[z8,z2,z3,z4,z29,z5,z6]),(0,[z8,z2,z3,z4,z73,z29,z6]),(0,[z62,z8,z2,z3,z4,z5,z43]),(0,[z8,z74,z2,z4,z5,z6,z41]),(0,[z8,z2,z3,z3,z4,z5,z41])],[(0,[z8,z2,z3,z75,z4,z76,z6]),(0,[z8,z2,z3,z77,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z78])],[(1,[z8,z2,z3,z79,z5,z6]),(0,[z8,z80,z2,z3,z4,z5,z6]),(1,[z8,z40,z3,z4,z5,z35]),(0,[z19,z8,z81,z3,z4,z5,z6])],[(0,[z8,z2,z3,z82,z16,z5,z6])],[(0,[z8,z2,z3,z4,z37,z83,z6])],[(0,[z0,z84,z2,z3,z4,z5,z6]),(0,[z8,z85,z2,z86,z4,z5,z6])],[(0,[z87,z8,z2,z3,z4,z5,z6])],[],[(1,[z8,z88,z3,z4,z89,z6]),(1,[z8,z2,z90,z4,z5,z6])],[(0,[z8,z91,z2,z3,z4,z5,z6])],[],[(0,[z8,z2,z3,z4,z92,z5,z6]),(1,[z8,z2,z4,z93,z5,z6])],[(0,[z8,z2,z3,z94,z4,z5,z6]),(0,[z8,z2,z95,z3,z4,z5,z41])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z96]),(0,[z8,z2,z3,z97,z4,z5,z6]),(0,[z98,z99,z8,z2,z3,z4,z5])],[(0,[z98,z100,z2,z3,z4,z5,z6]),(0,[z101,z8,z2,z3,z4,z5,z6]),(0,[z8,z102,z2,z3,z4,z5,z69])],[(0,[z103,z8,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z104,z5,z6]),(0,[z8,z2,z3,z4,z105,z5,z6])],[(0,[z8,z2,z3,z106,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z107,z6])],[(0,[z23,z8,z2,z3,z29,z5,z6]),(0,[z8,z2,z108,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z109,z5,z69]),(0,[z8,z2,z3,z110,z4,z5,z6])],[(0,[z8,z2,z3,z4,z111,z5,z6]),(0,[z8,z2,z112,z3,z4,z5,z6])],[(0,[z113,z8,z2,z114,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z115]),(0,[z8,z2,z3,z4,z5,z6,z116])],[(0,[z8,z117,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z118]),(1,[z8,z2,z119,z4,z5,z6])],[(0,[z8,z120,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z121,z4,z5,z6])],[(0,[z8,z2,z122,z14,z3,z4,z5]),(0,[z8,z2,z3,z24,z4,z5,z41]),(0,[z123,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z124]),(0,[z125,z8,z2,z3,z4,z5,z6]),(0,[z126,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z127])],[(0,[z8,z88,z2,z3,z128,z5,z6]),(0,[z8,z102,z129,z3,z4,z5,z6]),(0,[z8,z2,z129,z3,z4,z5,z6]),(0,[z8,z130,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z131])],[(0,[z19,z8,z2,z3,z4,z31,z6])],[(0,[z19,z132,z2,z3,z4,z5,z6]),(0,[z133,z8,z2,z3,z4,z31,z6])],[(0,[z8,z134,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z135]),(0,[z136,z8,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z137,z6]),(0,[z8,z2,z3,z138,z4,z5,z6]),(0,[z19,z8,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z139,z5,z6])],[(0,[z7,z8,z40,z2,z3,z4,z5]),(0,[z98,z8,z3,z4,z45,z5,z6]),(0,[z140,z8,z2,z3,z4,z5,z6]),(0,[z133,z8,z2,z3,z4,z5,z43])],[(0,[z141,z8,z2,z3,z4,z5,z6])],[(0,[z1,z8,z2,z3,z4,z5,z6]),(0,[z142,z8,z2,z3,z4,z5,z6]),(0,[z8,z40,z2,z3,z4,z109,z5])],[(0,[z8,z34,z2,z3,z4,z31,z6]),(1,[z8,z2,z3,z143,z4,z6])],[(1,[z144,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z41,z145])],[(0,[z146,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z52,z6]),(0,[z8,z2,z3,z4,z5,z52,z41]),(0,[z8,z2,z3,z4,z5,z6,z147])],[(0,[z8,z34,z14,z3,z4,z5,z6]),(0,[z148,z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z5,z149,z6]),(0,[z8,z2,z3,z4,z31,z37,z6]),(0,[z8,z2,z3,z4,z5,z37,z41])],[(0,[z98,z8,z2,z3,z4,z37,z6]),(1,[z8,z2,z4,z5,z150,z6])],[(0,[z8,z2,z151,z3,z4,z5,z6]),(0,[z25,z8,z2,z3,z4,z5,z6]),(0,[z8,z42,z2,z3,z4,z89,z6]),(1,[z8,z2,z152,z4,z5,z6])],[(0,[z148,z8,z2,z3,z4,z5,z43]),(0,[z99,z8,z40,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z89,z5,z43]),(0,[z8,z2,z3,z153,z4,z37,z6]),(0,[z154,z8,z2,z3,z4,z31,z6]),(1,[z155,z2,z3,z4,z5,z6])],[(0,[z23,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z156,z4,z5,z6]),(0,[z157,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z158,z5,z6])],[(0,[z8,z2,z3,z4,z159,z5,z6])],[(0,[z8,z2,z3,z4,z5,z83,z96]),(0,[z8,z2,z3,z4,z160,z5,z6])],[(0,[z8,z2,z3,z4,z5,z58,z6]),(0,[z98,z8,z3,z4,z5,z6,z161]),(0,[z8,z2,z64,z3,z4,z5,z162]),(0,[z8,z2,z3,z4,z5,z6,z41])],[(0,[z8,z34,z3,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z163,z37,z6]),(0,[z164,z8,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z5,z43,z165])]],
   [[(0,[z19,z8,z2,z3,z17,z5,z6])],[(0,[z8,z166,z2,z3,z4,z5,z6]),(0,[z167,z8,z2,z3,z4,z5,z6])],[(0,[z168,z8,z2,z3,z4,z5,z43]),(0,[z23,z8,z2,z3,z16,z5,z6]),(0,[z8,z2,z3,z4,z5,z169,z6]),(0,[z170,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z171,z6])],[(0,[z113,z8,z71,z3,z4,z5,z6]),(0,[z8,z2,z3,z172,z4,z5,z6])],[(0,[z8,z2,z3,z4,z173,z5,z6]),(0,[z155,z8,z2,z3,z4,z5,z6])],[(0,[z174,z8,z2,z14,z3,z4,z5]),(0,[z8,z2,z3,z75,z4,z89,z6]),(0,[z8,z2,z3,z4,z5,z43,z6]),(0,[z8,z2,z3,z4,z5,z41,z175]),(0,[z8,z2,z3,z4,z176,z5,z6])],[(0,[z1,z8,z2,z177,z4,z5,z6]),(0,[z113,z8,z2,z3,z79,z5,z6]),(0,[z8,z2,z3,z4,z178,z31,z6])],[(0,[z8,z179,z2,z3,z4,z5,z6]),(0,[z180,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z177,z4,z5,z41]),(0,[z8,z2,z3,z4,z109,z5,z181]),(0,[z8,z2,z3,z4,z5,z6,z182]),(0,[z19,z8,z2,z3,z4,z5,z183])],[(0,[z8,z2,z3,z4,z184,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z185])],[(0,[z1,z8,z2,z24,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z20,z6]),(0,[z8,z186,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z178,z5,z43])],[(1,[z8,z2,z24,z4,z5,z41]),(1,[z8,z2,z3,z51,z57,z6])],[(1,[z8,z2,z15,z4,z5,z41])],[(1,[z8,z2,z3,z4,z187,z6]),(1,[z8,z188,z3,z4,z5,z6]),(0,[z8,z88,z2,z3,z4,z5,z41])],[(0,[z8,z40,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z189,z6])],[(0,[z168,z8,z2,z3,z4,z5,z190]),(0,[z8,z2,z3,z191,z4,z5,z6]),(1,[z8,z2,z3,z4,z192,z6]),(1,[z8,z2,z3,z4,z193,z6]),(0,[z8,z42,z2,z3,z4,z5,z43])],[]],
   [[(0,[z8,z14,z3,z4,z5,z52,z6]),(1,[z23,z2,z3,z16,z5,z6]),(0,[z194,z8,z2,z3,z4,z5,z6])],[(0,[z8,z195,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z22,z5,z6]),(0,[z8,z2,z3,z196,z4,z5,z6]),(0,[z8,z197,z2,z3,z4,z5,z6]),(0,[z7,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z198,z3,z4,z5,z6]),(0,[z8,z81,z2,z3,z4,z5,z6]),(0,[z8,z2,z95,z4,z5,z43,z6]),(0,[z33,z8,z2,z3,z51,z5,z6]),(0,[z8,z2,z3,z4,z139,z6,z199]),(0,[z8,z2,z3,z200,z4,z5,z6])],[(0,[z8,z84,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z45,z5,z6,z69]),(0,[z8,z2,z4,z17,z5,z37,z6]),(0,[z8,z2,z201,z3,z4,z5,z6]),(0,[z8,z2,z3,z51,z4,z202,z6])],[],[(0,[z27,z8,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z203,z4,z5,z6])],[(0,[z8,z2,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z204,z5,z6]),(0,[z8,z2,z3,z4,z205,z5,z6]),(0,[z8,z2,z3,z82,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z47,z6]),(0,[z8,z102,z2,z3,z4,z5,z6])],[(0,[z8,z2,z14,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z37,z6,z161]),(0,[z206,z8,z2,z3,z4,z31,z6])],[(0,[z8,z2,z3,z4,z37,z6,z96]),(1,[z8,z2,z3,z128,z5,z6]),(0,[z8,z2,z3,z4,z207,z5,z6]),(0,[z8,z2,z3,z208,z4,z5,z6]),(0,[z133,z8,z2,z4,z31,z5,z6]),(0,[z8,z2,z3,z75,z4,z31,z6]),(0,[z8,z2,z3,z4,z5,z6,z209]),(0,[z8,z2,z210,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z211,z6])],[(0,[z8,z2,z3,z4,z5,z212,z6]),(0,[z213,z8,z2,z3,z4,z5,z6]),(0,[z8,z214,z2,z3,z4,z31,z6])],[(1,[z8,z2,z10,z4,z5,z6]),(0,[z99,z8,z2,z3,z4,z37,z6]),(0,[z49,z8,z2,z15,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z215]),(0,[z8,z2,z3,z216,z4,z5,z6]),(0,[z8,z2,z217,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z218,z5,z6]),(0,[z8,z2,z3,z4,z5,z219,z6])],[(0,[z8,z84,z3,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z220,z5,z6]),(0,[z23,z2,z3,z4,z5,z58,z6])],[(1,[z148,z2,z3,z29,z5,z6]),(1,[z8,z2,z3,z4,z221,z6]),(0,[z8,z2,z3,z15,z4,z37,z6])],[(1,[z8,z2,z3,z4,z5,z115]),(1,[z8,z2,z3,z4,z5,z222])]],
   [[(0,[z223,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z224,z5,z6]),(0,[z8,z2,z3,z4,z5,z83,z43])],[(0,[z8,z2,z86,z3,z4,z5,z18])],[(0,[z113,z8,z2,z3,z4,z5,z6]),(0,[z8,z42,z3,z4,z5,z52,z6]),(0,[z98,z8,z2,z3,z225,z5,z6])],[(0,[z148,z8,z2,z3,z4,z226,z6]),(0,[z8,z2,z3,z4,z5,z227,z6]),(0,[z228,z8,z2,z3,z4,z5,z6]),(0,[z8,z229,z2,z3,z4,z5,z6]),(0,[z8,z2,z230,z3,z4,z5,z6]),(0,[z231,z8,z2,z3,z4,z5,z6])],[(0,[z0,z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z86,z24,z4,z5,z6]),(0,[z148,z8,z2,z3,z4,z232,z6]),(0,[z8,z88,z3,z4,z89,z5,z6]),(0,[z8,z2,z3,z233,z4,z5,z43])],[(1,[z7,z2,z3,z4,z5,z96]),(0,[z8,z2,z3,z4,z234,z5,z6])],[(0,[z8,z2,z235,z3,z4,z5,z6])],[(0,[z0,z8,z14,z3,z4,z5,z6]),(0,[z0,z8,z2,z3,z4,z5,z43])],[(0,[z236,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z237,z5,z6]),(0,[z238,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z44,z4,z31,z6])],[(0,[z8,z2,z3,z16,z4,z5,z6]),(0,[z239,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z240,z6]),(0,[z8,z2,z3,z82,z44,z5,z6]),(0,[z241,z8,z2,z3,z4,z5,z6])],[(0,[z0,z99,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z242,z5,z6]),(0,[z7,z8,z2,z3,z4,z243,z6]),(0,[z8,z85,z3,z4,z45,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z145]),(0,[z8,z2,z3,z44,z4,z5,z43]),(0,[z8,z2,z3,z4,z5,z244,z6]),(0,[z8,z2,z3,z4,z5,z6,z245])],[(0,[z8,z2,z246,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z247,z6])],[(0,[z8,z248,z2,z3,z4,z5,z6]),(0,[z8,z2,z44,z4,z5,z6,z41]),(0,[z8,z2,z3,z57,z5,z202,z6])],[(0,[z98,z249,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z5,z83,z6,z69]),(0,[z250,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z251,z5,z6])]],
   [[(0,[z8,z2,z188,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z252])],[(0,[z8,z2,z3,z4,z253,z5,z6])],[(0,[z254,z8,z2,z3,z4,z5,z6]),(0,[z8,z85,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z255,z5,z6]),(0,[z8,z2,z3,z75,z4,z5,z199])],[(0,[z8,z256,z2,z3,z4,z37,z6])],[(0,[z8,z2,z3,z257,z4,z5,z6]),(0,[z8,z2,z3,z258,z4,z5,z6]),(1,[z8,z2,z3,z4,z37,z43]),(0,[z259,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z260,z6]),(0,[z8,z2,z3,z4,z139,z5,z41])],[(0,[z8,z2,z3,z4,z261,z5,z6]),(1,[z8,z2,z3,z4,z5,z41])],[(0,[z8,z2,z3,z16,z5,z202,z6]),(0,[z8,z262,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z76,z6]),(0,[z8,z263,z2,z3,z45,z5,z6]),(0,[z8,z2,z3,z4,z264,z5,z6]),(1,[z8,z2,z77,z4,z5,z6]),(0,[z8,z265,z2,z3,z4,z5,z6]),(0,[z8,z266,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z192,z5,z6]),(0,[z8,z3,z82,z4,z45,z5,z6]),(0,[z8,z2,z3,z4,z5,z83,z199])],[(0,[z8,z2,z177,z3,z4,z31,z6]),(0,[z8,z34,z2,z3,z4,z5,z43]),(0,[z19,z8,z2,z95,z4,z5,z6])],[(1,[z8,z2,z267,z4,z5,z6]),(0,[z8,z2,z3,z29,z5,z202,z6]),(1,[z8,z2,z3,z4,z5,z47]),(0,[z133,z8,z2,z95,z4,z5,z6]),(0,[z268,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z269,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z202,z6]),(0,[z8,z2,z3,z4,z109,z139,z5])],[(0,[z8,z2,z3,z4,z76,z5,z6]),(0,[z8,z2,z46,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z6,z175]),(0,[z8,z2,z3,z4,z31,z6,z147])],[(0,[z8,z2,z3,z4,z5,z41,z252]),(0,[z8,z2,z3,z270,z4,z5,z6]),(1,[z8,z271,z3,z4,z5,z6])],[(1,[z8,z2,z3,z4,z272,z6]),(0,[z8,z2,z95,z86,z4,z5,z6]),(0,[z8,z2,z3,z4,z17,z37,z6])],[(0,[z273,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z58,z6,z199]),(0,[z8,z2,z3,z4,z5,z274,z6]),(0,[z8,z2,z3,z275,z4,z5,z6])]],
   [[(1,[z8,z2,z3,z4,z5,z276]),(0,[z8,z2,z3,z4,z5,z277,z6]),(0,[z8,z2,z3,z4,z5,z278,z6]),(0,[z8,z2,z3,z4,z5,z61,z6])],[(0,[z8,z102,z2,z3,z29,z5,z6]),(0,[z23,z8,z2,z3,z4,z5,z41]),(0,[z33,z8,z2,z3,z4,z5,z6])],[(0,[z168,z2,z3,z24,z4,z5,z6]),(1,[z8,z279,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z38,z5,z6]),(0,[z8,z2,z3,z4,z280,z5,z6])],[(0,[z8,z2,z177,z3,z4,z5,z281]),(0,[z282,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z283,z5,z6]),(0,[z8,z2,z3,z4,z284,z5,z6])],[(0,[z285,z8,z2,z3,z4,z5,z6]),(0,[z113,z2,z3,z4,z5,z58,z6]),(0,[z8,z2,z3,z4,z31,z58,z6]),(0,[z8,z2,z3,z4,z5,z58,z41]),(0,[z286,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z287]),(0,[z8,z2,z3,z4,z31,z6,z41]),(0,[z8,z2,z3,z288,z4,z5,z6])],[(0,[z289,z8,z2,z3,z4,z5,z6]),(1,[z0,z84,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z83,z181])],[(0,[z290,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z291,z6]),(0,[z49,z8,z2,z3,z4,z5,z6]),(0,[z292,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z293]),(1,[z19,z8,z2,z17,z5,z6]),(0,[z8,z2,z95,z3,z4,z294,z6]),(0,[z8,z2,z3,z4,z5,z295,z43])],[(0,[z8,z2,z3,z296,z4,z31,z6])],[],[(0,[z8,z2,z3,z4,z5,z35,z96]),(0,[z98,z8,z2,z3,z4,z171,z6])],[(0,[z49,z144,z2,z3,z4,z5,z6]),(0,[z8,z102,z2,z3,z82,z5,z6]),(0,[z8,z2,z3,z3,z4,z37,z6]),(0,[z8,z2,z3,z297,z4,z5,z6])],[(0,[z168,z8,z2,z177,z4,z5,z6]),(0,[z298,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z43,z6]),(0,[z8,z2,z3,z4,z5,z43,z41]),(0,[z8,z2,z3,z4,z57,z5,z43])],[(0,[z8,z299,z2,z3,z4,z5,z6]),(0,[z62,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z300,z6])],[(0,[z8,z2,z3,z4,z5,z301,z6]),(0,[z302,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z303,z6]),(0,[z8,z2,z3,z4,z5,z304,z6]),(0,[z8,z34,z3,z4,z5,z52,z6]),(0,[z305,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z306,z4,z5,z6]),(0,[z307,z8,z2,z3,z4,z37,z6]),(1,[z8,z2,z3,z4,z48,z6])],[(0,[z8,z2,z3,z4,z5,z308,z6]),(0,[z8,z2,z3,z4,z45,z31,z6]),(0,[z19,z8,z309,z3,z4,z5,z6]),(0,[z8,z2,z3,z51,z4,z31,z6])]],
   [[(0,[z8,z263,z3,z4,z45,z5,z6])],[(0,[z8,z2,z86,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z310,z5,z6]),(0,[z8,z2,z3,z4,z5,z311,z6])],[(0,[z8,z2,z3,z45,z17,z5,z6]),(0,[z8,z2,z3,z4,z45,z5,z43]),(0,[z8,z312,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z313])],[(0,[z148,z8,z2,z3,z4,z5,z314]),(0,[z2,z3,z4,z29,z5,z58,z6]),(0,[z8,z2,z3,z4,z37,z6,z199])],[(0,[z315,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z64,z3,z4,z31,z6]),(0,[z8,z2,z316,z3,z4,z31,z6])],[(0,[z8,z317,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z318,z5,z6])],[(0,[z2,z3,z16,z4,z29,z5,z6]),(1,[z8,z34,z3,z82,z5,z6]),(0,[z8,z2,z95,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z31,z319,z6])],[(0,[z8,z263,z2,z3,z4,z37,z6])],[(0,[z8,z84,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z5,z320,z6]),(0,[z8,z2,z3,z4,z5,z321,z6])],[(0,[z8,z2,z322,z3,z4,z5,z6]),(0,[z8,z323,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z324,z5,z6]),(0,[z8,z2,z3,z325,z4,z5,z6]),(0,[z8,z88,z2,z3,z326,z5,z6]),(0,[z19,z8,z2,z3,z4,z327,z6])],[(0,[z8,z2,z3,z328,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z329]),(1,[z8,z2,z4,z31,z37,z6]),(1,[z8,z2,z4,z5,z37,z41]),(0,[z8,z2,z3,z4,z109,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z330]),(0,[z8,z2,z3,z4,z29,z5,z41]),(0,[z8,z2,z3,z4,z37,z181,z6]),(0,[z206,z8,z2,z3,z4,z5,z43])],[(0,[z8,z2,z3,z4,z76,z6,z199]),(1,[z8,z9,z3,z4,z5,z6]),(0,[z7,z8,z2,z3,z331,z5,z6]),(0,[z8,z2,z3,z75,z4,z5,z43])],[(0,[z8,z332,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z333,z4,z37,z6]),(0,[z8,z2,z334,z3,z4,z5,z6])],[(0,[z8,z102,z2,z3,z16,z5,z6]),(0,[z8,z2,z3,z4,z335,z5,z6])]],
   [[(0,[z8,z2,z3,z24,z4,z37,z6]),(1,[z8,z2,z3,z336,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z162])],[(1,[z8,z2,z3,z4,z5,z337]),(0,[z8,z2,z3,z4,z5,z226,z6])],[(0,[z8,z2,z338,z3,z4,z5,z6]),(0,[z8,z74,z2,z3,z4,z37,z6])],[(0,[z8,z339,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z340,z6]),(0,[z8,z341,z2,z3,z4,z5,z6])],[(0,[z62,z23,z2,z3,z4,z5,z6]),(0,[z8,z342,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z343,z5,z6])],[(0,[z8,z2,z279,z3,z4,z5,z6]),(0,[z8,z2,z3,z82,z57,z5,z6]),(0,[z8,z2,z3,z4,z37,z35,z6])],[(0,[z344,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z345,z6]),(1,[z312,z2,z3,z4,z5,z6]),(0,[z33,z8,z2,z3,z4,z5,z78]),(0,[z8,z2,z3,z4,z5,z346,z6]),(0,[z8,z2,z3,z347,z4,z5,z6])],[(0,[z113,z8,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z6,z348]),(1,[z62,z2,z3,z4,z76,z6])],[(0,[z8,z2,z177,z3,z4,z220,z6]),(0,[z19,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z349,z5,z6]),(0,[z350,z8,z2,z3,z4,z5,z6]),(0,[z49,z8,z2,z4,z5,z37,z6]),(0,[z133,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z337]),(1,[z8,z351,z3,z4,z5,z6]),(0,[z8,z2,z352,z3,z4,z5,z6])],[(0,[z8,z84,z3,z4,z5,z52,z6]),(0,[z8,z2,z3,z4,z353,z5,z6]),(0,[z8,z2,z3,z4,z354,z5,z6])],[(0,[z355,z8,z2,z3,z4,z5,z6]),(0,[z8,z34,z3,z82,z4,z5,z6])],[(0,[z2,z177,z3,z24,z4,z5,z6]),(0,[z8,z2,z3,z356,z4,z5,z6]),(0,[z8,z2,z86,z3,z4,z192,z6]),(0,[z8,z2,z64,z44,z4,z5,z6])],[(1,[z8,z2,z3,z4,z357,z6])]],
   [[(0,[z1,z2,z3,z4,z29,z5,z6]),(1,[z8,z358,z3,z4,z5,z6]),(0,[z8,z2,z3,z16,z4,z5,z41])],[],[(0,[z8,z2,z3,z4,z5,z359,z6]),(0,[z8,z2,z3,z4,z360,z5,z6])],[(0,[z148,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z89,z5,z6]),(0,[z361,z8,z2,z3,z4,z5,z6])],[(0,[z8,z362,z2,z3,z4,z5,z6]),(0,[z8,z2,z119,z3,z4,z5,z6])],[(0,[z7,z8,z2,z3,z4,z5,z96]),(0,[z8,z363,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z364])],[(0,[z33,z8,z2,z3,z82,z5,z6]),(0,[z154,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z365,z4,z5,z6]),(0,[z8,z2,z3,z4,z366,z5,z6])],[(0,[z8,z367,z2,z3,z4,z5,z6]),(0,[z8,z368,z2,z3,z4,z5,z6]),(0,[z164,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z369,z5,z6])],[(0,[z8,z2,z24,z15,z4,z5,z6])],[(1,[z8,z370,z3,z4,z5,z6])],[(0,[z371,z8,z2,z3,z4,z5,z6]),(0,[z0,z8,z84,z3,z4,z5,z6]),(0,[z168,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z31,z6])],[(0,[z1,z8,z2,z3,z4,z5,z41]),(0,[z8,z88,z3,z4,z45,z5,z6]),(0,[z98,z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z372,z5,z6]),(0,[z8,z2,z3,z4,z109,z6,z199])],[(0,[z133,z8,z2,z177,z4,z5,z6]),(0,[z8,z2,z3,z373,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z287]),(0,[z8,z2,z95,z3,z4,z343,z6])],[(1,[z8,z2,z177,z4,z37,z6]),(0,[z99,z8,z2,z3,z4,z5,z96]),(0,[z8,z2,z3,z21,z4,z37,z6]),(0,[z8,z2,z3,z153,z4,z31,z6])],[(0,[z8,z2,z86,z4,z5,z6,z41]),(0,[z98,z8,z2,z3,z4,z5,z43]),(1,[z8,z2,z95,z4,z37,z6]),(0,[z8,z2,z3,z4,z37,z6,z69]),(0,[z8,z2,z3,z4,z374,z5,z6])]],
   [[(0,[z133,z8,z2,z24,z4,z5,z6]),(0,[z8,z2,z177,z3,z4,z5,z43]),(0,[z8,z2,z3,z51,z4,z89,z6]),(0,[z8,z375,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z376,z5,z6]),(0,[z8,z2,z3,z4,z5,z181,z161]),(0,[z8,z2,z3,z4,z31,z202,z6]),(0,[z8,z2,z3,z4,z5,z202,z41])],[(0,[z8,z2,z3,z4,z76,z5,z41]),(0,[z8,z88,z2,z3,z4,z52,z6]),(0,[z8,z377,z2,z3,z4,z5,z6])],[(0,[z7,z8,z2,z3,z4,z227,z6]),(0,[z8,z88,z2,z3,z4,z37,z6]),(0,[z30,z8,z2,z3,z4,z5,z6]),(0,[z378,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z379]),(0,[z8,z40,z2,z3,z4,z37,z6])],[(0,[z380,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z76,z57,z6]),(1,[z8,z2,z3,z326,z5,z6]),(0,[z8,z2,z381,z3,z4,z5,z6])],[(0,[z62,z2,z3,z4,z29,z5,z6]),(1,[z8,z2,z3,z4,z243,z6]),(0,[z8,z2,z3,z4,z5,z26,z6])],[(0,[z8,z2,z3,z4,z5,z96,z199]),(0,[z8,z42,z2,z3,z4,z5,z6]),(0,[z33,z8,z2,z3,z4,z5,z41])],[(0,[z8,z2,z3,z382,z4,z5,z6])],[(0,[z8,z2,z3,z4,z383,z5,z6])],[(0,[z27,z0,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z384,z4,z5,z6])],[(0,[z27,z8,z2,z3,z4,z37,z6]),(0,[z148,z23,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z385,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z386,z6])],[(0,[z8,z2,z387,z3,z4,z5,z6]),(0,[z23,z2,z3,z16,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z388,z6]),(0,[z49,z8,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z82,z4,z37,z6]),(0,[z33,z8,z2,z152,z4,z5,z6])],[(0,[z389,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z390,z5,z6]),(0,[z391,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z96,z161]),(0,[z8,z2,z3,z392,z4,z5,z6]),(0,[z8,z2,z3,z4,z173,z5,z41]),(0,[z33,z155,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z393,z4,z5,z6]),(1,[z8,z2,z3,z4,z394,z6])],[(0,[z8,z34,z84,z3,z4,z5,z6]),(0,[z8,z395,z2,z3,z4,z5,z6])],[(0,[z168,z8,z2,z3,z4,z22,z6]),(0,[z8,z2,z396,z3,z4,z5,z6]),(0,[z8,z2,z351,z3,z4,z5,z6])]],
   [[(1,[z8,z2,z3,z397,z5,z6]),(0,[z8,z398,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z36,z5,z43])],[(0,[z168,z8,z2,z24,z4,z5,z6]),(0,[z8,z3,z15,z4,z45,z5,z6]),(0,[z8,z2,z3,z4,z399,z5,z6]),(0,[z8,z2,z3,z400,z4,z5,z6])],[(0,[z62,z8,z2,z3,z4,z5,z41]),(0,[z33,z8,z2,z3,z5,z202,z6])],[(0,[z8,z2,z3,z4,z28,z5,z6]),(0,[z2,z14,z3,z4,z5,z6,z96]),(1,[z8,z2,z3,z4,z401,z6]),(0,[z113,z8,z2,z3,z4,z5,z115]),(0,[z8,z402,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z403,z5,z6]),(0,[z8,z2,z3,z404,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z405])],[(0,[z8,z2,z3,z4,z5,z406,z6]),(0,[z8,z2,z3,z4,z5,z407,z6]),(0,[z7,z2,z3,z4,z5,z6,z96]),(0,[z8,z2,z3,z408,z4,z5,z6]),(0,[z8,z2,z3,z4,z89,z6,z199]),(0,[z8,z2,z3,z153,z5,z6,z69])],[(0,[z7,z8,z2,z3,z4,z31,z6]),(0,[z8,z214,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z409,z4,z5,z6]),(0,[z8,z2,z3,z51,z4,z5,z43])],[(0,[z2,z3,z24,z4,z29,z5,z6]),(1,[z8,z2,z3,z4,z73,z6]),(0,[z8,z2,z3,z4,z410,z37,z6])],[(0,[z8,z2,z86,z3,z4,z5,z41]),(1,[z100,z2,z3,z4,z5,z6])],[(0,[z7,z8,z2,z3,z411,z5,z6]),(0,[z8,z412,z2,z3,z4,z5,z6]),(0,[z98,z8,z2,z3,z4,z5,z83]),(0,[z98,z8,z2,z3,z4,z5,z199])],[(0,[z8,z2,z24,z4,z17,z5,z6]),(1,[z8,z2,z3,z4,z5,z162]),(0,[z8,z2,z3,z4,z5,z83,z6])],[(0,[z8,z358,z2,z3,z4,z5,z6]),(0,[z8,z2,z64,z3,z4,z5,z43]),(0,[z8,z2,z3,z153,z4,z5,z83])],[(0,[z8,z2,z3,z413,z4,z5,z6]),(0,[z8,z2,z3,z4,z414,z5,z6]),(0,[z8,z2,z3,z4,z5,z415,z6]),(0,[z8,z2,z3,z82,z4,z5,z379]),(0,[z8,z2,z3,z4,z92,z37,z6]),(0,[z8,z2,z3,z4,z5,z416,z6])],[(0,[z113,z8,z351,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z417,z6]),(0,[z8,z2,z3,z4,z5,z6,z418])],[(0,[z7,z99,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z419,z4,z5,z6]),(0,[z8,z2,z3,z233,z4,z5,z6])],[(0,[z99,z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z86,z3,z4,z272,z6]),(0,[z98,z8,z2,z3,z4,z5,z161]),(0,[z8,z2,z46,z3,z4,z5,z420]),(1,[z133,z8,z2,z4,z31,z6]),(0,[z8,z102,z2,z3,z4,z5,z41]),(1,[z8,z2,z3,z4,z294,z6])],[(0,[z148,z8,z2,z3,z29,z5,z6]),(0,[z99,z2,z3,z4,z5,z181,z6]),(0,[z8,z2,z3,z4,z5,z43,z313])]],
   [[(0,[z0,z8,z2,z3,z4,z5,z6]),(0,[z421,z8,z2,z3,z4,z5,z6]),(0,[z422,z8,z2,z3,z4,z5,z6]),(0,[z423,z8,z2,z3,z4,z5,z6]),(0,[z19,z8,z2,z4,z17,z5,z6]),(0,[z8,z2,z3,z4,z5,z424,z6])],[(0,[z425,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z426]),(0,[z8,z2,z3,z4,z5,z427,z6]),(0,[z99,z8,z2,z3,z4,z5,z43]),(0,[z133,z8,z2,z4,z17,z5,z6]),(0,[z428,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z109,z5,z41])],[(0,[z8,z2,z3,z15,z4,z31,z6]),(0,[z8,z2,z3,z4,z5,z429,z6]),(1,[z8,z2,z4,z17,z37,z6])],[],[(0,[z8,z2,z3,z4,z5,z6,z430]),(0,[z8,z2,z3,z4,z5,z6,z431])],[(0,[z8,z2,z3,z4,z5,z6,z432]),(0,[z33,z8,z2,z3,z4,z6,z199]),(0,[z8,z433,z2,z3,z4,z5,z6])],[(0,[z8,z2,z64,z3,z4,z360,z6]),(0,[z8,z2,z3,z4,z434,z31,z6])],[(0,[z8,z435,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z193,z5,z6]),(0,[z8,z2,z3,z4,z319,z5,z6])],[],[(0,[z436,z8,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z24,z4,z5,z6]),(0,[z8,z2,z3,z437,z4,z5,z6]),(0,[z8,z2,z64,z3,z17,z5,z6])],[],[(0,[z438,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z89,z6]),(0,[z8,z439,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z440,z6]),(0,[z8,z2,z3,z4,z139,z37,z6])],[(1,[z8,z2,z3,z441,z5,z6]),(0,[z442,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z37,z6])],[(1,[z8,z2,z4,z5,z43,z41])]],
   [[(0,[z27,z8,z2,z3,z397,z5,z6]),(0,[z8,z2,z3,z4,z443,z5,z6])],[(0,[z113,z8,z2,z3,z51,z4,z6]),(1,[z8,z2,z3,z4,z149,z6]),(0,[z8,z2,z95,z44,z4,z5,z6])],[(0,[z8,z2,z444,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z96,z69]),(0,[z8,z34,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z43,z244])],[(0,[z8,z2,z3,z4,z5,z445,z6]),(0,[z8,z2,z3,z446,z4,z5,z6])],[(0,[z49,z8,z2,z3,z336,z5,z6]),(0,[z8,z2,z4,z5,z37,z6,z41]),(0,[z8,z2,z3,z4,z447,z5,z6])],[(0,[z448,z8,z2,z3,z4,z5,z6]),(0,[z449,z8,z2,z3,z4,z5,z6]),(0,[z49,z8,z2,z3,z4,z221,z6]),(1,[z98,z8,z3,z4,z5,z161]),(0,[z8,z450,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z5,z247,z41]),(0,[z8,z451,z2,z3,z4,z5,z6])],[(1,[z8,z2,z3,z331,z5,z6]),(0,[z8,z85,z2,z3,z4,z31,z6]),(0,[z452,z8,z2,z3,z4,z5,z6])],[(0,[z168,z8,z2,z3,z4,z5,z124]),(0,[z23,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z453,z6])],[(0,[z8,z2,z3,z4,z5,z454,z6]),(0,[z8,z2,z3,z4,z89,z5,z41]),(1,[z8,z2,z3,z4,z31,z43]),(0,[z8,z2,z3,z4,z5,z6,z455])],[(0,[z8,z85,z14,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z281,z6]),(0,[z8,z85,z2,z3,z4,z5,z43])],[(0,[z8,z9,z2,z3,z4,z5,z6]),(0,[z8,z2,z64,z3,z4,z417,z6]),(0,[z8,z2,z3,z4,z5,z6,z456])],[(1,[z8,z2,z3,z4,z171,z6])],[(0,[z8,z2,z457,z3,z4,z5,z6]),(0,[z148,z8,z2,z3,z16,z5,z6]),(1,[z8,z2,z3,z4,z5,z379]),(0,[z8,z2,z90,z3,z4,z5,z6])],[(0,[z113,z8,z2,z3,z390,z5,z6]),(0,[z8,z2,z3,z4,z5,z181,z199]),(0,[z458,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z459,z6]),(0,[z8,z460,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z124,z6]),(0,[z461,z8,z2,z3,z4,z5,z6]),(0,[z148,z8,z2,z156,z4,z5,z6]),(0,[z8,z2,z3,z4,z462,z5,z6]),(0,[z8,z2,z46,z3,z4,z31,z6])],[(0,[z168,z8,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z326,z5,z6]),(0,[z8,z463,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z5,z43])],[(0,[z2,z3,z4,z76,z5,z58,z6]),(0,[z8,z2,z3,z4,z17,z31,z6])],[(0,[z8,z2,z46,z3,z4,z5,z43]),(0,[z8,z2,z3,z296,z4,z5,z6])],[(1,[z8,z2,z24,z4,z37,z6]),(0,[z98,z8,z2,z3,z4,z5,z69]),(0,[z464,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z153,z4,z5,z43]),(0,[z8,z2,z3,z4,z57,z5,z6]),(0,[z8,z102,z2,z3,z5,z83,z6])],[(0,[z25,z8,z2,z3,z4,z29,z6]),(0,[z8,z2,z3,z4,z5,z6,z465]),(0,[z8,z2,z3,z466,z4,z5,z6]),(0,[z8,z2,z3,z4,z178,z5,z6]),(0,[z8,z2,z3,z4,z374,z5,z41])],[(0,[z8,z2,z467,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z181,z35])],[(0,[z8,z2,z3,z4,z468,z31,z6]),(0,[z8,z469,z2,z3,z4,z5,z6])],[],[(0,[z470,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z24,z4,z5,z37,z6]),(0,[z8,z2,z3,z16,z44,z5,z6]),(0,[z8,z2,z3,z4,z390,z5,z6])],[(0,[z8,z2,z3,z4,z471,z5,z6])],[(0,[z472,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z45,z5,z6]),(0,[z8,z2,z3,z4,z473,z5,z6])],[(0,[z8,z2,z3,z4,z397,z5,z6]),(0,[z8,z2,z3,z128,z4,z5,z6])],[(0,[z8,z474,z2,z3,z4,z5,z6]),(0,[z8,z2,z177,z15,z4,z5,z6]),(0,[z8,z2,z3,z475,z4,z5,z6]),(0,[z8,z42,z2,z3,z4,z5,z41]),(0,[z33,z8,z2,z3,z4,z57,z6])],[(0,[z8,z2,z3,z4,z5,z6,z476]),(0,[z8,z477,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z3,z4,z31,z6])],[(0,[z8,z2,z3,z4,z478,z5,z6]),(0,[z8,z2,z3,z4,z479,z5,z6])]],
   [[(0,[z8,z86,z3,z15,z4,z5,z6]),(0,[z8,z34,z2,z3,z4,z193,z6]),(0,[z8,z249,z2,z3,z4,z5,z6]),(0,[z33,z8,z271,z3,z4,z5,z6])],[(0,[z8,z84,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z44,z29,z5,z6])],[(0,[z27,z8,z2,z3,z384,z5,z6]),(0,[z480,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z481,z6]),(0,[z8,z2,z482,z3,z4,z5,z6])],[(0,[z8,z2,z24,z4,z5,z6,z41]),(0,[z8,z2,z3,z4,z483,z5,z6]),(0,[z8,z2,z3,z4,z29,z37,z6])],[(0,[z8,z2,z3,z4,z484,z5,z6]),(0,[z8,z2,z3,z485,z4,z5,z6]),(0,[z486,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z357,z5,z6]),(1,[z8,z2,z334,z4,z5,z6])],[(0,[z206,z8,z2,z3,z4,z5,z6]),(1,[z27,z14,z3,z4,z5,z6]),(0,[z487,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z418]),(1,[z8,z2,z3,z4,z343,z6]),(1,[z8,z2,z446,z4,z5,z6])],[(0,[z8,z2,z3,z488,z4,z5,z6]),(0,[z8,z2,z3,z75,z4,z5,z6])],[(0,[z489,z8,z2,z3,z4,z5,z6]),(1,[z49,z8,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z6,z420]),(0,[z8,z2,z3,z490,z4,z5,z6]),(0,[z8,z2,z119,z4,z139,z5,z6])],[(0,[z8,z2,z3,z4,z232,z5,z6]),(1,[z8,z2,z3,z225,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z161])],[(0,[z8,z2,z491,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z96]),(0,[z33,z8,z2,z3,z75,z4,z6]),(0,[z8,z2,z3,z4,z5,z492,z6]),(0,[z8,z2,z3,z4,z5,z493,z6])],[(0,[z99,z2,z14,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z58,z52,z6]),(0,[z8,z2,z3,z4,z5,z494,z6]),(0,[z8,z40,z3,z4,z5,z35,z6]),(0,[z19,z8,z2,z4,z5,z6,z41]),(0,[z8,z2,z95,z3,z4,z31,z6])],[(0,[z62,z8,z2,z3,z51,z4,z6]),(0,[z7,z8,z2,z3,z4,z5,z43]),(0,[z8,z263,z2,z3,z4,z31,z6]),(0,[z133,z8,z2,z4,z5,z6,z41])],[(0,[z8,z2,z3,z4,z495,z5,z6]),(1,[z8,z2,z86,z4,z5,z41])],[(0,[z8,z2,z14,z3,z4,z31,z6]),(0,[z496,z8,z2,z3,z4,z5,z6]),(0,[z497,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z95,z3,z4,z5,z43])],[(1,[z8,z2,z3,z365,z5,z6]),(0,[z8,z2,z267,z3,z4,z5,z6]),(0,[z33,z113,z8,z2,z3,z4,z6]),(0,[z8,z498,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z432]),(0,[z8,z263,z2,z3,z4,z5,z43]),(0,[z8,z2,z499,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z37,z107,z6])],[(0,[z113,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z500,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z83,z6]),(0,[z8,z2,z3,z4,z5,z83,z41])]],
   [[(0,[z8,z2,z14,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z501,z5,z6]),(0,[z8,z2,z152,z3,z4,z5,z6])],[(0,[z8,z502,z2,z3,z4,z5,z6]),(0,[z503,z8,z2,z3,z4,z5,z6])],[],[(0,[z8,z2,z3,z82,z5,z6,z69]),(0,[z98,z8,z2,z3,z4,z5,z35]),(0,[z8,z2,z3,z4,z5,z504,z6])],[(0,[z8,z2,z3,z24,z4,z31,z6])],[(0,[z8,z2,z505,z3,z4,z5,z6]),(1,[z249,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z410,z6])],[(0,[z0,z8,z2,z3,z4,z5,z41]),(0,[z8,z74,z2,z3,z4,z31,z6])],[(0,[z8,z2,z3,z16,z4,z37,z6]),(0,[z8,z2,z3,z506,z4,z5,z6])],[(0,[z8,z2,z3,z15,z4,z5,z43]),(0,[z8,z34,z2,z3,z82,z5,z6]),(0,[z8,z2,z3,z44,z4,z5,z6])],[(0,[z8,z74,z2,z3,z4,z5,z43])],[(0,[z8,z507,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z441,z5,z6]),(0,[z8,z2,z3,z4,z5,z181,z69]),(0,[z8,z2,z508,z3,z4,z5,z6])],[(0,[z49,z8,z2,z86,z4,z5,z6]),(0,[z8,z2,z3,z509,z4,z5,z6]),(0,[z8,z2,z3,z510,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z511]),(0,[z8,z2,z3,z4,z5,z6,z512])],[(0,[z8,z513,z2,z3,z4,z5,z6])],[(1,[z8,z2,z3,z4,z137,z6]),(0,[z8,z2,z177,z4,z17,z5,z6])],[(0,[z8,z2,z3,z4,z37,z52,z6]),(0,[z8,z3,z4,z5,z35,z6,z161])],[(0,[z62,z2,z3,z4,z76,z5,z6]),(0,[z8,z2,z3,z4,z37,z37,z6]),(0,[z8,z2,z3,z4,z5,z6,z514])]],
   [[(0,[z148,z2,z3,z4,z29,z5,z6])],[(0,[z8,z2,z515,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z516,z5,z6]),(0,[z8,z517,z2,z3,z4,z5,z6])],[(0,[z19,z8,z2,z3,z4,z5,z41])],[(0,[z1,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z331,z5,z6]),(0,[z133,z8,z2,z3,z4,z5,z41]),(0,[z8,z271,z2,z3,z4,z5,z6]),(0,[z518,z8,z2,z3,z4,z5,z6])],[(0,[z8,z519,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z5,z6]),(0,[z8,z3,z4,z45,z5,z35,z6]),(0,[z98,z8,z2,z3,z520,z5,z6]),(0,[z8,z2,z3,z4,z5,z222,z6]),(1,[z8,z2,z3,z4,z37,z41]),(0,[z8,z2,z3,z4,z5,z69,z199])],[(1,[z8,z2,z3,z384,z5,z6]),(0,[z8,z88,z2,z3,z4,z89,z6])],[],[(0,[z8,z2,z3,z51,z29,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z521]),(0,[z8,z2,z3,z4,z76,z52,z6]),(0,[z8,z2,z3,z4,z522,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z523]),(0,[z8,z2,z177,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z76,z37,z6]),(0,[z8,z2,z524,z3,z4,z5,z6]),(0,[z8,z34,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z37,z6,z41])],[],[(0,[z525,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z526,z5,z6]),(0,[z8,z2,z3,z4,z5,z527,z6]),(0,[z8,z2,z3,z4,z5,z161,z41]),(0,[z8,z2,z3,z4,z528,z5,z6])],[(0,[z148,z8,z2,z3,z4,z5,z41]),(0,[z529,z8,z2,z3,z4,z5,z6]),(0,[z8,z530,z2,z3,z4,z5,z6])],[],[(0,[z8,z2,z3,z531,z4,z5,z6])],[(0,[z8,z3,z4,z89,z5,z52,z6]),(0,[z8,z2,z3,z4,z5,z532,z6])]],
   [[(0,[z148,z8,z2,z267,z4,z5,z6]),(0,[z7,z8,z2,z3,z4,z5,z181]),(0,[z533,z8,z2,z3,z4,z5,z6]),(1,[z8,z534,z3,z4,z5,z6])],[(0,[z8,z2,z3,z535,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z536])],[(0,[z8,z2,z3,z4,z5,z295,z6]),(0,[z8,z2,z3,z75,z4,z109,z5])],[(0,[z49,z8,z2,z3,z4,z37,z6]),(0,[z537,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z538,z5,z6]),(0,[z8,z2,z3,z4,z5,z539,z6])],[(0,[z148,z8,z2,z3,z4,z5,z276]),(0,[z8,z2,z3,z540,z4,z5,z6])],[(1,[z8,z2,z3,z4,z20,z6]),(1,[z8,z2,z95,z4,z5,z43])],[(0,[z148,z8,z279,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z73,z5,z6]),(0,[z8,z85,z2,z15,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z476]),(0,[z8,z88,z2,z3,z4,z31,z6]),(1,[z8,z2,z3,z4,z5,z26]),(0,[z8,z2,z3,z4,z189,z37,z6])],[(0,[z8,z2,z541,z3,z4,z5,z6]),(0,[z8,z40,z2,z3,z4,z31,z6]),(0,[z19,z8,z2,z3,z44,z5,z6]),(0,[z8,z2,z3,z4,z17,z5,z43])],[(0,[z542,z8,z2,z3,z4,z5,z6]),(0,[z99,z8,z2,z3,z4,z5,z181]),(0,[z8,z2,z3,z4,z36,z5,z6]),(0,[z8,z2,z543,z3,z4,z5,z6]),(0,[z8,z2,z3,z153,z4,z5,z69])],[(0,[z8,z88,z14,z3,z4,z5,z6]),(0,[z49,z8,z85,z3,z4,z5,z6]),(0,[z8,z88,z2,z3,z4,z5,z43]),(0,[z302,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z57,z5,z41])],[(0,[z8,z40,z14,z3,z4,z5,z6]),(0,[z8,z2,z3,z16,z45,z5,z6]),(1,[z8,z2,z3,z153,z5,z69])],[(1,[z170,z8,z2,z4,z5,z6])],[(0,[z27,z8,z2,z3,z4,z137,z6]),(0,[z8,z84,z40,z3,z4,z5,z6]),(0,[z8,z544,z2,z3,z4,z5,z6])],[(1,[z8,z545,z3,z4,z5,z6]),(0,[z8,z2,z3,z29,z45,z5,z6]),(0,[z8,z2,z86,z3,z4,z37,z6]),(0,[z8,z2,z3,z51,z4,z5,z6])],[(0,[z27,z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z5,z187,z6])]],
   [[(0,[z8,z2,z3,z82,z4,z31,z6]),(1,[z8,z2,z3,z4,z5,z420]),(0,[z8,z546,z2,z3,z4,z5,z6])],[],[(0,[z27,z8,z14,z3,z4,z5,z6]),(1,[z8,z2,z547,z4,z5,z6]),(0,[z8,z2,z3,z4,z548,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z549])],[(0,[z2,z3,z4,z5,z181,z6,z96]),(1,[z142,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z82,z4,z5,z43]),(0,[z8,z2,z64,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z183]),(0,[z8,z2,z316,z3,z4,z5,z6])],[(0,[z8,z2,z177,z3,z4,z187,z6]),(1,[z8,z2,z4,z443,z5,z6]),(0,[z8,z2,z3,z3,z4,z5,z43]),(0,[z8,z2,z3,z550,z4,z5,z6]),(0,[z8,z2,z3,z75,z4,z139,z6])],[(0,[z8,z2,z3,z51,z16,z5,z6]),(0,[z8,z102,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z6,z199])],[(0,[z8,z551,z2,z3,z4,z5,z6])],[(0,[z552,z8,z2,z3,z4,z5,z6]),(0,[z8,z84,z2,z3,z4,z5,z41]),(1,[z8,z85,z86,z4,z5,z6]),(0,[z8,z553,z2,z3,z4,z5,z43])],[(0,[z8,z2,z3,z4,z109,z37,z6]),(0,[z480,z8,z2,z3,z4,z5,z41])],[(0,[z554,z8,z2,z3,z4,z5,z6])],[(0,[z555,z8,z2,z3,z4,z5,z6]),(0,[z2,z14,z3,z24,z4,z5,z6]),(0,[z99,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z556,z4,z5,z6]),(1,[z8,z81,z3,z4,z5,z6])],[(0,[z23,z1,z2,z3,z4,z5,z6]),(0,[z206,z8,z2,z3,z4,z5,z41])],[(0,[z8,z2,z3,z557,z4,z5,z6]),(0,[z8,z2,z3,z75,z4,z5,z41])],[(0,[z168,z8,z2,z3,z4,z401,z6]),(0,[z558,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z177,z4,z5,z37,z6]),(0,[z8,z2,z3,z75,z4,z109,z6])],[(1,[z8,z2,z3,z4,z220,z6]),(0,[z8,z2,z3,z4,z5,z181,z6]),(0,[z8,z559,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z6,z161])],[(0,[z8,z2,z3,z4,z31,z6,z96])]],
   [[(0,[z8,z560,z2,z3,z4,z5,z6]),(0,[z113,z8,z2,z3,z4,z76,z6]),(1,[z8,z2,z3,z4,z227,z6])],[(0,[z8,z561,z2,z3,z4,z5,z6]),(0,[z562,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z563,z5,z6]),(0,[z8,z2,z3,z4,z5,z41,z199])],[(0,[z8,z2,z3,z4,z434,z5,z6]),(0,[z8,z2,z3,z4,z58,z202,z6]),(0,[z33,z8,z2,z3,z45,z5,z6]),(0,[z19,z312,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z276,z6]),(0,[z8,z2,z564,z3,z4,z5,z6]),(0,[z8,z2,z3,z82,z17,z5,z6])],[(0,[z8,z2,z3,z4,z5,z565,z6]),(0,[z8,z40,z2,z3,z4,z5,z83])],[(0,[z8,z566,z2,z3,z4,z5,z6]),(1,[z546,z2,z3,z4,z5,z6])],[],[],[(0,[z567,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z35,z6])],[(0,[z8,z2,z64,z24,z4,z5,z6]),(0,[z8,z2,z568,z3,z4,z5,z6])],[(0,[z8,z2,z3,z24,z4,z5,z43]),(0,[z8,z2,z547,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z569,z5,z6]),(0,[z8,z40,z2,z3,z4,z5,z161]),(0,[z8,z2,z3,z4,z5,z570,z6])],[(0,[z8,z14,z3,z4,z45,z5,z6]),(0,[z170,z8,z2,z4,z89,z5,z6]),(0,[z8,z2,z3,z571,z4,z5,z6])],[(0,[z113,z8,z2,z3,z4,z58,z6]),(0,[z8,z2,z4,z5,z83,z150,z6])],[(0,[z8,z2,z3,z572,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z573]),(0,[z8,z2,z3,z4,z5,z574,z6]),(0,[z8,z2,z575,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z576,z6]),(0,[z8,z2,z3,z44,z4,z5,z41])],[(0,[z8,z2,z3,z577,z4,z5,z6]),(0,[z8,z2,z3,z51,z4,z6,z199])]],
   [[(0,[z578,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z15,z4,z5,z6,z41]),(0,[z8,z2,z3,z4,z89,z37,z6])],[(0,[z8,z2,z3,z4,z139,z31,z6])],[(0,[z8,z2,z545,z3,z4,z5,z6]),(1,[z8,z2,z3,z50,z5,z6]),(0,[z579,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z31,z6])],[(0,[z8,z85,z2,z3,z4,z5,z6]),(0,[z49,z8,z2,z3,z4,z5,z432]),(0,[z8,z580,z2,z3,z4,z5,z6]),(1,[z132,z2,z3,z4,z5,z6]),(0,[z8,z74,z2,z95,z4,z5,z6])],[(0,[z8,z2,z3,z4,z581,z5,z6]),(0,[z7,z8,z2,z67,z4,z5,z6]),(0,[z98,z8,z40,z3,z4,z5,z6]),(0,[z8,z2,z4,z139,z93,z5,z6])],[(0,[z148,z8,z358,z3,z4,z5,z6]),(1,[z8,z2,z3,z411,z5,z6]),(1,[z8,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z5,z455,z41])],[(0,[z582,z8,z2,z3,z4,z5,z6]),(0,[z583,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z37,z202,z6])],[(0,[z8,z370,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z584,z5,z6]),(0,[z8,z2,z3,z4,z5,z52,z43]),(0,[z8,z585,z2,z3,z4,z5,z6]),(0,[z8,z2,z64,z4,z5,z37,z6]),(0,[z133,z8,z2,z46,z4,z5,z6]),(0,[z8,z517,z2,z3,z4,z5,z41])],[(0,[z586,z8,z2,z3,z4,z5,z6]),(0,[z8,z14,z3,z4,z5,z6,z161]),(0,[z168,z8,z2,z3,z4,z37,z6]),(1,[z19,z8,z2,z4,z5,z41]),(1,[z8,z2,z46,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z37,z43]),(0,[z8,z2,z3,z4,z5,z43,z512]),(0,[z587,z8,z2,z3,z4,z5,z6])],[(0,[z8,z102,z2,z3,z45,z5,z6]),(0,[z8,z2,z588,z3,z4,z5,z6]),(0,[z8,z2,z589,z3,z4,z5,z6]),(0,[z8,z590,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z31,z5,z6]),(0,[z8,z2,z3,z591,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z281]),(0,[z98,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z37,z277,z6])],[(0,[z8,z2,z3,z4,z5,z6,z592]),(0,[z23,z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z37,z58,z6]),(0,[z8,z2,z46,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z158,z31,z6]),(1,[z8,z2,z3,z4,z5,z61])],[(0,[z593,z8,z2,z3,z4,z5,z6]),(0,[z594,z8,z2,z3,z4,z5,z6]),(0,[z595,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z153,z4,z5,z6])],[(0,[z8,z2,z596,z3,z4,z5,z6]),(0,[z597,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z177,z3,z4,z5,z41]),(0,[z8,z598,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z76,z202,z6]),(0,[z8,z2,z3,z4,z5,z599,z6]),(0,[z33,z8,z2,z3,z4,z52,z6])],[(0,[z8,z2,z3,z4,z5,z272,z6]),(1,[z8,z42,z3,z4,z52,z6]),(1,[z8,z2,z3,z4,z360,z6]),(0,[z8,z2,z64,z3,z4,z5,z222]),(0,[z33,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z6,z69])],[(0,[z8,z42,z88,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z89,z5,z287]),(0,[z8,z2,z3,z4,z600,z5,z6]),(0,[z8,z2,z3,z4,z163,z5,z6]),(0,[z8,z2,z3,z4,z601,z5,z6])],[(1,[z168,z2,z24,z4,z5,z6]),(0,[z113,z8,z2,z547,z4,z5,z6]),(0,[z8,z602,z2,z3,z4,z5,z6]),(0,[z8,z42,z2,z3,z4,z52,z6]),(0,[z8,z2,z3,z4,z37,z43,z6])],[(0,[z8,z42,z2,z3,z4,z37,z6])],[],[(0,[z603,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z604])],[(0,[z168,z8,z370,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z243,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z605]),(0,[z8,z2,z3,z4,z606,z5,z6])],[(1,[z8,z2,z3,z4,z5,z301])],[],[(0,[z62,z8,z2,z3,z4,z76,z6]),(0,[z8,z463,z2,z3,z4,z5,z41])],[(0,[z8,z2,z3,z4,z5,z6,z190])],[(0,[z62,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z264,z89,z5]),(1,[z8,z2,z3,z4,z5,z183])],[(0,[z8,z2,z3,z607,z4,z5,z6]),(0,[z8,z2,z3,z4,z139,z5,z199])],[(0,[z27,z8,z2,z3,z4,z5,z573]),(0,[z8,z40,z2,z3,z4,z5,z43])],[(0,[z8,z2,z3,z79,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z18,z6]),(0,[z8,z2,z3,z608,z4,z5,z6]),(1,[z8,z2,z44,z4,z5,z41])]],
   [[(0,[z609,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z610])],[(0,[z8,z2,z3,z114,z4,z5,z6]),(0,[z8,z2,z611,z3,z4,z5,z6]),(0,[z612,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z613,z5,z6]),(0,[z8,z2,z3,z143,z4,z83,z6])],[(0,[z8,z84,z85,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z614,z5,z6])],[(0,[z1,z2,z177,z3,z4,z5,z6]),(0,[z54,z8,z2,z3,z4,z5,z43])],[(1,[z174,z8,z2,z3,z4,z5]),(0,[z7,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z45,z5,z41]),(0,[z615,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z209,z41]),(0,[z8,z2,z3,z51,z4,z5,z41]),(1,[z8,z616,z3,z4,z5,z6])],[(0,[z27,z8,z2,z3,z4,z5,z43]),(0,[z617,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z314]),(0,[z8,z2,z3,z4,z5,z41,z618])],[(0,[z8,z2,z3,z619,z4,z5,z6]),(0,[z62,z8,z2,z3,z4,z58,z6]),(1,[z8,z2,z3,z4,z417,z6]),(0,[z8,z2,z95,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z29,z31,z6]),(0,[z8,z263,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z37,z212,z6]),(0,[z8,z2,z3,z51,z4,z57,z6])],[],[(0,[z8,z2,z14,z3,z4,z5,z6]),(0,[z620,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z64,z3,z4,z5,z41]),(0,[z8,z2,z316,z3,z4,z5,z41])],[(0,[z8,z2,z3,z4,z29,z5,z43])],[(0,[z8,z2,z3,z4,z31,z6,z199])],[(0,[z8,z2,z3,z4,z5,z621,z6]),(0,[z8,z2,z622,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z264,z5]),(0,[z8,z623,z2,z3,z4,z5,z6])],[(1,[z8,z2,z4,z37,z6,z41])],[(0,[z8,z88,z84,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z226,z6]),(0,[z8,z624,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z625])],[(1,[z8,z2,z3,z4,z232,z6])]],
   [[(0,[z8,z71,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z15,z4,z5,z6]),(0,[z133,z8,z85,z2,z4,z5,z6])],[(0,[z8,z74,z2,z3,z4,z5,z6])],[(0,[z113,z8,z2,z3,z4,z31,z6]),(0,[z626,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z31,z181,z6]),(0,[z8,z2,z3,z4,z5,z181,z41]),(0,[z8,z2,z3,z4,z5,z221,z6])],[(0,[z8,z2,z627,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z240]),(0,[z8,z628,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z75,z51,z4,z6]),(0,[z629,z8,z2,z3,z4,z5,z6])],[],[(0,[z98,z7,z8,z2,z3,z4,z5]),(0,[z630,z8,z2,z3,z4,z5,z6]),(1,[z8,z2,z3,z520,z5,z6]),(0,[z98,z8,z2,z3,z4,z109,z5]),(0,[z8,z40,z2,z3,z4,z5,z199]),(0,[z19,z8,z2,z64,z4,z5,z6])],[(0,[z98,z8,z2,z90,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z43,z161]),(0,[z133,z8,z2,z64,z4,z5,z6]),(0,[z33,z8,z2,z446,z4,z5,z6])],[(0,[z8,z2,z95,z177,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z43,z96]),(0,[z19,z8,z2,z3,z4,z37,z6]),(1,[z8,z2,z64,z4,z37,z6])],[(0,[z8,z2,z177,z4,z5,z6,z41]),(0,[z8,z2,z3,z4,z5,z6,z631]),(0,[z49,z8,z2,z3,z4,z481,z6]),(0,[z133,z8,z2,z3,z4,z37,z6])],[(0,[z632,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z16,z4,z31,z6]),(0,[z98,z8,z34,z3,z4,z5,z6])],[(0,[z8,z2,z95,z24,z4,z5,z6]),(0,[z8,z633,z2,z3,z4,z5,z6]),(0,[z8,z534,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z83,z394,z6])],[(0,[z8,z2,z634,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z635]),(0,[z8,z2,z95,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z636])],[(1,[z8,z2,z607,z4,z5,z6]),(0,[z637,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z50,z5,z6]),(0,[z8,z34,z88,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z35,z6]),(0,[z8,z2,z3,z4,z5,z35,z41])],[(0,[z8,z2,z3,z4,z5,z573,z6]),(0,[z8,z2,z3,z638,z4,z5,z6]),(0,[z7,z8,z188,z3,z4,z5,z6]),(0,[z8,z85,z86,z3,z4,z5,z6]),(0,[z8,z40,z2,z3,z4,z5,z35]),(0,[z125,z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z121,z4,z5,z43])]],
   [[(0,[z8,z2,z3,z4,z5,z96,z41]),(0,[z8,z34,z2,z3,z4,z37,z6]),(0,[z8,z639,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z89,z76,z6]),(0,[z8,z2,z3,z4,z31,z538,z6])],[(0,[z8,z2,z640,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z641,z5,z6]),(1,[z8,z2,z114,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z642,z6]),(0,[z8,z2,z3,z643,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z644]),(0,[z8,z74,z2,z3,z4,z539,z6])],[(0,[z148,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z336,z4,z5,z6]),(0,[z8,z2,z3,z572,z4,z5,z41])],[(0,[z33,z62,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z645,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z6]),(0,[z8,z450,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z82,z4,z5,z169]),(0,[z8,z2,z3,z4,z5,z6,z646])],[(0,[z1,z8,z2,z3,z4,z31,z6]),(0,[z8,z34,z85,z3,z4,z5,z6]),(0,[z8,z256,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z139,z5,z43]),(1,[z33,z8,z2,z3,z202,z6])],[(1,[z8,z2,z3,z4,z31,z41]),(0,[z8,z2,z616,z3,z4,z5,z6])],[(1,[z8,z2,z322,z4,z5,z6]),(0,[z113,z8,z2,z3,z4,z5,z301]),(0,[z8,z85,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z327,z5,z6])],[(0,[z8,z2,z122,z3,z4,z5,z6]),(0,[z1,z8,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z647,z4,z5,z6]),(0,[z8,z2,z3,z225,z4,z5,z6]),(0,[z8,z2,z3,z4,z37,z6,z175]),(0,[z8,z2,z3,z4,z93,z5,z6])],[(0,[z168,z8,z2,z3,z441,z5,z6])],[(0,[z8,z2,z3,z4,z109,z5,z96]),(0,[z8,z3,z4,z45,z5,z52,z6])],[(0,[z8,z2,z3,z648,z4,z5,z6]),(0,[z8,z2,z3,z4,z89,z58,z6]),(0,[z7,z8,z2,z10,z4,z5,z6]),(0,[z146,z8,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z5,z6,z649])],[(0,[z8,z2,z3,z650,z4,z5,z6])],[(0,[z8,z2,z651,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z202,z43])]],
   [[(0,[z8,z2,z3,z4,z76,z5,z43]),(0,[z8,z2,z3,z652,z4,z5,z6]),(0,[z8,z653,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z5,z41])],[(0,[z8,z2,z3,z16,z5,z6,z69]),(0,[z8,z2,z3,z411,z4,z5,z6]),(0,[z98,z8,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z17,z5,z6]),(0,[z8,z2,z3,z4,z57,z37,z6])],[(0,[z23,z8,z2,z3,z4,z5,z43]),(0,[z98,z8,z2,z77,z4,z5,z6]),(0,[z8,z2,z46,z3,z4,z5,z41])],[(0,[z8,z88,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z52,z6,z199]),(0,[z8,z2,z3,z4,z31,z57,z6]),(0,[z595,z8,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z153,z4,z5,z41]),(0,[z8,z534,z102,z3,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z190]),(0,[z8,z2,z3,z29,z5,z6,z69])],[(0,[z8,z2,z654,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z58,z43]),(1,[z8,z129,z3,z4,z5,z6])],[(0,[z8,z655,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z468,z5,z6]),(0,[z8,z2,z3,z656,z4,z5,z6])],[(0,[z8,z84,z3,z4,z45,z5,z6]),(0,[z49,z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z31,z6,z69])],[(0,[z8,z2,z3,z4,z5,z657,z6]),(0,[z33,z8,z2,z3,z4,z202,z6])],[(0,[z8,z2,z3,z4,z658,z5,z6]),(0,[z8,z2,z3,z4,z5,z659,z6]),(0,[z8,z2,z3,z4,z660,z5,z6])],[(0,[z8,z2,z3,z661,z4,z5,z6]),(0,[z8,z2,z3,z4,z662,z5,z6])],[(0,[z8,z2,z3,z4,z5,z68,z6])],[(0,[z8,z2,z3,z4,z5,z6,z618]),(0,[z663,z8,z2,z3,z4,z5,z6]),(0,[z8,z263,z2,z3,z82,z5,z6]),(0,[z8,z2,z3,z82,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z43,z43]),(1,[z8,z2,z3,z4,z139,z199])],[(0,[z8,z2,z3,z3,z4,z5,z6])],[(0,[z27,z8,z2,z607,z4,z5,z6]),(0,[z27,z2,z14,z3,z4,z5,z6]),(0,[z8,z84,z2,z3,z4,z37,z6]),(1,[z8,z2,z3,z4,z5,z314]),(0,[z8,z664,z2,z3,z4,z5,z6])],[(0,[z665,z8,z2,z3,z4,z5,z6]),(0,[z8,z34,z263,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z666,z3,z4,z5,z6]),(0,[z8,z553,z2,z3,z4,z5,z6]),(0,[z667,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z394,z6])],[(0,[z307,z8,z2,z3,z4,z5,z6]),(0,[z133,z8,z2,z3,z4,z5,z418]),(0,[z668,z8,z2,z3,z4,z5,z6])],[(0,[z49,z8,z3,z15,z4,z5,z6]),(0,[z8,z2,z86,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z669,z5,z6]),(0,[z8,z2,z3,z75,z4,z52,z6]),(0,[z206,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z4,z5,z43,z6,z41]),(0,[z8,z670,z2,z3,z4,z5,z6])],[(0,[z8,z40,z2,z3,z4,z5,z69]),(0,[z8,z402,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z75,z4,z37,z6])],[(0,[z8,z84,z3,z4,z5,z6,z161]),(0,[z8,z34,z2,z3,z45,z5,z6]),(1,[z8,z309,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z150,z6])],[(0,[z8,z671,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z672,z6]),(0,[z8,z2,z86,z3,z4,z5,z43]),(0,[z8,z2,z3,z45,z57,z5,z6])],[(0,[z174,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z401,z6]),(0,[z8,z673,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z156,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z6,z66]),(0,[z168,z8,z545,z3,z4,z5,z6]),(1,[z8,z2,z3,z4,z5,z169])],[(0,[z8,z8,z2,z3,z4,z5,z6]),(0,[z27,z8,z2,z322,z4,z5,z6]),(0,[z674,z8,z2,z3,z4,z5,z6]),(0,[z675,z8,z2,z3,z4,z5,z6]),(0,[z8,z676,z2,z3,z4,z5,z6]),(0,[z8,z102,z2,z3,z4,z31,z6])],[(0,[z8,z677,z2,z3,z4,z5,z6]),(0,[z7,z8,z2,z3,z4,z5,z41]),(0,[z8,z85,z2,z4,z5,z37,z6]),(0,[z496,z8,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z69,z41])],[(0,[z168,z1,z2,z3,z4,z5,z6]),(0,[z113,z62,z2,z3,z4,z5,z6]),(1,[z113,z2,z3,z4,z58,z6]),(0,[z8,z2,z3,z4,z5,z6,z78])],[(0,[z8,z2,z3,z4,z109,z31,z6]),(0,[z103,z8,z2,z3,z4,z5,z6]),(0,[z8,z102,z2,z3,z4,z5,z43])],[(0,[z8,z2,z3,z75,z4,z58,z6]),(0,[z8,z144,z2,z3,z4,z5,z6]),(0,[z8,z263,z2,z3,z4,z5,z41])],[(0,[z8,z2,z177,z86,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z678,z6])],[(0,[z8,z2,z14,z3,z4,z5,z41]),(1,[z8,z2,z3,z4,z327,z6]),(0,[z8,z2,z3,z4,z5,z211,z43]),(0,[z8,z2,z3,z4,z109,z5,z43])]],
   [[(0,[z0,z8,z2,z3,z4,z37,z6])],[(0,[z8,z2,z3,z679,z4,z5,z6]),(0,[z8,z2,z3,z333,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z294,z6])],[],[(1,[z8,z2,z3,z4,z28,z6]),(0,[z8,z2,z3,z24,z4,z5,z6]),(0,[z99,z8,z2,z3,z4,z5,z41]),(0,[z8,z680,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z520,z5,z6]),(0,[z132,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z46,z4,z5,z37,z6]),(1,[z133,z8,z2,z4,z5,z41])],[(0,[z8,z2,z3,z4,z5,z6,z681]),(0,[z8,z2,z4,z31,z5,z37,z6]),(0,[z33,z8,z616,z3,z4,z5,z6])],[(1,[z8,z85,z2,z4,z37,z6]),(0,[z8,z2,z3,z44,z4,z37,z6]),(0,[z682,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z43,z199]),(0,[z8,z2,z3,z51,z57,z5,z6])],[(0,[z8,z2,z3,z683,z4,z5,z6]),(0,[z8,z2,z3,z4,z684,z5,z6]),(0,[z8,z2,z3,z685,z4,z5,z6]),(0,[z8,z2,z686,z3,z4,z5,z6]),(0,[z8,z102,z2,z3,z153,z5,z6])],[(0,[z8,z2,z3,z15,z4,z5,z41]),(0,[z8,z2,z687,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z688]),(0,[z133,z8,z2,z3,z4,z5,z511]),(0,[z8,z2,z3,z4,z5,z340,z43]),(1,[z8,z2,z3,z75,z4,z109])],[(0,[z8,z2,z3,z4,z5,z511,z6]),(0,[z8,z74,z2,z3,z4,z5,z41])],[(0,[z27,z8,z84,z3,z4,z5,z6]),(0,[z8,z2,z3,z689,z4,z5,z6]),(0,[z113,z8,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z690,z4,z5,z6]),(0,[z8,z2,z3,z4,z691,z5,z6])],[(0,[z692,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z86,z3,z4,z5,z476])],[(0,[z168,z8,z2,z3,z365,z5,z6]),(0,[z49,z142,z2,z3,z4,z5,z6])],[(1,[z8,z2,z122,z3,z4,z5]),(0,[z8,z2,z177,z3,z4,z5,z337]),(0,[z8,z2,z3,z143,z4,z5,z6]),(0,[z8,z693,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z43,z35]),(1,[z8,z74,z2,z4,z5,z41]),(0,[z8,z2,z334,z4,z5,z83,z6]),(0,[z8,z694,z2,z3,z4,z5,z6])],[(1,[z8,z2,z3,z4,z5,z6]),(0,[z27,z8,z2,z3,z4,z5,z66]),(1,[z8,z263,z3,z45,z5,z6]),(0,[z8,z2,z4,z89,z443,z5,z6])],[]],
   [[(0,[z695,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z67,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z52,z6])],[(0,[z8,z2,z3,z16,z4,z5,z43]),(0,[z8,z2,z3,z4,z5,z43,z181]),(0,[z8,z2,z44,z4,z17,z5,z6]),(0,[z8,z2,z3,z4,z5,z37,z6]),(0,[z8,z2,z3,z4,z5,z696,z6])],[(0,[z8,z2,z3,z4,z481,z5,z6]),(0,[z49,z133,z8,z2,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z697,z6]),(0,[z8,z2,z64,z3,z44,z5,z6]),(0,[z8,z2,z3,z4,z5,z6,z165])],[(0,[z1,z2,z14,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z698,z6]),(0,[z33,z8,z2,z3,z4,z89,z6])],[(0,[z8,z2,z177,z64,z4,z5,z6]),(0,[z8,z2,z3,z699,z4,z5,z6])],[(0,[z8,z2,z3,z4,z700,z5,z6]),(2,[z8,z2,z4,z37,z41]),(0,[z8,z102,z2,z3,z4,z5,z83]),(0,[z701,z8,z2,z3,z4,z5,z6])],[(0,[z8,z2,z177,z3,z4,z37,z6]),(0,[z8,z34,z2,z3,z4,z149,z6])],[(0,[z8,z2,z3,z702,z4,z5,z6])],[(0,[z8,z2,z3,z82,z29,z5,z6]),(0,[z100,z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z309,z3,z4,z5,z6]),(0,[z33,z546,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z109,z5,z83])],[(0,[z98,z8,z2,z3,z4,z357,z6])],[(0,[z84,z2,z14,z3,z4,z5,z6]),(0,[z49,z8,z2,z3,z4,z5,z240])],[(1,[z49,z8,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z703,z5,z6])],[(0,[z168,z8,z2,z3,z4,z31,z6])],[(0,[z8,z2,z95,z4,z5,z37,z6])],[(0,[z8,z2,z3,z4,z5,z704,z6]),(1,[z8,z2,z3,z4,z539,z6]),(0,[z8,z2,z3,z4,z705,z5,z6])],[(0,[z8,z74,z2,z3,z4,z48,z6]),(0,[z8,z266,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z706,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z8,z2,z3,z707,z5,z6]),(0,[z23,z2,z24,z4,z37,z6]),(0,[z8,z2,z3,z4,z73,z41]),(0,[z8,z351,z3,z4,z5,z115]),(0,[z113,z2,z3,z4,z708,z6]),(0,[z8,z2,z86,z4,z5,z41]),(0,[z709,z8,z2,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z162]),(0,[z8,z2,z4,z710,z5,z6])],[(0,[z25,z546,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z711]),(0,[z8,z2,z3,z4,z712,z6]),(0,[z8,z2,z564,z4,z5,z43]),(0,[z713,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z335,z199]),(0,[z8,z2,z3,z4,z61,z199])],[(0,[z0,z8,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z5,z432]),(0,[z8,z2,z4,z443,z5,z43]),(0,[z8,z714,z3,z4,z5,z6]),(0,[z8,z2,z4,z93,z37,z6]),(0,[z8,z2,z3,z4,z31,z715])],[(0,[z49,z8,z15,z4,z481,z6]),(0,[z8,z34,z3,z82,z5,z41]),(0,[z8,z2,z3,z4,z37,z716])],[(0,[z23,z2,z3,z97,z5,z6]),(0,[z148,z358,z3,z29,z5,z6]),(0,[z8,z2,z717,z4,z5,z6]),(0,[z8,z88,z4,z89,z443,z6]),(0,[z8,z2,z3,z4,z5,z718]),(0,[z8,z2,z3,z719,z5,z6])],[(0,[z8,z2,z3,z4,z5,z720]),(0,[z8,z2,z177,z4,z5,z721]),(0,[z133,z8,z2,z50,z5,z6]),(0,[z8,z85,z86,z4,z5,z43]),(0,[z8,z2,z3,z399,z57,z6]),(0,[z249,z2,z3,z520,z5,z6]),(0,[z8,z2,z3,z4,z294,z6])],[(0,[z8,z2,z3,z4,z722,z6]),(0,[z8,z2,z16,z17,z37,z6]),(0,[z144,z2,z3,z4,z5,z432]),(0,[z8,z616,z3,z4,z5,z61])],[(0,[z194,z8,z3,z4,z5,z161]),(0,[z8,z2,z3,z4,z723,z6]),(0,[z98,z8,z3,z4,z5,z532]),(0,[z8,z2,z4,z5,z43,z135])],[(0,[z8,z545,z3,z4,z5,z190]),(0,[z8,z2,z3,z4,z5,z724]),(0,[z8,z188,z3,z4,z243,z6]),(0,[z725,z8,z2,z3,z4,z5]),(0,[z8,z81,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z726,z6]),(0,[z8,z2,z3,z75,z4,z36])],[(0,[z8,z2,z3,z4,z226,z43]),(0,[z8,z2,z29,z17,z37,z6]),(0,[z8,z2,z3,z4,z727,z6]),(0,[z8,z728,z3,z4,z5,z6]),(0,[z8,z40,z188,z3,z4,z5]),(0,[z8,z2,z3,z4,z729,z6]),(0,[z8,z2,z3,z4,z730,z6]),(0,[z8,z731,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z232,z43]),(0,[z8,z2,z3,z4,z5,z732]),(0,[z8,z2,z622,z4,z5,z41]),(0,[z8,z2,z67,z4,z733,z6]),(0,[z734,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z735]),(0,[z8,z398,z3,z4,z52,z6]),(0,[z8,z2,z3,z4,z5,z736]),(0,[z8,z2,z3,z225,z5,z69]),(0,[z8,z2,z153,z4,z37,z41]),(0,[z8,z2,z119,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z737])],[(0,[z8,z2,z177,z4,z5,z418]),(0,[z8,z2,z738,z4,z5,z6]),(0,[z8,z2,z114,z4,z5,z739]),(0,[z8,z740,z3,z4,z31,z6])],[(0,[z8,z2,z3,z4,z741,z6]),(0,[z8,z2,z3,z29,z5,z379]),(0,[z8,z2,z3,z50,z5,z240]),(0,[z8,z2,z3,z4,z31,z240]),(0,[z8,z2,z3,z4,z742,z6]),(0,[z8,z2,z3,z51,z219,z6])],[(0,[z8,z2,z3,z384,z28,z6]),(0,[z8,z2,z4,z5,z277,z41]),(0,[z8,z2,z338,z4,z31,z6]),(0,[z8,z743,z3,z4,z5,z6]),(0,[z19,z8,z2,z104,z5,z6])],[(0,[z8,z2,z3,z4,z37,z124]),(0,[z49,z8,z15,z4,z5,z432]),(0,[z8,z2,z3,z4,z744,z6]),(0,[z8,z2,z3,z520,z31,z6]),(0,[z8,z2,z3,z4,z5,z511])]],
   [[(0,[z8,z2,z3,z745,z5,z6]),(0,[z8,z55,z2,z4,z5,z41]),(0,[z8,z309,z3,z4,z20,z6])],[(0,[z8,z2,z3,z4,z746,z6]),(0,[z8,z2,z3,z747,z5,z6]),(0,[z8,z2,z3,z748,z5,z6]),(0,[z8,z88,z3,z4,z89,z287]),(0,[z8,z40,z2,z4,z5,z150]),(0,[z8,z309,z3,z4,z5,z26]),(0,[z8,z2,z3,z4,z749,z37])],[(0,[z14,z24,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z750]),(1,[z2,z3,z29,z226,z6]),(0,[z8,z2,z751,z4,z5,z6]),(0,[z8,z2,z547,z4,z5,z752])],[(0,[z8,z2,z753,z4,z5,z6]),(0,[z8,z2,z4,z754,z5,z6]),(0,[z8,z755,z3,z4,z5,z6]),(0,[z546,z2,z3,z4,z5,z43]),(0,[z8,z2,z152,z4,z5,z737])],[(0,[z8,z2,z3,z756,z5,z6]),(0,[z8,z2,z3,z51,z390,z6]),(0,[z8,z2,z3,z4,z5,z757]),(0,[z8,z2,z4,z758,z5,z6]),(0,[z312,z2,z3,z4,z5,z41]),(0,[z133,z8,z2,z4,z360,z6]),(0,[z8,z2,z64,z4,z37,z43])],[(0,[z8,z2,z3,z441,z5,z6]),(0,[z2,z24,z29,z17,z5,z6]),(0,[z8,z759,z3,z4,z5,z6]),(0,[z241,z2,z3,z29,z5,z6]),(0,[z8,z2,z3,z51,z4,z115]),(0,[z8,z2,z3,z4,z5,z760]),(0,[z8,z2,z3,z4,z5,z761])],[(0,[z8,z2,z607,z4,z31,z6]),(0,[z8,z2,z3,z4,z762,z6]),(0,[z8,z2,z10,z4,z243,z6]),(0,[z8,z2,z3,z4,z763,z5])],[(0,[z8,z2,z3,z4,z5,z764]),(0,[z8,z71,z547,z4,z5,z6]),(0,[z8,z85,z4,z45,z37,z6]),(0,[z8,z2,z3,z4,z5,z765]),(0,[z19,z8,z2,z4,z5,z766])],[(0,[z8,z2,z3,z4,z767,z6]),(0,[z8,z2,z3,z4,z149,z6]),(0,[z8,z2,z3,z4,z5,z768]),(0,[z8,z2,z3,z4,z37,z41]),(0,[z8,z2,z446,z4,z38,z6])],[(0,[z8,z2,z3,z384,z5,z6]),(0,[z8,z14,z607,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z769]),(0,[z8,z2,z4,z31,z43,z41])],[(0,[z770,z8,z2,z3,z4,z5]),(0,[z8,z2,z246,z4,z37,z6]),(0,[z8,z2,z114,z4,z31,z6]),(0,[z8,z2,z547,z79,z5,z6]),(0,[z8,z2,z4,z669,z37,z6]),(0,[z8,z2,z4,z37,z209,z41]),(0,[z8,z2,z4,z31,z300,z6]),(0,[z8,z2,z4,z5,z512,z41]),(0,[z8,z2,z4,z5,z300,z41])],[(0,[z8,z2,z4,z37,z41,z618]),(0,[z8,z517,z2,z4,z37,z41])],[(0,[z27,z14,z3,z4,z5,z66]),(0,[z8,z2,z3,z4,z771,z6]),(0,[z8,z2,z3,z4,z5,z772]),(0,[z8,z2,z3,z45,z5,z78]),(0,[z8,z2,z3,z4,z327,z26])],[(0,[z8,z358,z3,z4,z5,z41]),(0,[z8,z2,z50,z5,z37,z6]),(0,[z98,z8,z3,z4,z5,z161]),(0,[z8,z2,z77,z4,z357,z6]),(0,[z8,z2,z152,z4,z37,z6])],[(0,[z8,z370,z3,z4,z5,z124]),(0,[z8,z2,z3,z331,z5,z6]),(0,[z62,z2,z3,z4,z205,z6]),(0,[z8,z351,z3,z51,z4,z6]),(0,[z8,z2,z773,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z774]),(0,[z8,z2,z4,z17,z20,z6]),(0,[z155,z2,z3,z4,z37,z6])],[(0,[z8,z2,z3,z4,z775,z6]),(0,[z8,z2,z156,z4,z37,z6]),(0,[z8,z2,z3,z4,z776,z6])]],
   [[(0,[z2,z3,z29,z5,z226,z6]),(0,[z8,z2,z3,z50,z5,z43]),(0,[z8,z2,z3,z4,z5,z777]),(0,[z8,z2,z3,z778,z5,z6]),(0,[z8,z2,z3,z4,z5,z779])],[(0,[z8,z2,z322,z4,z31,z6]),(0,[z8,z2,z780,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z781]),(0,[z8,z358,z267,z4,z5,z6]),(0,[z7,z2,z3,z4,z243,z96]),(0,[z8,z2,z3,z4,z782,z6]),(0,[z8,z2,z3,z783,z5,z6])],[(0,[z8,z2,z3,z390,z5,z115]),(0,[z8,z2,z3,z4,z184,z199]),(0,[z8,z3,z4,z5,z784,z6]),(0,[z33,z8,z2,z3,z202,z43])],[(0,[z113,z2,z547,z4,z58,z6]),(0,[z8,z2,z3,z4,z171,z6])],[(0,[z8,z2,z3,z4,z5,z785]),(0,[z8,z2,z94,z4,z37,z6]),(0,[z8,z534,z3,z4,z5,z6]),(0,[z8,z2,z64,z17,z37,z6]),(0,[z8,z2,z4,z5,z37,z162]),(0,[z8,z2,z3,z786,z5,z6]),(0,[z54,z8,z3,z4,z5,z512])],[(0,[z8,z2,z3,z4,z5,z787]),(0,[z8,z2,z3,z4,z788,z6]),(0,[z8,z2,z3,z4,z5,z789]),(0,[z8,z790,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z791]),(0,[z8,z2,z3,z4,z5,z711]),(0,[z8,z2,z217,z4,z37,z6])],[(0,[z14,z3,z4,z5,z96,z161]),(0,[z8,z358,z3,z4,z5,z276]),(0,[z8,z2,z4,z5,z37,z432]),(0,[z8,z2,z3,z4,z5,z792]),(0,[z8,z2,z46,z4,z37,z43]),(0,[z302,z8,z2,z4,z5,z41])],[(0,[z8,z370,z3,z4,z5,z41]),(0,[z19,z312,z2,z4,z5,z41]),(0,[z8,z2,z3,z4,z749,z5])],[(0,[z8,z2,z106,z4,z37,z6]),(0,[z8,z2,z177,z441,z5,z6]),(0,[z307,z2,z3,z4,z58,z6]),(0,[z259,z8,z2,z4,z5,z41])],[(0,[z8,z2,z3,z441,z22,z6]),(0,[z113,z8,z2,z4,z37,z41]),(0,[z8,z34,z2,z4,z793,z6]),(0,[z8,z2,z3,z225,z5,z169]),(0,[z8,z794,z2,z4,z5,z6]),(0,[z33,z8,z2,z3,z202,z61])],[(0,[z8,z2,z3,z795,z5,z6]),(0,[z8,z2,z4,z37,z181,z41]),(0,[z8,z85,z4,z92,z5,z6]),(0,[z796,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z20,z6]),(0,[z8,z2,z3,z4,z31,z797])],[(0,[z8,z2,z4,z798,z5,z6]),(0,[z8,z2,z24,z441,z5,z6]),(0,[z8,z2,z3,z4,z799,z6]),(0,[z8,z2,z177,z4,z37,z41]),(0,[z8,z2,z3,z16,z5,z379]),(0,[z8,z351,z3,z390,z5,z6]),(0,[z33,z8,z2,z114,z4,z6]),(1,[z8,z2,z50,z37,z6]),(0,[z8,z2,z3,z800,z5,z6]),(0,[z100,z2,z90,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z26]),(0,[z801,z2,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z802,z41]),(0,[z803,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z31,z190]),(0,[z8,z2,z3,z4,z5,z804]),(0,[z8,z2,z3,z4,z805,z6]),(0,[z8,z2,z3,z806,z5,z6]),(0,[z8,z2,z3,z4,z5,z807])],[(0,[z0,z2,z24,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z808]),(0,[z99,z249,z2,z3,z4,z5]),(0,[z809,z2,z3,z4,z5,z6]),(0,[z8,z129,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z810,z43])],[(0,[z8,z2,z811,z4,z5,z6]),(0,[z8,z2,z24,z4,z37,z41]),(0,[z8,z2,z3,z4,z5,z812]),(0,[z8,z2,z67,z4,z5,z340]),(0,[z8,z450,z2,z4,z37,z6]),(0,[z33,z8,z2,z3,z68,z6])],[(0,[z8,z2,z3,z4,z5,z813]),(0,[z8,z2,z3,z4,z5,z814]),(0,[z8,z2,z3,z4,z815,z6]),(0,[z113,z2,z3,z4,z538,z6]),(0,[z8,z2,z3,z816,z5,z6]),(0,[z8,z2,z3,z4,z5,z817]),(0,[z8,z2,z4,z5,z169,z818]),(0,[z8,z81,z3,z4,z327,z6]),(0,[z8,z2,z3,z4,z360,z43]),(0,[z8,z819,z3,z4,z5,z6]),(0,[z8,z2,z3,z153,z5,z69])]],
   [[(0,[z8,z2,z95,z4,z5,z281]),(0,[z8,z2,z114,z4,z5,z301]),(0,[z8,z188,z3,z4,z37,z6]),(0,[z170,z8,z2,z4,z5,z6]),(0,[z8,z88,z3,z4,z193,z6]),(0,[z820,z8,z3,z4,z5,z41])],[(0,[z8,z2,z4,z5,z340,z41]),(0,[z8,z2,z3,z821,z5,z6]),(0,[z8,z2,z3,z51,z278,z6]),(0,[z8,z2,z3,z4,z5,z822])],[(0,[z8,z2,z3,z4,z823,z6]),(0,[z578,z2,z3,z4,z5,z96]),(0,[z8,z824,z3,z4,z5,z6]),(0,[z8,z2,z3,z326,z5,z41]),(0,[z8,z2,z3,z825,z31,z6]),(0,[z8,z2,z119,z4,z343,z6])],[(0,[z8,z2,z3,z4,z5,z826]),(0,[z8,z827,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z227,z181]),(0,[z8,z2,z3,z4,z243,z41]),(0,[z8,z2,z4,z37,z6,z635]),(0,[z8,z2,z3,z4,z828,z6]),(0,[z480,z8,z2,z4,z37,z41])],[(0,[z8,z2,z3,z4,z137,z66]),(0,[z8,z829,z3,z4,z5,z6]),(0,[z8,z2,z830,z3,z4,z5]),(0,[z23,z2,z3,z16,z37,z6]),(0,[z8,z2,z3,z831,z4,z6]),(0,[z832,z2,z3,z4,z5,z6]),(0,[z170,z8,z2,z4,z5,z833]),(0,[z8,z2,z4,z37,z35,z41]),(0,[z302,z8,z2,z17,z37,z6]),(0,[z8,z2,z3,z4,z5,z420]),(0,[z8,z2,z444,z4,z5,z43])],[(0,[z8,z2,z654,z4,z5,z41]),(0,[z62,z2,z3,z4,z706,z6]),(0,[z8,z2,z4,z5,z346,z41])],[(0,[z8,z2,z547,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z314]),(0,[z8,z2,z4,z37,z96,z41]),(0,[z8,z2,z3,z4,z834,z43])],[(0,[z8,z71,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z835,z6])],[(0,[z836,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z37,z6,z644])],[(0,[z8,z2,z3,z4,z5,z837]),(0,[z8,z838,z3,z4,z5,z6]),(0,[z8,z188,z3,z331,z5,z6]),(0,[z8,z2,z3,z4,z481,z6]),(0,[z8,z2,z3,z4,z5,z839]),(0,[z8,z840,z3,z4,z5,z41])],[(0,[z8,z841,z3,z4,z5,z6]),(0,[z8,z2,z3,z390,z5,z41]),(0,[z8,z2,z3,z79,z31,z6]),(0,[z8,z2,z4,z481,z37,z6]),(0,[z8,z2,z3,z128,z52,z6]),(0,[z8,z265,z2,z4,z37,z6]),(0,[z842,z8,z2,z4,z5,z6]),(0,[z8,z40,z3,z4,z31,z35]),(0,[z8,z2,z3,z4,z394,z41])],[(1,[z8,z2,z843,z4,z5]),(0,[z8,z2,z3,z844,z5,z6]),(0,[z845,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z128,z37,z6]),(0,[z8,z2,z334,z4,z5,z6])],[(0,[z27,z14,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z846]),(0,[z8,z2,z3,z384,z5,z66]),(0,[z8,z2,z3,z847,z5,z6]),(0,[z8,z2,z82,z44,z5,z41]),(0,[z8,z309,z3,z4,z31,z6]),(0,[z8,z2,z446,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z418]),(0,[z8,z2,z3,z296,z38,z6])],[(0,[z8,z2,z3,z397,z5,z41]),(0,[z8,z2,z3,z848,z5,z6]),(0,[z144,z2,z3,z4,z481,z6]),(0,[z8,z2,z3,z4,z849,z6]),(0,[z8,z2,z4,z850,z5,z6]),(0,[z132,z309,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z851,z6]),(0,[z8,z2,z4,z5,z244,z41])],[(0,[z59,z14,z3,z4,z5,z6]),(0,[z8,z2,z122,z3,z4,z31]),(0,[z8,z2,z3,z852,z4,z6]),(0,[z8,z9,z3,z4,z37,z6]),(0,[z8,z2,z10,z4,z37,z6]),(0,[z49,z8,z2,z4,z37,z6]),(0,[z8,z673,z3,z45,z5,z6]),(0,[z8,z2,z3,z4,z5,z853]),(0,[z8,z2,z334,z143,z4,z6])],[(0,[z25,z8,z2,z3,z82,z6]),(0,[z8,z2,z3,z4,z854,z6]),(0,[z8,z2,z3,z225,z5,z6]),(0,[z312,z2,z4,z5,z6,z41]),(0,[z8,z309,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z343,z41])]],
   [[(0,[z674,z14,z3,z4,z5,z6]),(0,[z8,z2,z4,z855,z5,z6]),(0,[z8,z2,z3,z4,z856,z6]),(0,[z8,z2,z857,z4,z5,z6]),(0,[z8,z2,z3,z4,z31,z169]),(0,[z8,z2,z235,z4,z5,z43])],[(0,[z8,z2,z3,z4,z5,z858]),(0,[z8,z859,z3,z4,z5,z6]),(0,[z533,z2,z3,z4,z76,z6]),(0,[z8,z2,z67,z331,z5,z6]),(0,[z8,z2,z3,z860,z4,z169])],[(0,[z8,z2,z3,z861,z4,z5]),(0,[z148,z2,z3,z29,z37,z6]),(0,[z8,z2,z10,z4,z862,z6]),(0,[z8,z2,z3,z4,z863,z6]),(0,[z8,z864,z3,z4,z31,z6])],[(0,[z8,z2,z651,z4,z37,z6]),(0,[z8,z2,z3,z4,z37,z115]),(0,[z8,z2,z3,z4,z37,z222]),(0,[z307,z2,z3,z4,z212,z6]),(0,[z8,z2,z4,z37,z6,z649])],[(0,[z8,z2,z865,z4,z5,z6]),(0,[z422,z8,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z227,z6]),(0,[z8,z2,z3,z866,z5,z6]),(0,[z8,z676,z2,z4,z5,z41]),(0,[z867,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z868]),(0,[z100,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z417,z43])],[(0,[z8,z2,z3,z365,z5,z6]),(0,[z8,z545,z177,z4,z5,z6]),(0,[z8,z869,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z870]),(0,[z249,z40,z3,z4,z5,z6]),(0,[z100,z2,z77,z4,z5,z6])],[(0,[z49,z144,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z871,z6]),(0,[z8,z872,z3,z4,z5,z6]),(0,[z8,z2,z4,z705,z37,z6])],[(0,[z292,z84,z3,z4,z5,z6]),(0,[z8,z2,z10,z331,z5,z6]),(0,[z8,z873,z3,z4,z5,z6]),(0,[z8,z639,z2,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z874]),(0,[z8,z875,z3,z4,z5,z6])],[(0,[z8,z2,z515,z4,z5,z41]),(0,[z8,z545,z24,z4,z5,z6]),(0,[z8,z2,z3,z4,z876,z6]),(0,[z8,z2,z3,z4,z5,z739]),(0,[z8,z2,z3,z4,z5,z877]),(0,[z132,z2,z3,z4,z327,z6]),(0,[z8,z2,z4,z93,z37,z41]),(0,[z8,z2,z119,z4,z5,z511])],[(0,[z7,z2,z3,z4,z37,z96]),(0,[z8,z2,z316,z3,z4,z109])],[(0,[z8,z2,z3,z751,z4,z6]),(0,[z98,z8,z90,z4,z5,z161]),(0,[z8,z2,z3,z4,z327,z43]),(0,[z8,z2,z3,z878,z31,z6]),(0,[z8,z2,z3,z4,z178,z313]),(0,[z8,z2,z4,z36,z93,z5])],[(1,[z8,z2,z4,z187,z41]),(0,[z8,z117,z2,z4,z5,z41]),(0,[z8,z2,z373,z4,z5,z41]),(0,[z133,z8,z2,z4,z31,z41]),(0,[z8,z2,z3,z4,z294,z41]),(0,[z8,z879,z3,z4,z5,z6])],[(0,[z249,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z880]),(0,[z8,z351,z3,z4,z37,z6]),(0,[z19,z8,z2,z881,z5,z6]),(0,[z8,z2,z21,z4,z37,z41]),(0,[z595,z8,z3,z4,z5,z252])],[(0,[z8,z71,z3,z4,z5,z301]),(0,[z8,z2,z3,z4,z882,z5]),(0,[z8,z2,z86,z4,z272,z41]),(0,[z98,z249,z3,z4,z5,z161]),(0,[z19,z8,z2,z4,z327,z41]),(0,[z8,z2,z3,z4,z883,z6]),(0,[z884,z2,z3,z4,z5,z43])],[(0,[z8,z885,z3,z4,z5,z6]),(0,[z8,z2,z886,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z887]),(0,[z8,z85,z86,z4,z5,z18]),(0,[z8,z2,z3,z4,z888,z6]),(0,[z8,z2,z3,z4,z5,z889])],[(0,[z8,z2,z3,z4,z5,z890]),(0,[z8,z2,z891,z4,z5,z6]),(0,[z8,z309,z3,z17,z5,z6]),(0,[z8,z2,z4,z17,z37,z41])]],
   [[(0,[z8,z2,z3,z4,z892,z6]),(0,[z8,z2,z3,z4,z5,z893]),(0,[z8,z2,z3,z79,z5,z301]),(0,[z8,z544,z2,z4,z5,z41]),(0,[z8,z85,z2,z4,z37,z43]),(0,[z8,z2,z90,z4,z171,z6]),(0,[z8,z2,z3,z894,z4,z6])],[(0,[z8,z2,z4,z5,z895,z6]),(0,[z8,z362,z3,z82,z5,z6]),(0,[z8,z2,z4,z37,z68,z6])],[(0,[z8,z2,z3,z441,z5,z124]),(0,[z8,z2,z4,z37,z6,z618]),(0,[z8,z2,z24,z4,z5,z418]),(0,[z7,z2,z3,z331,z5,z96]),(0,[z8,z85,z896,z4,z5,z6]),(0,[z8,z40,z3,z4,z5,z455]),(0,[z8,z2,z3,z897,z37,z6]),(0,[z146,z2,z3,z4,z5,z244])],[(0,[z8,z2,z898,z4,z5,z6])],[(0,[z8,z2,z3,z4,z137,z6]),(0,[z8,z2,z3,z4,z899,z6]),(0,[z8,z312,z2,z4,z5,z41]),(0,[z8,z2,z4,z5,z26,z41]),(0,[z8,z900,z3,z4,z37,z6]),(0,[z33,z8,z2,z3,z696,z6])],[(0,[z8,z2,z607,z4,z5,z573]),(0,[z8,z901,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z902,z6]),(0,[z8,z2,z3,z903,z5,z6]),(0,[z8,z2,z3,z520,z5,z43]),(0,[z8,z74,z2,z4,z31,z41])],[(0,[z8,z2,z3,z4,z31,z6]),(0,[z8,z2,z382,z4,z5,z41]),(0,[z8,z2,z575,z4,z37,z6]),(0,[z8,z263,z3,z45,z31,z6]),(0,[z8,z2,z3,z45,z193,z6]),(0,[z8,z309,z3,z4,z5,z183])],[(0,[z8,z2,z3,z904,z5,z6]),(0,[z132,z2,z3,z4,z5,z6]),(0,[z8,z2,z905,z4,z5,z6]),(0,[z8,z896,z15,z4,z5,z6]),(0,[z8,z2,z3,z860,z4,z6])],[(0,[z8,z2,z3,z4,z906,z6]),(0,[z8,z2,z907,z4,z5,z6]),(1,[z8,z2,z4,z793,z6]),(0,[z8,z88,z3,z4,z264,z89])],[(0,[z8,z2,z3,z365,z22,z6]),(0,[z8,z2,z3,z411,z5,z6]),(0,[z113,z2,z3,z4,z58,z301]),(0,[z8,z9,z3,z4,z243,z6]),(0,[z8,z2,z67,z4,z5,z96]),(0,[z7,z8,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z908,z6]),(0,[z8,z85,z2,z4,z272,z6]),(0,[z8,z263,z3,z45,z5,z43]),(0,[z8,z534,z3,z82,z5,z6]),(0,[z8,z2,z203,z4,z37,z6]),(0,[z302,z8,z2,z3,z107,z6]),(0,[z8,z2,z909,z4,z5,z6])],[(0,[z910,z2,z3,z4,z5,z6]),(0,[z8,z2,z82,z4,z37,z41]),(0,[z8,z2,z4,z37,z150,z6]),(0,[z8,z2,z911,z3,z4,z6])],[(0,[z8,z2,z3,z441,z5,z41]),(0,[z912,z2,z3,z4,z5,z6]),(0,[z8,z2,z297,z4,z5,z41])],[(0,[z8,z2,z607,z4,z5,z43]),(0,[z8,z2,z3,z4,z913,z6]),(0,[z8,z2,z77,z4,z37,z6]),(0,[z8,z40,z3,z4,z5,z779]),(0,[z8,z2,z309,z4,z5,z41]),(0,[z19,z8,z2,z4,z5,z41]),(0,[z546,z2,z3,z51,z5,z6])],[(0,[z174,z8,z34,z3,z4,z5]),(0,[z8,z914,z3,z4,z5,z6]),(0,[z8,z2,z446,z4,z6,z199]),(0,[z8,z2,z3,z4,z109,z915])],[(0,[z174,z8,z40,z3,z4,z5]),(0,[z8,z2,z3,z4,z149,z41]),(0,[z8,z2,z3,z916,z5,z6]),(0,[z8,z2,z3,z4,z917,z6])],[(0,[z8,z2,z3,z4,z5,z281]),(0,[z8,z2,z267,z4,z37,z6]),(0,[z918,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z37,z47])]],
   [[(0,[z8,z2,z322,z4,z5,z573]),(0,[z8,z2,z3,z4,z919,z6]),(0,[z8,z2,z114,z4,z5,z43]),(0,[z8,z2,z86,z4,z192,z41]),(0,[z8,z271,z3,z4,z52,z6]),(0,[z8,z2,z4,z37,z69,z41])],[(0,[z615,z84,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z327,z183]),(0,[z8,z920,z3,z4,z5,z6]),(0,[z8,z271,z3,z4,z37,z6]),(0,[z8,z2,z4,z614,z5,z43])],[(0,[z8,z2,z4,z220,z37,z6]),(0,[z8,z2,z3,z4,z226,z314]),(1,[z2,z3,z390,z58,z6]),(0,[z8,z2,z3,z4,z921,z6]),(0,[z8,z2,z922,z3,z4,z6]),(0,[z8,z2,z446,z4,z5,z78])],[(0,[z8,z2,z640,z4,z37,z6]),(0,[z8,z2,z3,z4,z232,z314]),(0,[z8,z923,z3,z4,z5,z6]),(0,[z8,z924,z3,z4,z5,z6]),(0,[z49,z8,z15,z50,z5,z6]),(0,[z49,z8,z15,z4,z31,z6]),(0,[z8,z2,z3,z4,z5,z925])],[(0,[z8,z2,z3,z4,z5,z926]),(0,[z8,z2,z3,z4,z37,z276]),(0,[z8,z2,z3,z331,z5,z41]),(0,[z8,z2,z3,z4,z5,z927]),(0,[z98,z8,z77,z4,z5,z161]),(0,[z8,z2,z3,z4,z37,z928]),(0,[z8,z2,z3,z4,z5,z929])],[(0,[z144,z3,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z930,z6]),(0,[z8,z2,z3,z4,z5,z931]),(0,[z8,z433,z3,z45,z5,z6]),(0,[z8,z42,z3,z4,z52,z6]),(0,[z8,z2,z3,z4,z5,z932])],[(0,[z1,z8,z2,z4,z37,z41]),(0,[z8,z279,z3,z4,z37,z6]),(0,[z49,z8,z15,z4,z5,z43])],[(0,[z8,z2,z322,z4,z5,z43]),(0,[z168,z2,z24,z4,z5,z6]),(0,[z113,z8,z2,z446,z4,z6]),(0,[z8,z2,z67,z4,z227,z6]),(0,[z8,z2,z3,z4,z5,z933])],[(0,[z8,z2,z934,z4,z5,z6])],[(0,[z8,z2,z607,z4,z935,z6]),(0,[z8,z2,z936,z4,z5,z6]),(0,[z0,z84,z3,z4,z37,z6]),(0,[z8,z84,z2,z4,z37,z41]),(0,[z8,z2,z413,z4,z5,z41]),(0,[z8,z2,z3,z4,z937,z6]),(0,[z8,z2,z4,z31,z415,z6]),(0,[z8,z2,z3,z4,z31,z18]),(0,[z8,z2,z3,z4,z171,z41]),(0,[z8,z2,z3,z4,z938,z6])],[(0,[z8,z2,z3,z939,z5,z6]),(0,[z8,z2,z77,z4,z171,z6]),(0,[z19,z8,z2,z17,z37,z6]),(0,[z8,z2,z4,z104,z37,z6]),(0,[z8,z534,z3,z4,z5,z41])],[(0,[z290,z2,z24,z4,z5,z6]),(0,[z8,z2,z3,z4,z940,z6]),(0,[z8,z2,z3,z4,z941,z6]),(0,[z8,z2,z3,z75,z4,z915])],[(0,[z8,z2,z328,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z301]),(0,[z8,z2,z90,z225,z5,z6])],[(0,[z8,z2,z86,z4,z5,z337]),(0,[z25,z8,z2,z3,z4,z43]),(0,[z8,z2,z3,z4,z942,z6]),(0,[z8,z2,z3,z4,z5,z943]),(0,[z8,z450,z3,z4,z89,z6]),(0,[z312,z2,z3,z44,z5,z6]),(0,[z8,z2,z95,z4,z5,z43]),(0,[z8,z2,z3,z4,z5,z944])],[(0,[z8,z2,z3,z4,z5,z476]),(0,[z8,z2,z4,z237,z37,z6]),(0,[z8,z2,z3,z4,z264,z357]),(0,[z8,z2,z3,z520,z5,z199])],[(0,[z8,z545,z3,z4,z5,z124]),(0,[z8,z2,z3,z945,z5,z6]),(0,[z8,z2,z3,z4,z5,z946]),(0,[z8,z2,z4,z947,z443,z5]),(0,[z8,z2,z3,z4,z948,z6]),(0,[z8,z2,z333,z4,z37,z41]),(0,[z949,z2,z3,z4,z31,z6]),(0,[z546,z2,z3,z4,z5,z78])]],
   [[(0,[z8,z2,z3,z4,z5,z183]),(0,[z8,z2,z3,z4,z20,z41]),(0,[z8,z950,z3,z4,z31,z6]),(0,[z8,z2,z4,z109,z5,z150])],[(0,[z8,z2,z3,z336,z5,z432]),(0,[z8,z2,z446,z82,z5,z6]),(0,[z803,z2,z3,z4,z5,z41])],[(0,[z8,z2,z607,z4,z5,z951]),(0,[z8,z2,z3,z4,z221,z432])],[(0,[z8,z2,z952,z4,z5,z6]),(0,[z8,z2,z3,z51,z4,z287]),(0,[z8,z129,z3,z4,z5,z43]),(0,[z8,z2,z316,z4,z93,z6])],[(0,[z8,z953,z3,z4,z5,z6]),(0,[z8,z188,z3,z411,z5,z6]),(0,[z8,z2,z954,z4,z5,z6]),(0,[z8,z955,z3,z4,z5,z6])],[(0,[z8,z545,z3,z4,z5,z6]),(0,[z8,z2,z956,z4,z5,z6]),(0,[z489,z8,z2,z4,z37,z6]),(0,[z8,z957,z2,z3,z5,z43]),(0,[z8,z2,z3,z51,z958,z6]),(0,[z8,z2,z75,z4,z93,z6])],[(0,[z8,z34,z3,z577,z5,z6]),(0,[z8,z2,z3,z4,z959,z5]),(0,[z8,z960,z3,z4,z37,z6])],[(0,[z961,z2,z3,z4,z5,z6]),(0,[z8,z2,z505,z4,z5,z41])],[(0,[z174,z8,z2,z3,z4,z5]),(0,[z8,z2,z962,z4,z5,z6]),(0,[z2,z3,z4,z5,z708,z6]),(0,[z8,z2,z3,z356,z4,z109]),(0,[z8,z680,z3,z45,z5,z6]),(0,[z8,z616,z3,z4,z5,z6]),(0,[z249,z2,z3,z4,z109,z5]),(0,[z8,z2,z64,z4,z963,z6]),(0,[z8,z2,z964,z4,z5,z6])],[(0,[z8,z2,z3,z4,z31,z66]),(0,[z8,z2,z156,z4,z5,z804]),(0,[z25,z2,z3,z4,z58,z6]),(0,[z8,z2,z67,z4,z31,z6]),(0,[z8,z2,z3,z4,z5,z965]),(0,[z249,z2,z90,z4,z5,z6]),(0,[z8,z2,z966,z4,z5,z6]),(0,[z8,z2,z3,z143,z4,z109])],[(0,[z142,z2,z3,z4,z5,z6]),(0,[z168,z2,z967,z4,z5,z6]),(0,[z8,z2,z3,z4,z187,z281]),(0,[z8,z2,z3,z4,z5,z968]),(0,[z33,z8,z616,z3,z202,z6]),(0,[z8,z2,z3,z969,z5,z6])],[(0,[z168,z2,z24,z4,z22,z6]),(0,[z8,z2,z4,z443,z5,z6]),(0,[z19,z8,z309,z17,z5,z6]),(0,[z8,z2,z4,z139,z37,z41])],[(0,[z8,z14,z3,z4,z5,z66]),(0,[z8,z2,z547,z4,z5,z41]),(0,[z8,z2,z67,z411,z5,z6]),(0,[z249,z34,z3,z4,z5,z6]),(0,[z100,z2,z3,z4,z357,z6]),(0,[z8,z2,z3,z4,z31,z78])],[(0,[z1,z2,z246,z4,z5,z6]),(0,[z8,z71,z3,z4,z5,z43]),(0,[z663,z8,z2,z4,z37,z6]),(1,[z8,z2,z4,z272,z41]),(0,[z8,z2,z381,z4,z37,z6])],[(0,[z8,z2,z3,z4,z970,z5]),(0,[z213,z8,z2,z4,z5,z41]),(0,[z8,z85,z86,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z971]),(0,[z8,z2,z3,z4,z264,z199])],[(0,[z8,z2,z322,z4,z972,z6]),(0,[z8,z2,z3,z4,z5,z973]),(0,[z8,z2,z3,z4,z481,z41]),(0,[z8,z2,z974,z4,z5,z6]),(0,[z8,z2,z3,z4,z975,z6])]],
   [[(0,[z174,z2,z3,z4,z5,z96]),(0,[z8,z2,z3,z79,z5,z43]),(0,[z8,z2,z4,z5,z150,z96]),(0,[z8,z616,z152,z4,z5,z6])],[(0,[z8,z976,z3,z4,z5,z6]),(0,[z8,z2,z177,z4,z5,z476]),(1,[z2,z3,z4,z708,z6]),(0,[z425,z8,z2,z4,z5,z41]),(0,[z8,z2,z3,z4,z977,z6]),(0,[z8,z81,z3,z4,z5,z6]),(0,[z8,z3,z800,z45,z5,z6]),(0,[z496,z2,z3,z4,z189,z6]),(0,[z8,z2,z3,z75,z4,z468]),(0,[z8,z2,z334,z4,z5,z41])],[(0,[z27,z14,z3,z4,z5,z41]),(0,[z8,z2,z3,z365,z5,z124]),(0,[z8,z2,z3,z4,z226,z6]),(0,[z8,z2,z3,z4,z978,z6]),(0,[z8,z2,z446,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z979])],[(0,[z290,z8,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z980,z6]),(0,[z8,z370,z3,z4,z401,z6]),(0,[z8,z2,z3,z4,z232,z6]),(0,[z8,z2,z90,z4,z31,z6])],[(0,[z8,z2,z3,z981,z5,z6]),(0,[z8,z2,z24,z4,z5,z476]),(0,[z8,z982,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z983]),(0,[z8,z2,z3,z4,z76,z115]),(0,[z8,z2,z3,z336,z37,z6]),(0,[z49,z8,z2,z4,z37,z41]),(0,[z8,z2,z3,z984,z5,z6])],[(0,[z8,z2,z3,z4,z220,z6]),(0,[z8,z2,z3,z4,z37,z337]),(0,[z8,z271,z3,z45,z5,z6]),(0,[z8,z2,z3,z225,z5,z41]),(0,[z8,z2,z12,z4,z37,z6]),(0,[z8,z2,z446,z4,z57,z6])],[(0,[z8,z2,z3,z4,z985,z6]),(0,[z8,z986,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z987,z6]),(0,[z8,z2,z77,z225,z5,z6]),(0,[z8,z2,z3,z4,z5,z988]),(0,[z8,z451,z2,z4,z5,z41])],[(0,[z8,z2,z989,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z990]),(0,[z8,z2,z3,z4,z991,z6])],[(0,[z8,z2,z992,z4,z5,z6]),(0,[z8,z3,z4,z5,z779,z161]),(0,[z155,z2,z446,z4,z5,z6]),(0,[z8,z271,z446,z4,z5,z6]),(0,[z8,z993,z3,z4,z5,z6])],[(0,[z8,z2,z3,z994,z5,z6]),(0,[z8,z70,z3,z4,z52,z6]),(0,[z8,z545,z3,z4,z22,z6]),(0,[z113,z2,z3,z4,z58,z43]),(0,[z133,z144,z2,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z240]),(0,[z8,z363,z2,z4,z5,z41]),(0,[z8,z34,z3,z82,z5,z379]),(0,[z98,z100,z3,z4,z5,z161]),(0,[z312,z2,z64,z4,z5,z6]),(0,[z8,z2,z3,z4,z995,z6]),(0,[z8,z2,z4,z93,z5,z43]),(0,[z8,z2,z334,z4,z996,z6])],[(0,[z8,z2,z3,z4,z28,z573]),(0,[z113,z546,z2,z3,z4,z6]),(0,[z8,z9,z3,z331,z5,z6]),(0,[z8,z2,z3,z4,z526,z199]),(1,[z8,z3,z800,z5,z6]),(0,[z8,z2,z3,z4,z5,z997])],[(0,[z8,z2,z3,z365,z5,z41]),(0,[z8,z2,z3,z4,z5,z998]),(0,[z7,z8,z2,z77,z4,z5]),(0,[z626,z8,z2,z17,z5,z6]),(0,[z8,z2,z588,z4,z5,z41]),(0,[z312,z2,z3,z4,z37,z6])],[(0,[z8,z2,z3,z4,z999,z6]),(0,[z546,z2,z3,z4,z5,z6])],[(0,[z8,z2,z156,z4,z856,z6]),(0,[z8,z351,z3,z4,z76,z6]),(0,[z8,z498,z3,z4,z5,z35]),(0,[z8,z2,z1000,z3,z4,z5]),(0,[z8,z2,z4,z37,z41,z41])],[(0,[z1,z2,z177,z4,z5,z41])],[(1,[z8,z2,z4,z5,z818]),(0,[z8,z2,z119,z4,z31,z6]),(0,[z8,z2,z1001,z4,z5,z6])]],
   [[(0,[z25,z62,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z58,z115]),(0,[z8,z2,z210,z4,z5,z41]),(0,[z8,z2,z4,z150,z394,z6])],[(0,[z8,z2,z3,z4,z28,z43]),(0,[z8,z2,z1002,z3,z4,z5]),(0,[z8,z2,z3,z4,z5,z1003]),(0,[z8,z2,z3,z4,z5,z1004])],[(0,[z249,z2,z3,z4,z5,z41]),(0,[z8,z2,z4,z5,z1005,z41]),(0,[z8,z2,z152,z4,z5,z874])],[(0,[z8,z2,z3,z4,z31,z124]),(0,[z7,z2,z3,z4,z5,z244]),(0,[z249,z2,z77,z4,z5,z6])],[(0,[z8,z358,z3,z4,z37,z6]),(0,[z8,z188,z3,z4,z5,z96]),(0,[z546,z2,z152,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1006])],[(0,[z8,z2,z3,z4,z5,z573]),(0,[z2,z14,z607,z4,z5,z6]),(0,[z626,z8,z15,z4,z5,z6])],[(0,[z8,z2,z1007,z4,z5,z6]),(0,[z62,z2,z3,z4,z708,z6]),(0,[z49,z8,z15,z4,z5,z240]),(0,[z8,z34,z3,z4,z171,z6])],[(0,[z8,z2,z3,z4,z1008,z6]),(0,[z8,z2,z3,z4,z5,z1009]),(0,[z8,z2,z16,z44,z5,z41]),(0,[z8,z2,z1010,z4,z5,z6])],[(0,[z8,z2,z177,z4,z37,z337]),(0,[z8,z2,z3,z4,z5,z1011])],[(0,[z8,z2,z3,z4,z1012,z6]),(0,[z8,z2,z196,z4,z37,z6]),(0,[z8,z351,z3,z4,z58,z6]),(0,[z8,z2,z3,z50,z5,z6]),(0,[z8,z616,z3,z4,z6,z199])],[(0,[z8,z2,z3,z4,z137,z41]),(0,[z103,z2,z24,z4,z5,z6]),(0,[z23,z2,z3,z4,z226,z6]),(0,[z8,z2,z3,z1013,z5,z6]),(0,[z8,z2,z3,z4,z947,z5]),(0,[z546,z2,z3,z5,z202,z6])],[(0,[z174,z8,z2,z843,z4,z5]),(0,[z8,z2,z177,z4,z220,z41]),(0,[z8,z85,z86,z4,z192,z6]),(0,[z141,z8,z2,z4,z5,z41]),(0,[z98,z8,z3,z4,z357,z161]),(0,[z8,z2,z4,z5,z37,z420]),(0,[z8,z74,z2,z4,z5,z1014]),(0,[z103,z2,z3,z4,z5,z618]),(0,[z33,z8,z2,z3,z202,z6])],[(0,[z8,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z5,z1015]),(0,[z8,z2,z14,z4,z37,z41]),(0,[z1016,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z443,z6,z199]),(0,[z8,z2,z90,z4,z948,z6]),(0,[z8,z1017,z3,z4,z5,z6])],[(0,[z174,z8,z2,z3,z981,z5]),(0,[z144,z2,z3,z4,z31,z6]),(0,[z144,z2,z3,z50,z5,z6]),(0,[z132,z2,z3,z4,z5,z41]),(0,[z8,z1018,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1019,z6])],[(0,[z8,z2,z3,z4,z5,z1020]),(0,[z8,z370,z3,z4,z37,z6]),(0,[z8,z34,z3,z800,z5,z6]),(0,[z8,z616,z3,z4,z5,z78])],[(0,[z8,z2,z44,z29,z5,z41]),(0,[z8,z2,z3,z411,z5,z41]),(0,[z458,z2,z3,z4,z5,z96]),(0,[z1021,z8,z2,z4,z5,z6]),(0,[z8,z2,z46,z4,z37,z6]),(0,[z8,z2,z3,z143,z4,z43]),(0,[z33,z155,z2,z3,z202,z6])]],
   [[(0,[z8,z2,z3,z4,z1022,z6]),(0,[z144,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z5,z1023]),(0,[z8,z2,z911,z3,z4,z41]),(0,[z8,z2,z3,z153,z5,z165])],[(0,[z8,z2,z4,z29,z37,z41]),(0,[z8,z2,z3,z4,z37,z287]),(0,[z8,z2,z3,z4,z1024,z6]),(0,[z8,z2,z152,z4,z31,z6])],[(0,[z8,z2,z3,z384,z5,z41]),(0,[z8,z2,z3,z4,z1025,z6]),(0,[z8,z188,z3,z4,z227,z6]),(0,[z155,z2,z3,z4,z31,z6]),(0,[z8,z2,z4,z1026,z5,z6]),(0,[z8,z2,z4,z93,z5,z199])],[(0,[z8,z2,z156,z4,z31,z6]),(0,[z8,z2,z3,z4,z1027,z6]),(0,[z1028,z2,z3,z4,z5,z6]),(0,[z8,z2,z216,z4,z37,z6]),(0,[z8,z2,z3,z37,z1029,z6]),(0,[z8,z2,z4,z5,z150,z43]),(0,[z8,z2,z3,z4,z5,z61])],[(0,[z0,z2,z24,z4,z37,z6]),(0,[z8,z2,z3,z4,z1030,z6]),(0,[z168,z2,z24,z4,z5,z124]),(0,[z8,z2,z4,z5,z721,z41]),(0,[z8,z2,z152,z4,z5,z43])],[(0,[z8,z2,z3,z1031,z5,z6]),(0,[z174,z8,z2,z3,z4,z37]),(0,[z8,z2,z3,z4,z5,z1032]),(0,[z8,z102,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z958,z6]),(0,[z8,z1033,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z797]),(0,[z8,z2,z3,z4,z810,z6]),(0,[z8,z2,z156,z4,z5,z43]),(0,[z8,z3,z4,z193,z52,z6]),(0,[z170,z8,z2,z4,z5,z1034]),(0,[z8,z2,z409,z4,z5,z41]),(0,[z8,z2,z3,z143,z4,z61]),(0,[z8,z2,z1035,z4,z5,z6])],[(0,[z8,z1036,z3,z4,z5,z6]),(0,[z8,z2,z547,z4,z5,z115]),(0,[z8,z2,z86,z4,z5,z432]),(0,[z8,z2,z482,z4,z37,z6]),(0,[z8,z2,z4,z410,z37,z41])],[(0,[z8,z2,z1037,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z190]),(0,[z8,z2,z1038,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1039]),(0,[z8,z2,z3,z336,z481,z6]),(0,[z8,z2,z3,z4,z360,z6])],[(0,[z8,z2,z3,z4,z935,z6]),(0,[z554,z14,z3,z4,z5,z6]),(0,[z8,z477,z3,z45,z5,z6]),(0,[z8,z2,z3,z326,z37,z6]),(0,[z8,z2,z3,z1040,z5,z6]),(0,[z8,z309,z3,z4,z327,z6]),(0,[z8,z317,z2,z4,z5,z41]),(0,[z8,z2,z3,z296,z57,z6]),(0,[z8,z2,z3,z4,z1041,z6])],[(0,[z8,z2,z3,z4,z1042,z5]),(0,[z8,z2,z3,z1043,z37,z6]),(0,[z8,z2,z4,z343,z37,z6]),(0,[z8,z1044,z3,z4,z31,z6]),(0,[z8,z2,z1045,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1046,z6]),(0,[z1047,z2,z3,z4,z5,z6]),(0,[z1048,z2,z3,z4,z5,z6]),(0,[z8,z2,z152,z4,z5,z61])],[(1,[z2,z3,z1049,z5,z6]),(0,[z8,z2,z4,z5,z415,z41]),(0,[z8,z2,z4,z92,z37,z41]),(0,[z8,z2,z3,z4,z539,z43]),(0,[z8,z2,z3,z1050,z5,z43]),(0,[z155,z2,z3,z4,z5,z61])],[(0,[z168,z2,z24,z4,z5,z41]),(0,[z2,z24,z4,z29,z5,z41]),(0,[z1051,z8,z2,z3,z5,z6]),(0,[z49,z8,z2,z336,z37,z6]),(0,[z8,z2,z3,z4,z5,z1052]),(0,[z8,z2,z3,z4,z264,z37]),(0,[z8,z2,z3,z4,z89,z78]),(0,[z8,z266,z2,z4,z5,z41]),(0,[z546,z2,z3,z4,z6,z199])],[(0,[z8,z2,z3,z4,z5,z1053]),(0,[z8,z2,z3,z29,z226,z6]),(0,[z8,z551,z3,z4,z52,z6]),(0,[z8,z2,z3,z4,z1054,z6]),(0,[z8,z2,z419,z4,z5,z41])],[(0,[z8,z2,z177,z4,z31,z41]),(1,[z2,z156,z29,z5,z6]),(0,[z8,z2,z4,z5,z1055,z6]),(0,[z305,z2,z3,z16,z5,z6]),(0,[z8,z2,z3,z390,z76,z6]),(1,[z144,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z834,z6]),(0,[z1056,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1057,z6])]],
   [[(0,[z8,z84,z607,z4,z5,z6]),(0,[z8,z2,z3,z4,z1058,z6]),(0,[z2,z829,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1059,z6]),(0,[z8,z2,z3,z4,z22,z43]),(0,[z8,z2,z3,z1060,z5,z6]),(0,[z8,z351,z547,z4,z5,z6]),(0,[z8,z2,z114,z4,z5,z1061]),(0,[z8,z2,z10,z4,z227,z6]),(0,[z8,z2,z4,z264,z443,z5]),(0,[z8,z2,z152,z4,z360,z6])],[(0,[z1062,z8,z2,z4,z5,z6]),(0,[z8,z2,z3,z390,z37,z6]),(0,[z8,z2,z4,z37,z6,z127]),(0,[z8,z2,z4,z353,z37,z6]),(0,[z302,z8,z2,z3,z202,z6])],[(0,[z8,z2,z3,z4,z5,z951]),(0,[z8,z2,z3,z4,z1063,z6]),(0,[z8,z2,z24,z4,z31,z41]),(0,[z8,z2,z3,z4,z5,z314]),(0,[z8,z34,z3,z225,z5,z6]),(0,[z8,z2,z3,z1064,z31,z6]),(0,[z8,z2,z3,z572,z5,z69]),(0,[z8,z2,z1065,z4,z5,z6])],[(0,[z8,z2,z1066,z4,z5,z6]),(0,[z8,z85,z654,z4,z5,z6]),(0,[z8,z1067,z3,z4,z5,z6]),(0,[z8,z2,z15,z4,z31,z41]),(0,[z8,z2,z3,z4,z5,z1068]),(0,[z8,z2,z95,z4,z5,z1014])],[(0,[z8,z2,z3,z397,z37,z6]),(0,[z8,z2,z3,z4,z1069,z6]),(0,[z8,z2,z1070,z4,z5,z6]),(0,[z8,z188,z3,z4,z31,z6]),(0,[z8,z1071,z3,z4,z5,z6]),(0,[z8,z1072,z3,z4,z5,z6])],[(0,[z8,z2,z607,z4,z5,z66]),(0,[z2,z14,z3,z4,z5,z66]),(0,[z2,z156,z4,z29,z5,z6]),(0,[z8,z2,z4,z37,z6,z135]),(0,[z8,z2,z64,z44,z5,z41]),(0,[z1073,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z51,z57,z43])],[(0,[z8,z14,z15,z4,z5,z41]),(0,[z8,z2,z95,z4,z5,z18]),(0,[z8,z2,z3,z5,z169,z69]),(0,[z8,z2,z44,z4,z5,z41]),(0,[z30,z2,z3,z4,z434,z6]),(0,[z8,z342,z2,z3,z5,z83])],[(0,[z8,z2,z3,z4,z1074,z6]),(0,[z8,z2,z3,z441,z401,z6]),(0,[z8,z2,z3,z4,z187,z43]),(0,[z8,z2,z3,z4,z5,z1075]),(0,[z8,z188,z3,z4,z5,z43]),(0,[z8,z2,z3,z333,z4,z109])],[(0,[z8,z2,z3,z4,z1076,z6]),(0,[z23,z2,z3,z16,z31,z6]),(0,[z8,z544,z3,z45,z5,z6]),(0,[z8,z2,z1077,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1078]),(0,[z125,z2,z3,z4,z538,z6]),(0,[z8,z2,z3,z143,z4,z199])],[(0,[z391,z2,z3,z29,z5,z6]),(0,[z8,z2,z3,z4,z193,z43]),(0,[z8,z256,z3,z4,z52,z6]),(0,[z170,z8,z2,z4,z5,z41]),(0,[z136,z8,z2,z4,z5,z41]),(0,[z8,z2,z922,z4,z150,z6]),(0,[z8,z2,z3,z1079,z4,z6])],[(0,[z8,z2,z3,z1080,z5,z6]),(0,[z8,z71,z114,z4,z5,z6]),(0,[z8,z2,z86,z4,z5,z761]),(0,[z8,z2,z1081,z4,z5,z6]),(0,[z8,z2,z3,z4,z1082,z6])],[(0,[z8,z2,z3,z4,z5,z1083]),(0,[z8,z545,z3,z4,z5,z41]),(0,[z8,z2,z177,z4,z5,z190]),(0,[z23,z2,z3,z16,z5,z43]),(0,[z8,z2,z3,z390,z58,z6]),(0,[z7,z2,z3,z4,z227,z96]),(0,[z8,z2,z3,z4,z272,z476]),(0,[z100,z2,z3,z4,z37,z6]),(0,[z8,z2,z4,z37,z41,z145])],[(0,[z8,z2,z322,z4,z1084,z6]),(0,[z8,z2,z3,z4,z22,z190]),(0,[z99,z188,z3,z4,z5,z6]),(0,[z1021,z8,z2,z4,z193,z6]),(0,[z8,z2,z4,z37,z52,z41]),(0,[z8,z2,z4,z37,z6,z147]),(0,[z8,z2,z4,z5,z649,z41]),(0,[z8,z2,z4,z5,z150,z199])],[(0,[z8,z2,z114,z79,z5,z6]),(0,[z8,z2,z86,z4,z37,z41]),(0,[z8,z2,z1085,z4,z5,z6]),(0,[z8,z2,z3,z225,z357,z6]),(0,[z98,z8,z3,z4,z5,z321]),(0,[z8,z2,z3,z4,z417,z6]),(0,[z8,z2,z3,z4,z37,z162]),(0,[z8,z2,z4,z710,z37,z6]),(0,[z8,z2,z4,z37,z37,z41])],[(0,[z8,z2,z24,z4,z5,z190]),(0,[z8,z2,z3,z4,z5,z1086]),(0,[z8,z616,z3,z4,z5,z41])],[(0,[z62,z8,z2,z4,z37,z41]),(0,[z8,z2,z67,z4,z5,z43]),(0,[z8,z2,z3,z4,z37,z432]),(0,[z8,z2,z3,z4,z1087,z6]),(0,[z8,z2,z3,z128,z31,z6]),(0,[z8,z2,z77,z4,z5,z161])]],
   [[(0,[z8,z2,z322,z4,z5,z66]),(0,[z8,z2,z3,z4,z5,z1088]),(0,[z8,z2,z3,z4,z1089,z6]),(0,[z142,z2,z3,z4,z5,z41]),(0,[z8,z34,z3,z82,z149,z6]),(0,[z8,z2,z3,z4,z163,z199])],[(0,[z8,z2,z3,z4,z5,z715]),(0,[z8,z2,z156,z4,z5,z1075]),(0,[z25,z8,z2,z3,z4,z1090]),(0,[z99,z8,z2,z77,z4,z5]),(0,[z8,z2,z3,z4,z5,z1091]),(0,[z546,z2,z3,z82,z5,z6]),(0,[z8,z2,z4,z443,z5,z41]),(0,[z1092,z2,z3,z4,z5,z6]),(0,[z33,z8,z2,z3,z202,z78])],[(0,[z8,z2,z10,z4,z31,z6]),(1,[z8,z3,z4,z5,z779]),(0,[z19,z8,z2,z17,z20,z6]),(0,[z133,z8,z2,z4,z710,z6]),(0,[z8,z2,z1093,z4,z5,z6])],[(0,[z552,z8,z3,z4,z5,z161]),(0,[z464,z84,z3,z4,z5,z6]),(0,[z123,z2,z177,z4,z5,z6]),(0,[z25,z8,z2,z1094,z4,z6]),(0,[z8,z2,z3,z4,z264,z5]),(0,[z19,z8,z2,z17,z5,z26]),(0,[z595,z8,z2,z4,z37,z6])],[(0,[z2,z545,z24,z4,z5,z6]),(0,[z8,z2,z622,z4,z37,z6]),(0,[z8,z85,z86,z4,z5,z41]),(0,[z8,z2,z4,z37,z6,z41]),(0,[z8,z2,z4,z374,z37,z6]),(0,[z155,z616,z3,z4,z5,z6])],[(0,[z168,z8,z2,z4,z37,z41]),(0,[z8,z9,z3,z411,z5,z6]),(0,[z8,z2,z10,z411,z5,z6]),(0,[z8,z2,z10,z4,z5,z43]),(0,[z8,z2,z3,z4,z1095,z6]),(0,[z8,z42,z3,z4,z319,z6]),(0,[z8,z2,z3,z1096,z5,z6])],[(0,[z8,z2,z3,z878,z5,z6]),(0,[z148,z2,z3,z29,z31,z6]),(0,[z113,z2,z114,z4,z58,z6]),(0,[z33,z8,z2,z3,z390,z6]),(0,[z98,z8,z2,z3,z4,z227]),(0,[z8,z2,z3,z4,z1097,z6]),(0,[z8,z2,z3,z4,z1098,z6]),(0,[z8,z2,z3,z1099,z37,z6])],[(0,[z461,z2,z3,z29,z5,z6]),(0,[z8,z2,z3,z4,z31,z115]),(0,[z33,z8,z2,z3,z4,z115]),(0,[z8,z2,z4,z76,z37,z41]),(0,[z8,z2,z3,z4,z5,z1100]),(0,[z8,z81,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z31,z222]),(0,[z133,z8,z2,z4,z5,z41]),(0,[z8,z2,z3,z75,z4,z705])],[(0,[z8,z84,z85,z4,z37,z6]),(0,[z8,z2,z4,z5,z150,z181])],[(0,[z174,z99,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z232,z41]),(0,[z148,z2,z3,z29,z5,z43]),(0,[z8,z2,z1101,z4,z5,z6]),(0,[z8,z85,z2,z4,z37,z6]),(0,[z8,z88,z3,z4,z89,z43]),(0,[z8,z2,z90,z4,z5,z43]),(0,[z8,z2,z4,z528,z5,z41])],[(0,[z8,z2,z607,z4,z28,z6]),(0,[z8,z2,z3,z4,z5,z1102]),(0,[z8,z693,z3,z4,z89,z6]),(0,[z249,z2,z3,z4,z357,z6]),(0,[z8,z40,z2,z4,z37,z41]),(0,[z8,z2,z4,z38,z37,z6]),(0,[z8,z2,z3,z984,z5,z41])],[(0,[z8,z740,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z220,z41]),(0,[z8,z2,z4,z5,z281,z41]),(0,[z8,z2,z10,z4,z5,z281]),(0,[z8,z85,z86,z4,z272,z6]),(0,[z8,z2,z1103,z4,z5,z6]),(0,[z8,z2,z4,z37,z41,z175]),(0,[z8,z2,z3,z1104,z4,z5]),(0,[z8,z2,z3,z75,z4,z109])],[(0,[z27,z122,z14,z3,z4,z5]),(0,[z8,z2,z3,z16,z226,z6]),(0,[z33,z8,z351,z3,z4,z6]),(0,[z8,z2,z11,z4,z31,z6]),(0,[z8,z309,z95,z4,z5,z6]),(0,[z8,z2,z3,z4,z93,z199])],[(0,[z99,z2,z3,z4,z5,z565]),(0,[z8,z2,z267,z4,z232,z6]),(0,[z2,z188,z3,z4,z5,z96]),(0,[z8,z2,z3,z4,z227,z41]),(0,[z7,z2,z3,z4,z31,z96]),(0,[z8,z2,z3,z4,z5,z1105]),(0,[z8,z2,z3,z4,z193,z943]),(0,[z8,z2,z3,z128,z5,z927]),(0,[z8,z450,z3,z4,z158,z6]),(0,[z154,z8,z2,z3,z68,z6]),(0,[z8,z2,z4,z705,z5,z43])],[(0,[z8,z2,z3,z4,z192,z476]),(0,[z8,z2,z3,z4,z5,z1106]),(0,[z8,z2,z3,z520,z5,z6]),(0,[z8,z2,z90,z4,z1024,z6]),(0,[z8,z2,z4,z5,z644,z41])],[(0,[z8,z2,z156,z4,z226,z6]),(0,[z391,z8,z2,z3,z202,z6]),(0,[z8,z2,z535,z4,z5,z41]),(0,[z1107,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z84,z3,z4,z5,z66]),(0,[z8,z2,z3,z4,z1108,z6]),(0,[z8,z2,z177,z4,z417,z6]),(0,[z8,z2,z156,z4,z232,z6]),(0,[z8,z351,z3,z4,z31,z6]),(0,[z7,z2,z3,z411,z5,z96]),(0,[z144,z2,z3,z4,z5,z240]),(0,[z8,z2,z4,z5,z295,z41]),(0,[z8,z2,z3,z4,z1109,z6]),(0,[z8,z112,z3,z4,z5,z35]),(0,[z8,z2,z64,z4,z37,z6]),(0,[z8,z2,z3,z4,z1110,z6])],[(0,[z8,z2,z3,z1111,z5,z6]),(0,[z2,z177,z24,z4,z5,z41]),(0,[z8,z2,z3,z1112,z5,z6]),(0,[z8,z2,z1113,z4,z5,z6])],[(0,[z8,z1114,z2,z3,z4,z5]),(0,[z8,z2,z3,z441,z37,z6]),(0,[z8,z2,z3,z4,z1115,z6]),(0,[z99,z8,z2,z4,z37,z41]),(0,[z8,z263,z3,z45,z5,z6]),(0,[z8,z2,z1116,z4,z5,z6]),(0,[z8,z2,z297,z4,z37,z6]),(0,[z8,z2,z4,z173,z37,z41]),(0,[z8,z2,z4,z5,z539,z41]),(0,[z546,z2,z3,z4,z5,z41]),(0,[z1117,z2,z3,z4,z5,z43])],[(0,[z8,z2,z24,z4,z417,z6]),(0,[z8,z271,z3,z4,z89,z6])],[(0,[z8,z279,z3,z4,z232,z6]),(0,[z8,z2,z1118,z4,z5,z6]),(0,[z8,z2,z446,z75,z4,z6])],[(0,[z8,z2,z607,z4,z5,z6]),(0,[z8,z2,z322,z4,z28,z6]),(0,[z8,z129,z3,z29,z5,z6]),(0,[z1119,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z1120,z6]),(0,[z8,z1121,z3,z4,z5,z6]),(0,[z8,z2,z119,z4,z5,z43]),(0,[z546,z2,z3,z4,z57,z6])],[(0,[z8,z2,z3,z4,z5,z1122]),(0,[z8,z2,z3,z4,z1123,z6]),(0,[z8,z2,z3,z4,z1124,z6]),(0,[z8,z2,z3,z4,z1125,z6]),(0,[z8,z2,z3,z4,z360,z222]),(0,[z8,z2,z3,z51,z410,z6])],[(0,[z8,z85,z14,z4,z37,z6]),(0,[z315,z8,z2,z17,z5,z6]),(0,[z8,z2,z3,z4,z5,z1126]),(0,[z8,z2,z1127,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1128]),(0,[z8,z2,z4,z36,z5,z41]),(0,[z8,z2,z334,z4,z394,z6])],[(0,[z8,z2,z230,z4,z37,z6]),(0,[z8,z2,z4,z539,z6,z41]),(0,[z546,z271,z3,z4,z5,z6])],[(0,[z8,z2,z114,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1129]),(0,[z8,z2,z4,z31,z93,z6])],[(0,[z8,z71,z3,z79,z5,z6]),(0,[z8,z2,z45,z17,z37,z6]),(0,[z98,z8,z3,z4,z37,z161])],[(0,[z27,z14,z3,z397,z5,z6]),(0,[z8,z2,z3,z331,z37,z6])],[(1,[z8,z2,z751,z4,z6]),(0,[z8,z188,z3,z4,z5,z181]),(0,[z8,z2,z65,z4,z31,z6])],[(0,[z8,z2,z4,z5,z187,z41]),(0,[z8,z1130,z3,z4,z5,z6]),(0,[z98,z8,z2,z67,z4,z5]),(0,[z8,z2,z3,z4,z1131,z6]),(0,[z8,z2,z4,z37,z6,z209]),(0,[z133,z8,z2,z4,z5,z1005])],[(0,[z8,z2,z3,z29,z5,z314]),(0,[z8,z2,z751,z4,z29,z6]),(0,[z8,z2,z3,z783,z37,z6])],[(0,[z668,z2,z3,z4,z5,z181]),(0,[z49,z8,z15,z4,z5,z6]),(0,[z8,z2,z3,z50,z5,z41]),(0,[z8,z2,z3,z4,z31,z41]),(0,[z8,z2,z1132,z4,z5,z6])]],
   [[(0,[z8,z2,z322,z4,z5,z6]),(0,[z0,z633,z3,z4,z5,z6]),(0,[z103,z2,z24,z4,z5,z41]),(0,[z8,z2,z4,z414,z37,z6]),(0,[z8,z2,z4,z193,z793,z6]),(0,[z8,z3,z4,z784,z52,z6]),(0,[z8,z2,z77,z4,z31,z6]),(0,[z8,z2,z4,z963,z37,z6])],[(0,[z8,z2,z1133,z4,z5,z6]),(0,[z8,z370,z3,z441,z5,z6]),(0,[z8,z1134,z3,z4,z5,z6]),(0,[z2,z3,z29,z58,z202,z6]),(0,[z8,z2,z627,z4,z5,z41]),(0,[z8,z1135,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z37,z379]),(0,[z8,z2,z3,z4,z5,z1136]),(0,[z8,z534,z3,z4,z37,z6]),(0,[z33,z8,z2,z3,z202,z41]),(0,[z8,z1137,z3,z4,z5,z6])],[(0,[z692,z14,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1138]),(0,[z8,z2,z3,z4,z76,z287]),(0,[z33,z8,z2,z3,z274,z6]),(0,[z33,z8,z2,z3,z4,z287]),(0,[z8,z2,z3,z4,z5,z1139]),(0,[z8,z2,z3,z4,z5,z1014])],[(0,[z675,z2,z177,z4,z5,z6]),(0,[z8,z2,z267,z4,z31,z6]),(0,[z8,z2,z1140,z4,z5,z6]),(0,[z113,z71,z3,z4,z58,z6]),(0,[z49,z8,z85,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z1141]),(0,[z8,z2,z77,z4,z5,z43]),(0,[z312,z2,z3,z4,z20,z6]),(0,[z8,z2,z3,z4,z31,z47]),(0,[z302,z8,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z31,z1142]),(0,[z8,z1018,z3,z4,z5,z41])],[(0,[z8,z2,z67,z4,z5,z181]),(0,[z8,z2,z524,z4,z5,z41]),(0,[z8,z439,z3,z4,z52,z6]),(0,[z170,z8,z88,z4,z89,z6]),(0,[z312,z2,z3,z4,z5,z26]),(0,[z1143,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1144])],[(0,[z148,z25,z2,z3,z29,z6]),(0,[z8,z2,z3,z4,z5,z18]),(0,[z8,z2,z4,z5,z818,z6]),(0,[z8,z2,z46,z4,z37,z41]),(0,[z8,z271,z3,z4,z31,z6])],[(0,[z14,z3,z607,z4,z5,z6]),(0,[z8,z2,z3,z4,z1145,z6]),(0,[z8,z2,z3,z4,z1146,z6]),(0,[z8,z2,z267,z4,z5,z43]),(0,[z8,z351,z3,z4,z5,z301]),(0,[z113,z2,z3,z79,z58,z6]),(0,[z8,z2,z3,z4,z5,z1147]),(0,[z8,z2,z4,z109,z37,z41])],[(0,[z8,z2,z3,z4,z5,z1148]),(0,[z8,z2,z3,z365,z401,z6]),(0,[z674,z8,z2,z4,z37,z6]),(0,[z8,z1149,z3,z4,z5,z6]),(0,[z438,z8,z2,z3,z202,z6]),(0,[z8,z85,z4,z92,z37,z6])],[(0,[z8,z2,z3,z4,z1150,z6]),(0,[z8,z2,z3,z4,z31,z276]),(0,[z667,z2,z3,z16,z5,z6]),(0,[z98,z8,z2,z3,z4,z394]),(0,[z8,z2,z556,z4,z5,z41]),(0,[z155,z2,z3,z4,z5,z43]),(0,[z8,z271,z3,z4,z5,z43])],[(0,[z142,z2,z3,z336,z5,z6]),(0,[z8,z2,z3,z4,z272,z43]),(0,[z98,z8,z3,z4,z5,z118]),(0,[z8,z2,z46,z4,z37,z47]),(0,[z133,z8,z2,z4,z31,z418])],[(0,[z8,z2,z3,z4,z28,z66]),(0,[z8,z279,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z5,z1151]),(0,[z142,z2,z3,z4,z221,z6]),(0,[z8,z2,z3,z4,z1152,z6])],[(0,[z174,z249,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z5,z1153]),(0,[z8,z2,z1154,z4,z5,z6]),(0,[z8,z2,z3,z4,z417,z222]),(0,[z949,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z1061]),(0,[z8,z129,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z109,z357]),(0,[z1155,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z153,z37,z69])],[(0,[z0,z84,z3,z4,z31,z6]),(0,[z8,z279,z3,z4,z5,z43]),(0,[z144,z2,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z1156,z6]),(0,[z8,z2,z3,z4,z1157,z6]),(1,[z8,z2,z4,z37,z41])],[(0,[z8,z2,z4,z37,z6,z337]),(0,[z8,z1158,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z58,z287]),(0,[z8,z42,z3,z4,z52,z41]),(0,[z19,z8,z2,z17,z31,z6]),(0,[z8,z2,z3,z4,z360,z41]),(0,[z8,z957,z2,z3,z5,z6])],[(0,[z2,z3,z967,z4,z5,z6]),(0,[z449,z8,z2,z17,z5,z6]),(0,[z8,z2,z156,z4,z1025,z6]),(0,[z8,z2,z4,z37,z107,z41]),(0,[z8,z271,z3,z4,z5,z61])]],
   [[(0,[z0,z829,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1159,z6]),(0,[z8,z2,z3,z4,z5,z1090]),(0,[z8,z3,z128,z45,z5,z6]),(0,[z8,z2,z3,z128,z89,z6]),(0,[z8,z2,z3,z21,z410,z6])],[(0,[z8,z2,z3,z4,z1084,z6]),(0,[z8,z2,z3,z4,z5,z1160]),(0,[z8,z2,z3,z825,z5,z6]),(0,[z8,z1161,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z752]),(0,[z8,z2,z4,z272,z6,z41]),(0,[z8,z2,z3,z4,z1162,z6]),(0,[z8,z3,z4,z5,z41,z1163]),(1,[z8,z2,z3,z4,z915])],[(0,[z8,z2,z3,z1164,z5,z6]),(0,[z8,z2,z4,z349,z37,z6]),(0,[z148,z2,z3,z29,z226,z6]),(0,[z8,z2,z1165,z4,z5,z6]),(0,[z49,z8,z2,z4,z987,z6]),(0,[z8,z2,z4,z793,z5,z6]),(0,[z8,z2,z4,z37,z6,z145]),(0,[z8,z2,z3,z1166,z5,z6])],[(0,[z8,z2,z3,z397,z137,z6]),(0,[z148,z2,z3,z29,z232,z6]),(0,[z8,z129,z3,z16,z5,z6]),(0,[z8,z1167,z3,z4,z5,z6]),(0,[z8,z9,z3,z4,z227,z6]),(0,[z595,z8,z3,z4,z5,z161]),(0,[z8,z2,z4,z37,z247,z6]),(0,[z8,z377,z2,z4,z5,z41]),(0,[z8,z2,z3,z4,z374,z175]),(0,[z8,z2,z3,z4,z139,z199])],[(0,[z8,z2,z4,z5,z504,z41]),(0,[z8,z2,z3,z656,z5,z69])],[(0,[z8,z2,z3,z4,z5,z66]),(0,[z8,z85,z505,z4,z5,z6]),(0,[z1168,z2,z3,z4,z5,z6]),(0,[z8,z402,z2,z4,z37,z41])],[(0,[z8,z71,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1169]),(0,[z8,z671,z2,z4,z5,z41]),(0,[z8,z2,z3,z331,z243,z6]),(0,[z8,z2,z95,z4,z539,z6])],[(0,[z8,z2,z3,z4,z972,z6]),(0,[z1170,z8,z2,z4,z5,z6]),(0,[z8,z2,z177,z4,z1171,z6]),(0,[z8,z2,z1172,z4,z5,z6])],[(0,[z8,z2,z16,z4,z37,z41]),(0,[z8,z2,z446,z4,z52,z6]),(0,[z103,z8,z2,z4,z37,z41]),(0,[z8,z2,z334,z4,z37,z6]),(0,[z8,z2,z3,z75,z4,z61])],[(0,[z27,z14,z3,z4,z37,z6]),(0,[z8,z1173,z3,z4,z5,z6]),(0,[z1174,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z79,z5,z6]),(0,[z8,z2,z3,z4,z221,z240]),(0,[z8,z40,z3,z4,z5,z35]),(0,[z8,z2,z446,z4,z37,z6]),(0,[z8,z2,z44,z5,z247,z41]),(0,[z8,z2,z3,z4,z37,z418]),(0,[z8,z2,z3,z4,z48,z43]),(0,[z1175,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1176,z6]),(0,[z8,z2,z3,z520,z109,z5]),(0,[z8,z1177,z3,z4,z5,z6]),(0,[z8,z2,z4,z360,z37,z6]),(0,[z8,z2,z3,z4,z1178,z6])],[(0,[z8,z2,z967,z4,z5,z6]),(0,[z8,z248,z3,z82,z5,z6]),(0,[z8,z309,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1179]),(0,[z8,z2,z3,z4,z5,z1180]),(0,[z33,z8,z2,z3,z320,z6]),(0,[z8,z2,z90,z520,z5,z6]),(0,[z19,z8,z2,z44,z5,z41]),(0,[z503,z8,z2,z4,z5,z41])],[(0,[z2,z3,z156,z29,z5,z6]),(0,[z8,z2,z3,z16,z5,z314]),(0,[z8,z2,z3,z4,z1181,z6]),(0,[z8,z2,z3,z4,z192,z43]),(0,[z8,z2,z510,z4,z5,z41]),(0,[z8,z2,z77,z4,z5,z83]),(0,[z8,z2,z77,z4,z5,z199]),(0,[z8,z2,z3,z225,z37,z6]),(0,[z8,z2,z446,z4,z5,z1182])],[(0,[z8,z2,z322,z4,z5,z1183]),(0,[z8,z2,z122,z3,z4,z37]),(0,[z62,z8,z2,z446,z4,z6]),(0,[z8,z653,z3,z45,z5,z6]),(0,[z8,z2,z1184,z4,z5,z6])],[(0,[z8,z2,z3,z51,z584,z6]),(0,[z8,z2,z3,z4,z5,z1185]),(0,[z8,z2,z3,z1186,z5,z6]),(0,[z19,z132,z2,z17,z5,z6]),(1,[z8,z309,z4,z5,z41]),(0,[z8,z2,z64,z4,z37,z222]),(0,[z8,z2,z3,z4,z5,z1187])],[(0,[z8,z2,z1188,z4,z5,z6]),(0,[z8,z2,z3,z4,z1189,z6]),(0,[z8,z2,z156,z4,z5,z314]),(0,[z2,z3,z4,z29,z226,z6]),(0,[z8,z2,z3,z4,z1190,z6]),(0,[z8,z2,z3,z4,z5,z169]),(0,[z170,z8,z2,z4,z5,z287]),(0,[z133,z8,z2,z4,z31,z511])]],
   [[(0,[z8,z2,z3,z1191,z5,z6]),(0,[z8,z2,z3,z4,z1082,z41])],[(0,[z8,z864,z3,z4,z5,z6]),(0,[z8,z2,z95,z4,z187,z6]),(0,[z8,z34,z2,z4,z37,z41]),(0,[z19,z8,z2,z4,z5,z162]),(0,[z8,z2,z3,z4,z915,z199])],[(0,[z8,z2,z3,z4,z5,z1192]),(0,[z8,z2,z3,z365,z37,z6]),(0,[z113,z2,z3,z4,z58,z6]),(0,[z8,z2,z467,z4,z5,z41]),(0,[z249,z3,z4,z45,z5,z6]),(0,[z8,z77,z4,z45,z5,z6]),(0,[z8,z2,z588,z4,z37,z6]),(0,[z8,z2,z3,z1193,z4,z43])],[(0,[z8,z2,z3,z4,z1194,z6]),(0,[z8,z2,z3,z4,z1195,z6]),(0,[z8,z2,z1196,z4,z5,z6]),(0,[z8,z2,z3,z4,z417,z41]),(0,[z8,z2,z4,z37,z41,z252]),(0,[z8,z2,z4,z31,z710,z6]),(0,[z8,z2,z3,z4,z915,z5])],[(0,[z8,z2,z687,z4,z37,z6]),(0,[z8,z1197,z3,z4,z31,z6]),(1,[z8,z2,z3,z958,z6])],[(0,[z8,z2,z3,z1049,z5,z6]),(0,[z8,z9,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z1198,z6]),(0,[z8,z534,z3,z45,z5,z6]),(0,[z8,z2,z3,z128,z5,z43])],[(0,[z8,z3,z896,z4,z5,z6]),(0,[z8,z2,z3,z4,z327,z6]),(0,[z8,z2,z3,z4,z1199,z6]),(0,[z8,z256,z3,z4,z277,z6]),(0,[z8,z2,z4,z31,z37,z43])],[(0,[z8,z2,z1200,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1201]),(0,[z8,z263,z3,z800,z5,z6]),(0,[z8,z2,z4,z443,z5,z287]),(0,[z8,z2,z210,z4,z37,z6])],[(0,[z174,z8,z2,z3,z4,z1059]),(0,[z8,z2,z3,z390,z5,z301]),(0,[z8,z9,z3,z4,z5,z43]),(0,[z8,z144,z2,z4,z37,z6]),(0,[z8,z2,z3,z336,z31,z6]),(0,[z594,z8,z2,z4,z5,z41]),(0,[z19,z8,z2,z17,z5,z183])],[(0,[z168,z2,z24,z4,z401,z6]),(0,[z8,z2,z4,z376,z37,z6]),(0,[z8,z2,z3,z4,z31,z337]),(0,[z8,z2,z3,z4,z1202,z6]),(0,[z8,z2,z3,z50,z221,z6]),(0,[z884,z2,z3,z4,z5,z6]),(0,[z249,z2,z3,z4,z37,z6]),(0,[z595,z8,z2,z4,z37,z41])],[(0,[z8,z2,z3,z4,z28,z6]),(0,[z8,z84,z15,z4,z5,z41]),(0,[z8,z2,z4,z37,z58,z41]),(0,[z49,z142,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z1203]),(0,[z8,z2,z4,z374,z37,z41]),(0,[z8,z1204,z3,z4,z5,z6])],[(0,[z1205,z8,z2,z3,z4,z6]),(0,[z8,z2,z1206,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1207]),(0,[z8,z2,z3,z4,z226,z41]),(0,[z8,z2,z3,z336,z5,z43]),(0,[z8,z34,z3,z172,z5,z6]),(0,[z8,z530,z86,z4,z5,z6]),(0,[z8,z2,z4,z443,z5,z1208]),(0,[z8,z2,z3,z1209,z5,z43])],[(0,[z8,z2,z3,z4,z5,z1210]),(0,[z2,z3,z4,z390,z58,z6]),(0,[z8,z2,z3,z4,z221,z43]),(0,[z8,z2,z3,z1211,z5,z6]),(0,[z100,z2,z3,z4,z171,z6])],[(0,[z8,z1212,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z6,z1014])],[],[(0,[z8,z2,z267,z4,z226,z6]),(0,[z8,z2,z3,z4,z1213,z6]),(0,[z8,z85,z2,z4,z37,z41]),(0,[z8,z2,z4,z5,z272,z41]),(0,[z249,z3,z4,z5,z6,z161]),(0,[z312,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z4,z37,z511])]],
   [[(0,[z59,z2,z24,z4,z5,z6]),(0,[z8,z2,z3,z4,z1214,z6]),(0,[z8,z2,z4,z473,z37,z6]),(0,[z33,z8,z2,z4,z37,z41]),(0,[z8,z2,z4,z163,z5,z41]),(0,[z8,z616,z3,z75,z4,z6])],[(0,[z8,z2,z3,z1215,z5,z6]),(0,[z8,z370,z3,z365,z5,z6]),(0,[z8,z2,z3,z4,z1216,z6]),(0,[z8,z2,z3,z4,z5,z1217]),(0,[z8,z2,z4,z37,z43,z41]),(0,[z8,z2,z4,z383,z37,z6])],[(0,[z174,z8,z188,z3,z4,z5]),(0,[z8,z2,z90,z4,z5,z18])],[(0,[z8,z2,z122,z3,z4,z5]),(0,[z62,z2,z3,z4,z76,z43]),(0,[z8,z2,z1218,z3,z4,z5]),(0,[z8,z2,z338,z4,z5,z41]),(0,[z8,z2,z3,z4,z1219,z6])],[(0,[z8,z2,z3,z4,z226,z276]),(0,[z8,z2,z1220,z4,z5,z169]),(0,[z8,z2,z3,z520,z5,z41]),(0,[z132,z2,z3,z4,z37,z6]),(0,[z8,z1221,z3,z4,z31,z6]),(0,[z8,z74,z2,z4,z5,z41])],[(0,[z8,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z232,z276]),(0,[z8,z2,z547,z390,z5,z6]),(0,[z8,z2,z3,z4,z394,z96]),(0,[z8,z2,z3,z4,z1222,z6]),(0,[z8,z2,z77,z520,z5,z6])],[(0,[z8,z279,z3,z4,z226,z6]),(0,[z8,z351,z3,z4,z5,z43]),(0,[z8,z102,z2,z3,z5,z169]),(0,[z8,z2,z3,z128,z5,z1052]),(0,[z8,z2,z3,z4,z5,z766]),(0,[z8,z2,z64,z4,z37,z41]),(0,[z8,z2,z3,z4,z1110,z41]),(0,[z8,z2,z3,z4,z1223,z6])],[(0,[z8,z2,z3,z4,z1224,z6]),(0,[z8,z545,z3,z4,z401,z6]),(0,[z8,z2,z77,z4,z5,z295]),(0,[z8,z2,z3,z1225,z5,z6])],[(0,[z8,z358,z3,z4,z31,z6]),(0,[z25,z8,z901,z3,z4,z6]),(0,[z1226,z2,z3,z4,z5,z6]),(0,[z33,z8,z2,z4,z443,z6]),(0,[z8,z2,z44,z4,z5,z162]),(0,[z8,z2,z4,z189,z37,z41]),(0,[z8,z2,z3,z143,z4,z6]),(0,[z8,z2,z3,z4,z139,z649])],[(0,[z8,z2,z3,z384,z37,z6]),(0,[z144,z2,z3,z4,z5,z6]),(0,[z1227,z8,z2,z4,z5,z6]),(0,[z8,z1228,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z1229]),(0,[z8,z2,z3,z4,z5,z833]),(0,[z19,z8,z2,z4,z37,z41]),(0,[z8,z1230,z3,z4,z5,z6])],[(0,[z8,z2,z3,z1231,z5,z6]),(0,[z8,z2,z3,z4,z5,z1232]),(0,[z8,z2,z3,z4,z1233,z6]),(0,[z8,z85,z3,z50,z5,z6]),(0,[z8,z2,z3,z4,z357,z43]),(0,[z8,z2,z3,z1234,z4,z6]),(0,[z8,z2,z95,z4,z294,z43])],[(0,[z8,z2,z607,z4,z5,z41]),(0,[z8,z2,z3,z4,z1235,z6]),(0,[z8,z358,z3,z4,z5,z43]),(0,[z8,z2,z4,z1236,z5,z6])],[(0,[z8,z2,z3,z1237,z5,z6]),(0,[z8,z2,z3,z4,z37,z281]),(0,[z8,z3,z4,z45,z171,z6]),(0,[z8,z2,z4,z5,z150,z6])],[(0,[z8,z2,z3,z1238,z5,z6]),(0,[z23,z2,z3,z1049,z5,z6]),(0,[z8,z1239,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z708,z6]),(0,[z8,z2,z3,z4,z5,z1240]),(0,[z8,z2,z3,z4,z1241,z6]),(0,[z8,z34,z85,z4,z37,z6]),(0,[z8,z2,z4,z5,z18,z41]),(0,[z8,z2,z446,z45,z5,z6]),(0,[z98,z8,z3,z4,z5,z215]),(0,[z8,z2,z3,z4,z1242,z6]),(0,[z8,z2,z152,z4,z5,z6]),(0,[z8,z229,z2,z4,z37,z6]),(0,[z8,z1243,z3,z4,z5,z43])],[(0,[z8,z2,z3,z4,z5,z1244]),(0,[z8,z920,z3,z4,z37,z6])],[(0,[z8,z2,z156,z4,z5,z6]),(0,[z8,z2,z114,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z1245]),(0,[z8,z2,z3,z4,z1246,z6]),(0,[z8,z1247,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z1248,z6]),(0,[z213,z2,z24,z4,z5,z6]),(0,[z62,z546,z2,z3,z4,z6]),(0,[z98,z8,z2,z3,z331,z5]),(0,[z8,z2,z3,z4,z5,z1249]),(0,[z8,z2,z3,z4,z1250,z5]),(0,[z8,z2,z3,z75,z4,z264]),(0,[z8,z2,z3,z4,z5,z1251])],[(0,[z545,z3,z24,z4,z5,z6]),(0,[z8,z2,z267,z4,z5,z1126]),(0,[z8,z2,z3,z1252,z5,z6])],[(0,[z8,z323,z3,z4,z52,z6]),(0,[z8,z370,z3,z4,z31,z6]),(0,[z148,z2,z3,z29,z5,z314]),(0,[z8,z42,z2,z4,z37,z41]),(0,[z98,z8,z3,z4,z318,z5])],[],[(0,[z290,z8,z15,z4,z5,z6]),(0,[z168,z2,z24,z4,z37,z6]),(0,[z2,z24,z4,z29,z37,z6]),(0,[z8,z2,z4,z17,z187,z6]),(0,[z8,z2,z619,z4,z5,z41]),(0,[z8,z2,z1253,z4,z5,z6]),(0,[z8,z2,z3,z786,z37,z6]),(0,[z8,z74,z2,z4,z539,z41]),(0,[z546,z2,z3,z75,z4,z6])],[(0,[z8,z2,z3,z4,z5,z1254]),(0,[z8,z2,z3,z1050,z5,z6]),(0,[z8,z2,z3,z4,z31,z287]),(0,[z8,z2,z4,z37,z212,z41]),(0,[z8,z2,z3,z4,z539,z6])],[(0,[z8,z2,z322,z4,z5,z41]),(0,[z8,z2,z3,z4,z481,z432]),(0,[z8,z2,z4,z37,z6,z162])],[(0,[z583,z84,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1171,z6]),(0,[z8,z1137,z3,z4,z5,z41]),(0,[z33,z8,z2,z3,z958,z6])],[(0,[z8,z2,z1255,z3,z4,z6]),(0,[z8,z3,z4,z5,z6,z1163]),(0,[z8,z2,z67,z4,z1198,z6]),(0,[z100,z2,z3,z225,z5,z6]),(0,[z8,z2,z77,z4,z5,z69]),(0,[z8,z2,z64,z4,z20,z6])],[(0,[z8,z2,z3,z1256,z5,z6]),(0,[z27,z8,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z22,z6]),(0,[z25,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z37,z301]),(0,[z312,z2,z3,z4,z5,z183]),(0,[z8,z309,z4,z5,z6,z41]),(0,[z8,z2,z3,z4,z5,z1257])],[(0,[z8,z2,z3,z1258,z5,z6]),(0,[z62,z2,z3,z51,z29,z6]),(0,[z62,z2,z3,z390,z5,z6]),(0,[z8,z2,z3,z4,z5,z1259]),(0,[z49,z144,z15,z4,z5,z6]),(0,[z8,z2,z1220,z4,z5,z6]),(0,[z8,z42,z2,z4,z443,z6]),(0,[z19,z8,z309,z4,z5,z41]),(0,[z8,z2,z95,z4,z37,z43])],[(0,[z8,z2,z3,z4,z5,z1260]),(0,[z49,z8,z2,z4,z37,z432]),(0,[z8,z2,z3,z4,z37,z476]),(0,[z98,z8,z3,z4,z171,z161]),(0,[z8,z2,z3,z4,z37,z26])],[(0,[z8,z2,z3,z4,z1261,z6]),(0,[z8,z2,z3,z4,z1262,z6]),(0,[z8,z2,z3,z4,z31,z1263]),(0,[z8,z2,z119,z4,z139,z199])],[(0,[z2,z3,z4,z5,z711,z96]),(0,[z8,z2,z557,z4,z5,z41]),(0,[z8,z2,z3,z326,z31,z6]),(0,[z809,z2,z3,z4,z37,z6]),(0,[z8,z2,z4,z37,z346,z6]),(0,[z8,z2,z316,z3,z4,z173])],[(0,[z8,z1264,z3,z4,z5,z6]),(0,[z8,z2,z1094,z4,z5,z6]),(0,[z8,z2,z3,z51,z57,z6])],[(0,[z8,z2,z3,z1265,z4,z5]),(0,[z8,z2,z177,z4,z37,z281]),(0,[z8,z2,z3,z4,z1266,z6]),(0,[z8,z2,z15,z4,z5,z41]),(0,[z8,z950,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1267]),(0,[z8,z2,z3,z4,z1268,z6]),(0,[z8,z2,z4,z139,z93,z199])]],
   [[(0,[z8,z2,z3,z4,z1269,z6]),(0,[z194,z14,z3,z4,z5,z6]),(0,[z8,z14,z3,z326,z5,z6]),(0,[z8,z188,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z187,z6]),(0,[z8,z2,z611,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z1270]),(0,[z8,z2,z3,z326,z5,z43]),(0,[z170,z8,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z1152,z41])],[(0,[z14,z3,z4,z5,z6,z66]),(0,[z2,z14,z24,z4,z5,z41]),(0,[z1271,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z1272,z6]),(0,[z8,z2,z3,z411,z243,z6])],[(0,[z8,z2,z3,z4,z5,z1183]),(0,[z8,z545,z3,z4,z37,z6]),(0,[z8,z2,z1273,z4,z5,z6]),(0,[z8,z2,z3,z4,z193,z6]),(0,[z8,z129,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z447,z199])],[(0,[z0,z84,z3,z4,z5,z43]),(0,[z168,z370,z24,z4,z5,z6]),(0,[z8,z2,z1274,z4,z5,z6]),(0,[z8,z2,z3,z1275,z5,z6]),(0,[z8,z2,z95,z4,z272,z6]),(0,[z249,z2,z3,z225,z5,z6]),(0,[z8,z2,z3,z4,z357,z199]),(0,[z8,z3,z4,z5,z35,z779]),(0,[z8,z256,z2,z4,z37,z41]),(0,[z8,z463,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z1276,z43]),(0,[z8,z2,z3,z233,z4,z36])],[(0,[z8,z2,z3,z4,z5,z1277]),(0,[z174,z8,z2,z3,z4,z1278]),(0,[z307,z2,z24,z4,z5,z6]),(0,[z133,z8,z2,z4,z5,z337]),(0,[z23,z2,z3,z16,z5,z6]),(0,[z33,z8,z3,z45,z52,z6]),(0,[z8,z2,z3,z4,z1279,z6]),(0,[z19,z8,z2,z17,z5,z43]),(0,[z8,z2,z3,z4,z37,z420]),(0,[z8,z2,z3,z65,z4,z109])],[(0,[z1,z2,z3,z441,z5,z6]),(0,[z8,z2,z3,z4,z1280,z6]),(0,[z8,z2,z3,z390,z31,z6]),(0,[z8,z616,z3,z4,z37,z6])],[(0,[z1281,z8,z2,z3,z4,z5]),(0,[z8,z2,z547,z4,z37,z6]),(0,[z241,z2,z3,z4,z58,z6]),(0,[z8,z2,z1282,z4,z5,z6]),(0,[z8,z2,z3,z4,z1283,z6]),(0,[z19,z8,z81,z17,z5,z6])],[(0,[z23,z2,z156,z4,z5,z6]),(0,[z142,z2,z3,z4,z37,z6]),(0,[z1284,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z397,z31,z6]),(0,[z27,z14,z3,z4,z137,z6]),(0,[z8,z2,z67,z4,z5,z6]),(0,[z8,z2,z3,z4,z220,z337]),(0,[z8,z2,z3,z385,z5,z69]),(0,[z8,z2,z3,z390,z5,z43]),(0,[z7,z2,z3,z4,z5,z711]),(0,[z8,z2,z4,z443,z37,z6]),(0,[z8,z2,z3,z4,z394,z43]),(0,[z8,z2,z1285,z4,z5,z6])],[(0,[z8,z2,z3,z4,z37,z839]),(0,[z8,z2,z4,z37,z247,z41])],[(0,[z8,z2,z607,z4,z5,z1286]),(0,[z8,z2,z3,z4,z1287,z6]),(0,[z626,z8,z2,z4,z5,z41]),(0,[z312,z81,z3,z4,z5,z6])],[(0,[z8,z14,z3,z397,z5,z6]),(0,[z8,z2,z4,z1288,z5,z6]),(0,[z8,z2,z3,z336,z5,z240]),(0,[z8,z85,z86,z4,z37,z6]),(0,[z8,z2,z1289,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z78])],[(0,[z8,z71,z3,z4,z5,z41])],[(0,[z144,z2,z4,z5,z37,z6])],[(0,[z8,z2,z3,z4,z401,z43]),(0,[z8,z81,z3,z4,z37,z6])],[(0,[z8,z2,z3,z4,z1290,z6]),(0,[z8,z2,z267,z4,z5,z314]),(0,[z2,z3,z390,z5,z58,z6]),(0,[z8,z2,z3,z79,z5,z41]),(0,[z8,z2,z1291,z4,z5,z6]),(0,[z8,z2,z3,z331,z5,z96]),(0,[z100,z2,z3,z4,z31,z6])]],
   [[(0,[z27,z14,z3,z384,z5,z6]),(0,[z8,z2,z3,z1292,z5,z6]),(0,[z0,z120,z3,z4,z5,z6]),(0,[z8,z2,z3,z1293,z5,z6]),(0,[z8,z1294,z3,z4,z5,z6]),(0,[z101,z2,z3,z4,z76,z6]),(0,[z8,z2,z3,z4,z1295,z6]),(0,[z8,z2,z446,z4,z202,z6])],[(0,[z8,z2,z3,z4,z73,z43]),(0,[z8,z2,z4,z89,z37,z41]),(0,[z8,z309,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z31,z162]),(0,[z8,z2,z3,z4,z1296,z6])],[(0,[z174,z27,z14,z3,z4,z5]),(0,[z1297,z8,z2,z3,z4,z5]),(0,[z148,z2,z3,z29,z5,z6]),(0,[z148,z2,z3,z73,z29,z6]),(0,[z8,z2,z4,z443,z58,z6]),(0,[z8,z2,z90,z4,z5,z6]),(0,[z1298,z2,z3,z4,z5,z6]),(0,[z8,z2,z645,z4,z5,z41]),(0,[z8,z88,z3,z4,z89,z6]),(0,[z8,z2,z3,z4,z1299,z6])],[(0,[z8,z2,z457,z4,z37,z6]),(0,[z8,z2,z3,z4,z784,z6]),(0,[z8,z2,z3,z4,z5,z222]),(0,[z8,z2,z152,z4,z5,z78])],[(0,[z8,z2,z3,z4,z1300,z6]),(0,[z8,z358,z3,z4,z226,z6]),(0,[z8,z34,z3,z82,z5,z43])],[(0,[z8,z358,z3,z4,z232,z6]),(0,[z8,z2,z3,z4,z192,z18]),(1,[z8,z2,z4,z20,z41]),(0,[z8,z2,z4,z93,z5,z6]),(0,[z8,z2,z3,z719,z31,z6]),(0,[z8,z2,z3,z4,z1301,z6])],[(0,[z8,z2,z3,z4,z1302,z6]),(0,[z8,z2,z3,z4,z5,z1303]),(0,[z8,z279,z3,z4,z5,z314]),(0,[z30,z2,z3,z4,z76,z6]),(0,[z8,z2,z1304,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z716])],[(0,[z8,z2,z1305,z3,z4,z5]),(0,[z8,z561,z2,z4,z5,z41]),(0,[z8,z2,z114,z4,z434,z6]),(0,[z8,z2,z77,z4,z5,z35]),(0,[z98,z8,z3,z225,z5,z161]),(0,[z8,z2,z4,z37,z202,z41]),(0,[z8,z2,z381,z4,z5,z43])],[(0,[z8,z2,z3,z1306,z5,z6]),(0,[z2,z177,z24,z4,z37,z6]),(0,[z113,z2,z3,z4,z58,z41]),(0,[z8,z1307,z3,z4,z5,z6]),(0,[z8,z2,z647,z4,z5,z41]),(0,[z546,z2,z3,z4,z52,z6]),(0,[z8,z2,z3,z4,z5,z1034])],[(0,[z7,z2,z3,z4,z5,z96]),(0,[z8,z88,z2,z4,z37,z41]),(0,[z8,z2,z4,z538,z37,z6]),(0,[z546,z2,z3,z4,z37,z6]),(0,[z133,z8,z2,z4,z31,z43]),(0,[z8,z2,z3,z4,z294,z43]),(0,[z8,z2,z3,z1308,z5,z43])],[(0,[z8,z2,z3,z4,z401,z190]),(0,[z8,z2,z396,z4,z37,z6]),(0,[z8,z2,z114,z4,z5,z115]),(0,[z8,z2,z3,z690,z57,z6]),(1,[z249,z3,z4,z5,z161])],[(0,[z8,z2,z156,z29,z5,z6]),(0,[z8,z2,z3,z1309,z5,z6]),(0,[z1117,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1310]),(0,[z8,z2,z3,z881,z5,z6])],[(0,[z99,z40,z14,z3,z4,z5]),(0,[z8,z1311,z3,z4,z5,z6]),(0,[z8,z2,z3,z520,z357,z6]),(1,[z312,z2,z17,z5,z6]),(0,[z8,z2,z3,z4,z327,z41]),(0,[z8,z2,z4,z37,z277,z41])],[(0,[z8,z88,z3,z4,z484,z6]),(0,[z8,z2,z3,z331,z227,z6]),(0,[z8,z2,z3,z225,z171,z6]),(0,[z8,z2,z4,z17,z37,z43]),(0,[z8,z2,z3,z4,z5,z1312]),(0,[z8,z2,z269,z4,z37,z6])],[(0,[z554,z2,z3,z29,z5,z6]),(0,[z389,z2,z3,z4,z58,z6]),(0,[z8,z2,z652,z4,z5,z41]),(0,[z355,z8,z2,z4,z37,z6]),(0,[z8,z534,z3,z225,z5,z6]),(0,[z8,z2,z3,z4,z5,z1313]),(0,[z8,z2,z119,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1314,z6]),(0,[z8,z2,z4,z1171,z37,z6]),(0,[z8,z279,z3,z29,z5,z6]),(0,[z49,z8,z15,z4,z221,z6]),(1,[z8,z2,z4,z37,z162]),(0,[z8,z2,z4,z57,z37,z41]),(0,[z1315,z2,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z28,z41]),(0,[z23,z2,z3,z466,z5,z6]),(1,[z144,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1316]),(0,[z8,z2,z3,z4,z5,z1317]),(0,[z8,z2,z3,z1318,z5,z6]),(0,[z8,z2,z3,z4,z360,z162]),(0,[z8,z2,z3,z4,z178,z199]),(0,[z8,z2,z3,z4,z5,z1319])],[(0,[z8,z88,z2,z4,z443,z6]),(0,[z8,z2,z334,z4,z5,z26]),(0,[z8,z2,z95,z4,z343,z43])],[(0,[z8,z2,z3,z4,z37,z573]),(0,[z8,z2,z3,z4,z5,z124]),(0,[z8,z2,z3,z897,z5,z6]),(0,[z8,z2,z3,z4,z5,z1320]),(0,[z1321,z8,z2,z3,z4,z6]),(0,[z8,z2,z153,z4,z5,z150])],[(0,[z8,z2,z3,z1322,z5,z6]),(0,[z8,z2,z3,z4,z1323,z6]),(0,[z8,z351,z114,z4,z5,z6]),(0,[z8,z188,z67,z4,z5,z6]),(0,[z8,z2,z4,z600,z5,z41])],[(0,[z8,z2,z3,z4,z5,z1324]),(0,[z170,z8,z2,z4,z481,z6])],[(0,[z8,z2,z3,z4,z5,z1325]),(0,[z8,z3,z645,z45,z5,z6]),(0,[z1326,z2,z3,z4,z5,z6]),(0,[z312,z2,z3,z4,z5,z43]),(0,[z8,z2,z3,z490,z5,z69])],[(0,[z8,z2,z3,z441,z31,z6]),(0,[z8,z2,z3,z50,z37,z6]),(0,[z8,z2,z3,z4,z710,z6]),(0,[z8,z2,z3,z4,z5,z1327]),(0,[z8,z1328,z3,z4,z5,z6])],[(0,[z8,z2,z3,z1329,z5,z6]),(0,[z8,z2,z1330,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1331]),(0,[z8,z309,z3,z44,z5,z6]),(0,[z8,z1332,z3,z4,z5,z6]),(0,[z8,z2,z4,z1333,z5,z6])],[(0,[z8,z2,z3,z384,z137,z6]),(0,[z8,z2,z446,z4,z5,z822])],[(0,[z8,z2,z3,z411,z37,z6]),(0,[z8,z2,z3,z1334,z5,z6]),(0,[z8,z2,z3,z4,z37,z43])],[(0,[z8,z2,z3,z1335,z5,z6]),(1,[z8,z2,z4,z37,z337]),(0,[z8,z2,z3,z4,z1336,z6]),(0,[z249,z2,z3,z4,z171,z6]),(0,[z8,z2,z3,z572,z5,z145]),(0,[z8,z2,z4,z5,z43,z1014])],[(0,[z8,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z1337,z5,z6]),(0,[z142,z2,z3,z4,z481,z6]),(0,[z8,z2,z524,z4,z37,z6]),(0,[z8,z263,z3,z45,z5,z41]),(0,[z19,z8,z2,z17,z327,z6]),(0,[z33,z8,z271,z3,z202,z6])],[(0,[z8,z14,z3,z4,z149,z6]),(0,[z8,z2,z77,z4,z5,z6]),(0,[z8,z2,z3,z4,z1338,z6]),(0,[z8,z2,z316,z4,z37,z6])],[(0,[z8,z2,z3,z4,z1339,z6]),(0,[z8,z40,z2,z3,z4,z227]),(0,[z1340,z2,z3,z4,z5,z6]),(0,[z8,z585,z2,z4,z37,z6])],[(0,[z236,z14,z3,z4,z5,z6]),(0,[z174,z8,z3,z4,z45,z5]),(0,[z23,z8,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z1341,z6]),(0,[z98,z8,z3,z4,z31,z161]),(0,[z8,z2,z3,z143,z4,z41]),(1,[z8,z2,z4,z93,z199])],[(0,[z8,z2,z267,z4,z5,z6]),(0,[z8,z2,z3,z4,z1342,z6]),(0,[z8,z2,z267,z4,z1115,z6]),(0,[z8,z2,z3,z331,z31,z6]),(0,[z144,z2,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z1142]),(0,[z8,z2,z3,z4,z5,z47])]],
   [[(0,[z2,z967,z24,z4,z5,z6]),(0,[z8,z2,z3,z4,z37,z61])],[(0,[z155,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1343]),(0,[z8,z262,z3,z4,z89,z6]),(0,[z8,z271,z3,z4,z5,z6]),(0,[z8,z2,z75,z4,z37,z41]),(0,[z8,z2,z3,z4,z915,z6])],[(0,[z8,z2,z3,z4,z5,z1344]),(0,[z8,z2,z3,z4,z1345,z6]),(0,[z8,z2,z3,z4,z272,z6]),(0,[z8,z2,z4,z5,z761,z41]),(0,[z8,z2,z4,z5,z150,z41]),(0,[z8,z2,z4,z31,z150,z6]),(0,[z8,z2,z3,z4,z1346,z6])],[(0,[z8,z2,z3,z4,z1347,z6]),(0,[z8,z2,z3,z4,z5,z1348]),(0,[z8,z2,z152,z4,z5,z41]),(0,[z33,z8,z2,z152,z202,z6]),(0,[z8,z2,z3,z4,z996,z6])],[(0,[z8,z2,z3,z4,z5,z1349]),(0,[z8,z1350,z3,z4,z5,z6]),(0,[z597,z2,z3,z4,z5,z181]),(0,[z595,z8,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z928])],[(0,[z8,z2,z322,z4,z5,z1351]),(0,[z8,z2,z3,z4,z37,z190]),(0,[z8,z2,z3,z4,z31,z379]),(0,[z312,z2,z3,z17,z5,z6]),(0,[z133,z8,z2,z4,z343,z6]),(0,[z8,z534,z3,z4,z31,z6])],[(0,[z8,z179,z3,z45,z5,z6]),(0,[z8,z279,z3,z4,z5,z6]),(0,[z8,z2,z3,z843,z4,z5]),(0,[z8,z2,z3,z4,z22,z124]),(0,[z8,z2,z3,z4,z5,z1352]),(0,[z8,z2,z3,z4,z403,z199]),(0,[z259,z8,z2,z4,z31,z6]),(0,[z8,z2,z4,z93,z6,z199])],[(0,[z168,z2,z24,z441,z5,z6]),(0,[z458,z2,z3,z29,z5,z6]),(0,[z8,z71,z3,z4,z5,z115]),(0,[z142,z2,z3,z4,z5,z432]),(0,[z98,z8,z3,z45,z5,z69]),(0,[z8,z2,z3,z82,z193,z6])],[(0,[z8,z2,z3,z4,z1353,z6]),(0,[z8,z370,z3,z4,z5,z43]),(0,[z8,z1354,z3,z4,z5,z6]),(0,[z8,z2,z114,z51,z4,z6]),(0,[z49,z8,z15,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z1355])],[(0,[z8,z2,z156,z16,z5,z6]),(0,[z8,z2,z3,z4,z1356,z6]),(0,[z8,z2,z3,z4,z5,z1357]),(0,[z8,z40,z596,z3,z4,z5]),(0,[z8,z2,z75,z4,z443,z6]),(0,[z8,z2,z4,z1358,z5,z6]),(0,[z8,z1044,z3,z4,z5,z6]),(0,[z155,z2,z152,z4,z5,z6])],[(0,[z8,z2,z3,z79,z5,z115]),(0,[z8,z263,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z1359,z6]),(0,[z8,z2,z3,z4,z5,z1360]),(0,[z1051,z8,z2,z3,z37,z6]),(0,[z8,z2,z444,z4,z37,z6])],[(0,[z8,z2,z4,z37,z6,z432]),(0,[z8,z86,z15,z4,z5,z41]),(0,[z8,z2,z3,z4,z539,z41]),(0,[z8,z2,z217,z4,z5,z41])],[(0,[z84,z829,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1361]),(0,[z8,z2,z177,z4,z37,z43]),(0,[z7,z2,z67,z4,z5,z96]),(0,[z8,z2,z4,z5,z678,z41]),(0,[z8,z2,z3,z408,z5,z69]),(0,[z132,z2,z3,z4,z20,z6]),(0,[z8,z2,z4,z20,z6,z41]),(0,[z133,z8,z2,z4,z5,z162])],[(0,[z8,z2,z3,z4,z1362,z6]),(0,[z546,z2,z3,z45,z5,z6]),(0,[z132,z2,z3,z4,z5,z26]),(0,[z8,z2,z3,z1363,z5,z6])],[(0,[z8,z2,z177,z4,z5,z41]),(0,[z25,z8,z2,z3,z202,z6]),(0,[z133,z8,z2,z4,z5,z432]),(0,[z8,z2,z3,z4,z1364,z6]),(0,[z801,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z1365,z5,z6]),(0,[z8,z2,z3,z4,z1366,z6]),(0,[z8,z2,z679,z4,z5,z41]),(0,[z8,z2,z3,z4,z22,z41]),(0,[z8,z2,z24,z4,z37,z43]),(0,[z25,z8,z2,z3,z4,z41]),(0,[z8,z2,z666,z4,z37,z6]),(0,[z8,z2,z64,z44,z37,z6]),(0,[z8,z2,z3,z5,z853,z69])]],
   [[(0,[z8,z2,z3,z82,z5,z78]),(0,[z8,z2,z3,z4,z37,z183]),(0,[z8,z2,z3,z153,z31,z69]),(0,[z8,z2,z3,z806,z5,z43]),(0,[z8,z2,z1367,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1368,z5]),(0,[z8,z2,z24,z4,z5,z41]),(0,[z312,z309,z3,z4,z5,z6]),(0,[z19,z8,z2,z4,z20,z41]),(0,[z8,z2,z3,z4,z5,z1005]),(0,[z8,z2,z3,z1064,z5,z6]),(0,[z8,z74,z2,z4,z48,z41])],[(0,[z8,z2,z3,z1369,z4,z5]),(0,[z8,z2,z1370,z4,z5,z6]),(0,[z25,z8,z2,z3,z51,z6]),(0,[z98,z8,z188,z3,z4,z5]),(0,[z8,z2,z3,z4,z1371,z6]),(0,[z8,z34,z3,z4,z5,z169]),(0,[z8,z2,z3,z4,z1372,z6]),(0,[z8,z2,z3,z4,z48,z6])],[(0,[z8,z2,z3,z1373,z5,z6]),(0,[z8,z2,z3,z485,z5,z69]),(0,[z8,z351,z3,z79,z5,z6]),(0,[z113,z2,z3,z4,z58,z115]),(0,[z1374,z8,z2,z3,z4,z6]),(0,[z8,z2,z510,z4,z37,z6]),(0,[z8,z2,z44,z4,z37,z41]),(0,[z33,z546,z2,z3,z202,z6])],[(0,[z8,z370,z3,z4,z5,z190]),(0,[z8,z358,z3,z4,z5,z314]),(0,[z8,z2,z1375,z4,z5,z6]),(0,[z8,z2,z3,z75,z4,z32]),(0,[z8,z40,z2,z67,z4,z5]),(0,[z8,z2,z3,z4,z243,z43]),(0,[z8,z2,z3,z4,z5,z1376])],[(0,[z8,z545,z3,z441,z5,z6]),(0,[z8,z2,z177,z4,z272,z6]),(0,[z8,z2,z114,z390,z5,z6]),(0,[z8,z2,z3,z4,z192,z6]),(0,[z8,z2,z3,z4,z272,z18]),(0,[z8,z2,z543,z4,z5,z41]),(0,[z8,z950,z3,z4,z5,z41])],[(0,[z8,z2,z3,z4,z187,z41]),(0,[z8,z188,z3,z4,z5,z41]),(0,[z238,z2,z3,z4,z5,z96]),(0,[z8,z2,z235,z4,z37,z6]),(0,[z8,z960,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z511,z41])],[(0,[z8,z2,z3,z397,z5,z573]),(0,[z8,z2,z689,z4,z5,z41]),(0,[z8,z2,z77,z4,z1157,z6]),(0,[z302,z8,z2,z17,z5,z6])],[(0,[z8,z2,z24,z4,z272,z6]),(0,[z701,z2,z3,z4,z76,z6]),(0,[z19,z312,z2,z17,z5,z6]),(0,[z8,z2,z64,z4,z37,z162]),(0,[z8,z2,z3,z4,z882,z31])],[(0,[z27,z14,z3,z4,z5,z573]),(0,[z8,z40,z3,z4,z5,z574]),(0,[z8,z2,z4,z581,z37,z6]),(0,[z8,z2,z4,z443,z76,z6]),(0,[z8,z2,z467,z4,z37,z6]),(0,[z8,z2,z3,z4,z1377,z6])],[(0,[z8,z2,z3,z4,z5,z1286]),(0,[z174,z8,z3,z4,z5,z161]),(0,[z8,z2,z3,z4,z5,z1378]),(0,[z23,z2,z3,z16,z5,z41]),(0,[z8,z2,z564,z4,z37,z6]),(0,[z8,z2,z3,z50,z481,z6]),(0,[z8,z2,z1379,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1380]),(0,[z98,z8,z2,z4,z5,z150])],[(0,[z8,z2,z3,z1381,z5,z6]),(0,[z8,z1382,z3,z4,z5,z6]),(0,[z8,z2,z10,z4,z1213,z6]),(0,[z8,z2,z3,z1193,z4,z6]),(0,[z8,z2,z3,z1166,z5,z41])],[(0,[z8,z2,z3,z4,z1383,z6]),(0,[z113,z351,z3,z4,z58,z6]),(0,[z425,z8,z2,z4,z31,z6]),(0,[z8,z2,z3,z4,z1384,z6]),(0,[z312,z2,z3,z4,z327,z6]),(0,[z8,z2,z334,z4,z31,z6])],[(0,[z27,z14,z3,z4,z31,z6]),(0,[z2,z3,z4,z76,z708,z6]),(0,[z8,z2,z3,z4,z1385,z6]),(0,[z8,z2,z3,z4,z1386,z6]),(0,[z8,z2,z3,z4,z31,z418]),(0,[z8,z2,z446,z4,z31,z6]),(0,[z8,z2,z4,z5,z636,z41]),(0,[z1387,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z397,z5,z43]),(0,[z174,z8,z2,z3,z1388,z5]),(0,[z2,z24,z4,z441,z5,z6]),(0,[z8,z2,z67,z4,z5,z41]),(0,[z8,z2,z3,z128,z5,z6]),(0,[z8,z402,z3,z4,z92,z6]),(0,[z8,z1389,z3,z4,z5,z43]),(0,[z8,z2,z3,z4,z1390,z6])],[(0,[z8,z2,z267,z4,z1280,z6]),(0,[z8,z2,z3,z4,z1391,z6]),(0,[z8,z40,z2,z3,z4,z394]),(0,[z8,z2,z4,z31,z37,z6]),(0,[z8,z2,z4,z5,z37,z41]),(0,[z8,z2,z3,z121,z5,z165]),(0,[z8,z2,z3,z57,z958,z6])]],
   [[(0,[z27,z14,z3,z4,z5,z43]),(0,[z8,z2,z3,z1388,z5,z6]),(0,[z8,z2,z1392,z4,z5,z6]),(0,[z8,z2,z3,z225,z31,z6]),(0,[z8,z2,z3,z4,z171,z83]),(0,[z8,z1197,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z343,z43])],[(0,[z8,z2,z1393,z4,z5,z6]),(0,[z8,z9,z3,z4,z5,z6]),(0,[z8,z2,z10,z4,z5,z6]),(0,[z8,z2,z3,z4,z1394,z6]),(0,[z8,z534,z3,z4,z5,z83])],[(0,[z8,z2,z699,z4,z5,z41])],[(0,[z8,z2,z4,z641,z5,z41]),(0,[z8,z2,z3,z4,z793,z6]),(0,[z8,z2,z3,z4,z20,z26])],[(0,[z8,z84,z3,z326,z5,z6]),(0,[z8,z2,z3,z1209,z5,z6]),(0,[z8,z2,z3,z336,z5,z6]),(0,[z8,z2,z86,z4,z31,z41]),(0,[z8,z2,z3,z4,z169,z863]),(0,[z8,z2,z334,z4,z917,z6])],[(0,[z8,z2,z702,z4,z5,z41]),(0,[z8,z2,z4,z5,z43,z635]),(0,[z8,z2,z3,z4,z221,z6]),(0,[z100,z2,z3,z4,z5,z43]),(0,[z8,z639,z2,z4,z31,z6])],[(0,[z8,z2,z3,z365,z31,z6]),(0,[z315,z8,z2,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z115]),(0,[z8,z2,z3,z50,z5,z432]),(0,[z8,z2,z3,z4,z31,z432]),(0,[z8,z15,z4,z45,z5,z41])],[(0,[z8,z2,z3,z4,z5,z1395]),(0,[z8,z2,z3,z4,z1396,z6]),(0,[z8,z2,z3,z4,z1397,z6]),(0,[z8,z2,z3,z4,z5,z1398]),(0,[z155,z2,z3,z4,z5,z78]),(0,[z8,z271,z3,z4,z5,z78]),(0,[z8,z2,z446,z4,z5,z61])],[(0,[z674,z8,z15,z4,z5,z6]),(0,[z8,z2,z3,z4,z284,z199]),(0,[z144,z2,z3,z336,z5,z6]),(0,[z8,z88,z3,z4,z89,z41]),(0,[z8,z2,z77,z4,z109,z5]),(0,[z8,z2,z90,z4,z5,z41])],[(0,[z8,z2,z3,z4,z5,z1399]),(0,[z23,z2,z24,z4,z5,z41]),(0,[z8,z2,z177,z4,z187,z41]),(0,[z8,z2,z3,z4,z1400,z6]),(0,[z144,z2,z3,z4,z221,z6]),(0,[z8,z2,z3,z4,z37,z240])],[(0,[z587,z2,z3,z4,z58,z6]),(0,[z8,z2,z3,z4,z1401,z6])],[(0,[z1402,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1403,z6]),(0,[z8,z2,z3,z520,z37,z6]),(0,[z1404,z2,z3,z4,z5,z6]),(0,[z8,z2,z4,z93,z5,z41])],[(0,[z148,z2,z3,z1049,z5,z6]),(0,[z62,z2,z3,z4,z76,z6]),(0,[z8,z2,z4,z606,z37,z6]),(0,[z8,z2,z3,z4,z5,z1405]),(0,[z8,z2,z3,z153,z5,z853])],[(0,[z8,z2,z3,z1406,z5,z6]),(0,[z8,z2,z3,z4,z1407,z6]),(0,[z8,z2,z547,z4,z5,z301]),(0,[z249,z2,z3,z4,z31,z6])],[(0,[z562,z2,z3,z29,z5,z6]),(0,[z8,z2,z896,z4,z5,z6])],[(0,[z8,z351,z3,z4,z5,z6]),(1,[z2,z24,z441,z5,z6]),(0,[z148,z2,z156,z29,z5,z6]),(0,[z8,z88,z3,z4,z92,z6]),(0,[z8,z2,z21,z4,z5,z41]),(0,[z8,z2,z3,z4,z31,z889]),(0,[z8,z2,z3,z4,z60,z199])]],
   [[(0,[z8,z2,z1408,z4,z5,z6]),(0,[z249,z2,z3,z4,z5,z43]),(0,[z8,z731,z3,z4,z5,z43]),(0,[z546,z2,z3,z4,z202,z6])],[(0,[z0,z2,z607,z4,z5,z6]),(0,[z8,z2,z3,z4,z137,z573]),(0,[z8,z2,z3,z4,z1278,z6]),(0,[z8,z2,z3,z4,z1409,z6]),(0,[z228,z2,z24,z4,z5,z6]),(0,[z344,z2,z3,z4,z58,z6]),(0,[z8,z2,z4,z1410,z5,z6]),(0,[z49,z8,z15,z336,z5,z6]),(0,[z8,z2,z3,z4,z139,z147])],[(0,[z8,z2,z607,z4,z37,z6]),(0,[z8,z71,z3,z390,z5,z6]),(0,[z8,z256,z85,z4,z37,z6]),(0,[z8,z2,z3,z4,z1411,z6]),(0,[z307,z8,z2,z4,z37,z41]),(0,[z8,z1121,z3,z4,z37,z6])],[(0,[z8,z1412,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z357,z6]),(0,[z8,z2,z3,z4,z31,z511]),(1,[z546,z2,z3,z202,z6]),(0,[z33,z8,z2,z446,z202,z6])],[(0,[z8,z358,z3,z4,z5,z6]),(0,[z8,z91,z3,z45,z5,z6]),(0,[z8,z2,z4,z187,z6,z41]),(1,[z8,z2,z4,z37,z432]),(0,[z8,z2,z4,z36,z37,z41]),(0,[z8,z2,z3,z1413,z5,z6]),(0,[z8,z2,z119,z4,z5,z41]),(0,[z8,z2,z3,z4,z234,z199])],[(0,[z8,z2,z843,z4,z5,z6]),(0,[z1,z545,z3,z4,z5,z6]),(0,[z1315,z2,z3,z4,z5,z41])],[(0,[z8,z2,z114,z4,z37,z6]),(0,[z8,z2,z387,z4,z37,z6]),(0,[z2,z3,z16,z1049,z5,z6]),(0,[z8,z271,z3,z82,z5,z6]),(0,[z8,z81,z3,z4,z20,z6]),(0,[z8,z1243,z3,z4,z5,z6]),(0,[z33,z8,z2,z3,z354,z6]),(0,[z8,z2,z4,z150,z1178,z6])],[(0,[z168,z2,z24,z365,z5,z6]),(0,[z8,z2,z3,z4,z5,z1414]),(0,[z8,z2,z44,z45,z5,z41]),(0,[z8,z81,z3,z4,z5,z26]),(0,[z8,z2,z4,z614,z37,z6]),(0,[z8,z900,z3,z4,z5,z6])],[(0,[z8,z14,z3,z4,z137,z6]),(0,[z8,z2,z3,z4,z137,z43]),(0,[z1415,z8,z2,z3,z4,z6]),(0,[z8,z2,z3,z4,z5,z1416])],[(0,[z8,z2,z3,z384,z5,z573]),(0,[z238,z14,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1417]),(0,[z2,z3,z4,z1049,z5,z6]),(0,[z25,z8,z2,z3,z390,z6]),(0,[z8,z2,z4,z45,z37,z41]),(0,[z8,z2,z4,z5,z53,z41]),(0,[z496,z8,z2,z4,z37,z41]),(0,[z8,z530,z2,z4,z37,z6]),(0,[z8,z2,z51,z4,z37,z41]),(0,[z8,z2,z3,z4,z5,z1418]),(0,[z8,z553,z3,z4,z5,z295])],[(0,[z8,z2,z3,z4,z5,z1351]),(0,[z8,z2,z3,z4,z5,z1419]),(0,[z8,z2,z1420,z4,z5,z6]),(0,[z8,z2,z572,z44,z5,z41]),(0,[z8,z214,z3,z4,z319,z6])],[(0,[z2,z24,z4,z189,z37,z6]),(0,[z8,z2,z627,z4,z37,z6]),(0,[z8,z2,z3,z1421,z5,z6]),(0,[z8,z2,z3,z4,z1422,z6])],[(0,[z8,z2,z3,z441,z5,z43]),(0,[z8,z2,z15,z4,z5,z337]),(0,[z8,z188,z10,z4,z5,z6]),(0,[z8,z2,z3,z4,z1423,z6]),(0,[z8,z759,z3,z4,z5,z43]),(0,[z8,z2,z4,z109,z93,z5])],[(0,[z8,z2,z3,z1424,z5,z6]),(0,[z8,z2,z322,z4,z37,z6]),(0,[z8,z2,z3,z384,z31,z6]),(0,[z8,z1425,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1426]),(0,[z8,z2,z4,z37,z6,z420]),(0,[z8,z1332,z3,z4,z5,z41])],[(0,[z449,z8,z2,z4,z5,z41]),(0,[z8,z1427,z3,z4,z5,z6]),(0,[z113,z2,z3,z390,z58,z6]),(0,[z8,z3,z225,z45,z5,z6]),(0,[z33,z8,z2,z3,z527,z6]),(0,[z8,z2,z65,z4,z5,z41])],[(0,[z8,z2,z3,z4,z5,z1428]),(0,[z174,z8,z2,z1133,z4,z5]),(0,[z8,z2,z4,z5,z1429,z6]),(0,[z8,z2,z3,z4,z149,z43]),(0,[z312,z2,z95,z4,z5,z6]),(0,[z8,z616,z446,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z384,z5,z43]),(0,[z8,z2,z3,z1430,z5,z6]),(0,[z8,z2,z3,z4,z1431,z6]),(0,[z1432,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z394,z181]),(0,[z8,z3,z800,z4,z5,z6]),(0,[z133,z8,z2,z4,z5,z420])],[(0,[z8,z2,z3,z4,z1433,z6]),(0,[z525,z8,z2,z4,z5,z41]),(0,[z8,z2,z51,z4,z443,z6])],[(0,[z8,z2,z3,z4,z5,z1434]),(0,[z8,z34,z15,z4,z5,z41]),(0,[z8,z2,z77,z4,z5,z41]),(0,[z8,z2,z316,z4,z37,z41])],[(0,[z174,z8,z2,z3,z4,z31]),(0,[z8,z2,z246,z4,z5,z41]),(0,[z422,z8,z2,z4,z37,z6]),(0,[z8,z1435,z3,z4,z5,z6]),(0,[z8,z249,z3,z4,z5,z161]),(0,[z8,z2,z95,z4,z37,z6]),(0,[z8,z517,z3,z4,z5,z455]),(0,[z8,z2,z4,z5,z41,z313]),(0,[z8,z2,z3,z5,z853,z6])],[(0,[z8,z9,z67,z4,z5,z6]),(0,[z8,z2,z4,z37,z41,z199])],[(0,[z8,z545,z3,z365,z5,z6]),(0,[z8,z2,z3,z4,z1436,z6]),(0,[z8,z2,z267,z4,z5,z41]),(0,[z8,z2,z3,z331,z5,z43]),(0,[z133,z8,z2,z4,z481,z6]),(0,[z8,z2,z4,z987,z37,z6]),(0,[z8,z312,z2,z17,z5,z6]),(0,[z8,z2,z4,z37,z83,z41])],[(0,[z8,z2,z3,z4,z1437,z5]),(0,[z8,z2,z547,z4,z220,z6]),(0,[z8,z2,z3,z4,z1438,z6]),(0,[z8,z2,z1439,z4,z5,z6]),(0,[z8,z2,z3,z4,z915,z139])],[(0,[z8,z2,z3,z4,z5,z276]),(0,[z228,z2,z3,z29,z5,z6]),(0,[z62,z2,z3,z4,z189,z6]),(0,[z7,z188,z3,z4,z5,z96]),(0,[z8,z34,z3,z82,z5,z169]),(0,[z155,z2,z3,z4,z5,z41])],[(0,[z2,z14,z24,z4,z37,z6]),(0,[z8,z2,z3,z441,z5,z190]),(0,[z168,z2,z24,z4,z31,z6]),(0,[z8,z2,z3,z5,z1029,z6]),(0,[z8,z2,z156,z4,z5,z41]),(0,[z8,z1440,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z227,z96]),(0,[z8,z2,z3,z4,z272,z41]),(0,[z8,z2,z4,z881,z5,z6]),(0,[z8,z2,z3,z4,z417,z162]),(0,[z8,z2,z3,z4,z1346,z41])],[(0,[z380,z2,z24,z4,z5,z6]),(0,[z2,z3,z4,z708,z58,z6]),(0,[z8,z2,z3,z326,z5,z6]),(0,[z249,z2,z3,z4,z5,z83]),(0,[z249,z2,z3,z4,z5,z199]),(0,[z8,z129,z3,z4,z37,z6])],[(0,[z8,z2,z4,z434,z37,z6]),(0,[z595,z8,z15,z4,z5,z41]),(0,[z8,z15,z4,z5,z455,z41]),(0,[z8,z2,z3,z4,z171,z43])],[(0,[z49,z142,z15,z4,z5,z6]),(0,[z8,z2,z82,z17,z37,z6]),(0,[z8,z88,z3,z128,z89,z6]),(0,[z8,z957,z2,z3,z37,z6]),(0,[z8,z2,z3,z786,z5,z43]),(0,[z8,z534,z3,z4,z5,z43])],[(0,[z0,z84,z3,z4,z5,z6]),(0,[z8,z2,z3,z1441,z5,z6]),(0,[z8,z279,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z1276,z6]),(0,[z8,z2,z4,z92,z5,z41]),(0,[z8,z271,z152,z4,z5,z6]),(0,[z8,z534,z3,z4,z1019,z6])],[(0,[z8,z2,z607,z4,z1442,z6]),(0,[z8,z1443,z3,z4,z5,z6]),(0,[z8,z2,z94,z4,z5,z41]),(0,[z8,z2,z3,z4,z481,z240]),(0,[z19,z8,z2,z17,z5,z6]),(0,[z155,z271,z3,z4,z5,z6])],[(0,[z8,z2,z3,z1444,z5,z6]),(0,[z8,z2,z446,z4,z89,z6]),(0,[z8,z2,z95,z4,z31,z43])],[(0,[z8,z2,z3,z4,z1445,z6]),(0,[z8,z2,z3,z1446,z5,z6]),(0,[z8,z2,z3,z4,z31,z476]),(0,[z249,z2,z3,z4,z5,z161]),(0,[z8,z2,z3,z4,z1447,z6]),(0,[z8,z2,z3,z4,z31,z26]),(0,[z8,z2,z3,z5,z958,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z1448]),(0,[z8,z279,z3,z16,z5,z6])],[(0,[z0,z2,z3,z4,z5,z66]),(0,[z8,z2,z1449,z4,z5,z6]),(0,[z8,z2,z106,z4,z5,z41]),(0,[z8,z2,z156,z4,z5,z276]),(0,[z8,z2,z3,z390,z5,z6]),(0,[z8,z214,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z1450,z6]),(0,[z626,z8,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z20,z43]),(0,[z8,z2,z3,z4,z394,z6])],[(0,[z8,z2,z3,z4,z1451,z6]),(0,[z8,z2,z3,z4,z5,z1452]),(0,[z8,z197,z86,z4,z5,z6]),(0,[z8,z2,z3,z4,z37,z314]),(0,[z188,z3,z4,z5,z6,z96]),(0,[z49,z8,z2,z4,z37,z240]),(0,[z8,z2,z3,z1453,z5,z6])],[(0,[z8,z279,z156,z4,z5,z6]),(0,[z8,z71,z3,z4,z37,z6]),(0,[z8,z2,z4,z50,z37,z6]),(0,[z1454,z2,z3,z4,z5,z6]),(0,[z546,z2,z446,z4,z5,z6])],[(0,[z8,z2,z3,z4,z5,z1455]),(0,[z8,z2,z3,z4,z5,z1456]),(0,[z7,z249,z2,z3,z4,z5]),(0,[z8,z2,z3,z1457,z5,z6]),(0,[z170,z8,z2,z4,z31,z6])],[(0,[z8,z2,z3,z4,z1458,z6]),(0,[z8,z2,z3,z4,z5,z1459]),(0,[z7,z2,z10,z4,z5,z96])],[(0,[z8,z545,z3,z4,z31,z6]),(0,[z8,z1460,z3,z4,z5,z6]),(0,[z8,z2,z3,z79,z37,z6]),(0,[z8,z40,z3,z4,z37,z35]),(0,[z8,z2,z121,z4,z5,z41])],[(0,[z8,z2,z607,z397,z5,z6]),(0,[z8,z2,z3,z4,z401,z6]),(0,[z8,z40,z2,z3,z331,z5]),(0,[z8,z2,z3,z1461,z5,z6]),(0,[z170,z8,z2,z4,z5,z43]),(0,[z100,z2,z3,z520,z5,z6]),(1,[z8,z2,z4,z5,z1014]),(0,[z8,z2,z3,z51,z57,z41])],[(0,[z8,z309,z3,z4,z37,z6]),(0,[z8,z2,z3,z4,z31,z420]),(0,[z8,z2,z3,z4,z37,z1078]),(0,[z8,z2,z572,z4,z37,z41]),(0,[z8,z2,z3,z4,z48,z41]),(0,[z8,z534,z3,z4,z1041,z6])],[(0,[z27,z14,z607,z4,z5,z6]),(0,[z8,z2,z3,z1462,z5,z6]),(0,[z8,z560,z3,z45,z5,z6]),(0,[z8,z2,z645,z4,z37,z6]),(0,[z8,z2,z1463,z4,z5,z6]),(0,[z8,z1464,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z73,z6]),(0,[z8,z2,z547,z4,z31,z6]),(0,[z1465,z8,z2,z3,z4,z5]),(0,[z8,z2,z3,z4,z5,z818]),(0,[z8,z1466,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z1467,z6]),(0,[z1,z2,z627,z4,z5,z6]),(0,[z142,z2,z3,z4,z31,z6]),(0,[z142,z2,z3,z50,z5,z6]),(0,[z8,z2,z3,z4,z192,z41]),(0,[z8,z2,z3,z4,z193,z41]),(0,[z8,z2,z3,z4,z37,z1187]),(0,[z8,z2,z4,z5,z1468,z6])],[(0,[z8,z2,z1469,z4,z5,z6]),(0,[z8,z2,z1470,z3,z4,z5]),(0,[z8,z2,z3,z4,z1471,z6]),(0,[z8,z2,z4,z1472,z5,z6]),(0,[z8,z2,z3,z4,z37,z169]),(0,[z8,z2,z316,z3,z4,z468])],[(0,[z8,z2,z547,z4,z5,z43]),(0,[z8,z34,z3,z82,z5,z6]),(0,[z8,z368,z3,z45,z5,z6]),(0,[z8,z2,z3,z4,z963,z6])],[(0,[z144,z2,z86,z4,z5,z6]),(0,[z142,z2,z3,z4,z5,z43]),(0,[z8,z2,z881,z17,z5,z6]),(0,[z8,z2,z46,z4,z37,z420])],[(0,[z8,z85,z86,z4,z31,z6])]],
   [[(1,[z14,z607,z4,z5,z6]),(0,[z8,z2,z1473,z4,z5,z6]),(0,[z8,z2,z491,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z1474]),(0,[z8,z2,z3,z51,z501,z6]),(0,[z8,z2,z3,z4,z481,z43]),(0,[z8,z2,z90,z4,z357,z6])],[(0,[z8,z271,z3,z4,z193,z6]),(0,[z8,z2,z4,z37,z161,z41])],[(0,[z8,z2,z322,z397,z5,z6]),(0,[z8,z2,z3,z1308,z5,z6]),(0,[z8,z2,z3,z4,z5,z1475]),(0,[z49,z8,z2,z50,z37,z6]),(0,[z312,z2,z4,z17,z5,z6]),(0,[z8,z81,z3,z4,z31,z6]),(0,[z133,z8,z2,z4,z31,z6]),(0,[z8,z2,z334,z4,z5,z43])],[(0,[z8,z1476,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z779]),(0,[z8,z265,z2,z4,z5,z41]),(0,[z132,z81,z3,z4,z5,z6]),(0,[z8,z2,z650,z4,z37,z6]),(0,[z8,z2,z446,z4,z5,z43])],[(0,[z27,z14,z322,z4,z5,z6]),(0,[z8,z2,z3,z4,z1477,z6]),(0,[z8,z2,z3,z128,z5,z41]),(0,[z8,z2,z3,z4,z851,z43])],[(0,[z8,z2,z3,z1478,z4,z5]),(0,[z8,z2,z3,z4,z5,z1479]),(0,[z8,z2,z652,z4,z37,z6]),(0,[z49,z8,z2,z4,z37,z43]),(0,[z8,z2,z3,z4,z5,z1480]),(0,[z98,z8,z3,z4,z5,z779]),(0,[z8,z40,z3,z4,z5,z245]),(0,[z8,z2,z4,z31,z37,z41])],[(0,[z8,z1481,z3,z4,z5,z6]),(0,[z250,z2,z3,z16,z5,z6]),(0,[z8,z2,z3,z225,z5,z43]),(0,[z8,z2,z4,z17,z37,z6]),(0,[z8,z2,z686,z4,z37,z6]),(1,[z8,z2,z4,z37,z420]),(0,[z8,z2,z3,z1099,z5,z6]),(0,[z8,z1197,z3,z4,z5,z41])],[(0,[z8,z2,z3,z1482,z5,z6]),(0,[z168,z545,z24,z4,z5,z6]),(0,[z8,z9,z3,z4,z5,z41]),(0,[z8,z2,z10,z4,z5,z41]),(0,[z49,z8,z896,z4,z5,z6]),(0,[z133,z8,z2,z4,z37,z41])],[(0,[z8,z2,z3,z4,z5,z337]),(0,[z8,z1483,z3,z4,z5,z6]),(0,[z8,z40,z3,z4,z5,z131]),(0,[z8,z2,z3,z4,z20,z183])],[(0,[z8,z2,z3,z4,z5,z1484]),(0,[z8,z2,z3,z4,z220,z43]),(0,[z1485,z2,z3,z4,z5,z6]),(0,[z8,z553,z3,z4,z5,z35])],[(0,[z8,z2,z177,z4,z401,z6]),(0,[z8,z2,z1486,z4,z5,z6]),(0,[z8,z2,z3,z331,z5,z181]),(0,[z8,z2,z3,z336,z5,z41]),(0,[z8,z86,z896,z4,z5,z6]),(0,[z8,z271,z3,z128,z5,z6])],[(0,[z344,z14,z3,z4,z5,z6]),(0,[z148,z2,z3,z29,z5,z41]),(0,[z8,z2,z3,z411,z227,z6]),(0,[z8,z2,z3,z4,z227,z43]),(0,[z8,z2,z3,z4,z1487,z6]),(0,[z8,z2,z3,z4,z221,z41])],[(0,[z487,z2,z24,z4,z5,z6]),(0,[z8,z2,z3,z365,z5,z43]),(0,[z8,z2,z3,z4,z5,z1488]),(0,[z8,z2,z1489,z4,z5,z6]),(0,[z25,z8,z2,z3,z45,z6]),(0,[z8,z2,z3,z4,z1490,z6]),(0,[z8,z368,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z374,z199]),(0,[z1491,z2,z3,z4,z5,z6]),(0,[z8,z1492,z3,z4,z5,z6])],[(0,[z8,z2,z24,z4,z401,z6]),(0,[z148,z8,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z1493,z6]),(0,[z8,z2,z67,z4,z243,z6]),(0,[z8,z2,z3,z4,z1494,z6]),(0,[z8,z2,z4,z31,z443,z6]),(0,[z8,z2,z4,z163,z37,z41]),(0,[z546,z2,z3,z4,z31,z6])],[(0,[z312,z2,z3,z4,z5,z6]),(0,[z49,z8,z2,z4,z272,z6])],[(0,[z8,z2,z3,z4,z220,z281]),(0,[z148,z2,z267,z29,z5,z6]),(0,[z213,z8,z2,z17,z5,z6]),(0,[z8,z2,z4,z662,z37,z6]),(0,[z8,z34,z77,z4,z5,z6]),(0,[z8,z2,z3,z4,z876,z43]),(0,[z8,z2,z3,z4,z1495,z6])]],
   [[(0,[z8,z2,z177,z4,z5,z162]),(0,[z8,z80,z2,z4,z37,z6])],[(0,[z8,z2,z607,z4,z137,z6]),(0,[z8,z2,z3,z4,z5,z1496]),(0,[z8,z2,z11,z4,z5,z41]),(0,[z8,z2,z3,z4,z1497,z6]),(0,[z8,z74,z2,z4,z37,z41])],[(0,[z8,z2,z3,z4,z37,z6]),(0,[z8,z84,z3,z397,z5,z6]),(0,[z8,z2,z3,z4,z5,z1498]),(0,[z2,z3,z1049,z29,z5,z6]),(0,[z25,z8,z2,z751,z4,z6]),(0,[z8,z2,z1499,z3,z4,z5]),(0,[z62,z2,z3,z4,z76,z41]),(0,[z8,z2,z3,z4,z1500,z6]),(0,[z8,z263,z3,z45,z37,z6])],[(0,[z8,z2,z24,z4,z5,z162]),(0,[z8,z2,z3,z4,z1501,z6]),(0,[z8,z2,z3,z1502,z5,z6]),(0,[z1503,z2,z3,z4,z5,z6]),(0,[z8,z2,z1504,z4,z5,z6]),(0,[z8,z2,z499,z4,z5,z41]),(0,[z8,z1221,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z43,z41])],[(0,[z8,z2,z1505,z4,z5,z6]),(0,[z27,z829,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1506]),(0,[z148,z2,z3,z29,z5,z276]),(0,[z8,z2,z3,z4,z5,z1507]),(0,[z8,z2,z143,z4,z150,z6])],[(0,[z8,z2,z177,z4,z294,z6]),(0,[z8,z2,z1508,z4,z5,z6]),(0,[z8,z351,z3,z4,z5,z41]),(0,[z8,z2,z3,z1509,z5,z6]),(0,[z8,z517,z2,z4,z37,z6]),(0,[z249,z2,z3,z4,z5,z69]),(0,[z8,z2,z17,z410,z37,z6]),(0,[z8,z2,z3,z4,z5,z1182]),(0,[z1510,z2,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z31,z573]),(0,[z148,z279,z3,z29,z5,z6]),(0,[z8,z2,z3,z4,z1511,z6]),(0,[z8,z2,z3,z4,z862,z6]),(0,[z144,z2,z3,z4,z37,z6]),(0,[z8,z2,z15,z4,z5,z432]),(0,[z8,z88,z3,z326,z89,z6]),(0,[z98,z8,z3,z520,z5,z161])],[(0,[z8,z2,z3,z397,z5,z66]),(0,[z8,z2,z3,z4,z5,z1512]),(0,[z8,z2,z114,z4,z76,z6]),(0,[z8,z85,z86,z4,z5,z476]),(0,[z486,z8,z2,z4,z5,z41]),(0,[z8,z42,z3,z4,z784,z6]),(0,[z8,z2,z4,z5,z20,z41]),(0,[z8,z2,z3,z4,z139,z175]),(0,[z546,z2,z3,z4,z5,z61])],[(0,[z8,z474,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z1513,z6]),(0,[z8,z2,z3,z365,z5,z190]),(0,[z8,z2,z24,z4,z294,z6]),(0,[z8,z2,z3,z4,z1514,z6])],[(0,[z8,z2,z607,z384,z5,z6]),(0,[z8,z2,z3,z4,z357,z41])],[(0,[z8,z2,z3,z50,z31,z6]),(0,[z8,z34,z3,z82,z193,z6]),(0,[z8,z2,z95,z4,z730,z6]),(0,[z8,z2,z3,z1413,z5,z41])],[(1,[z829,z3,z4,z5,z6]),(0,[z8,z166,z2,z4,z5,z41]),(0,[z132,z2,z3,z4,z31,z6]),(0,[z8,z2,z4,z5,z189,z41])],[(0,[z8,z2,z322,z4,z137,z6]),(0,[z2,z3,z24,z441,z5,z6]),(0,[z1515,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z520,z171,z6]),(0,[z8,z81,z3,z4,z5,z183])],[(0,[z8,z1516,z3,z4,z5,z6]),(0,[z8,z2,z3,z411,z31,z6]),(0,[z144,z85,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1517]),(0,[z8,z2,z3,z4,z1518,z6]),(0,[z8,z2,z3,z4,z31,z43])],[(0,[z8,z2,z619,z4,z37,z6]),(0,[z170,z8,z2,z4,z264,z5]),(0,[z132,z2,z3,z4,z5,z43]),(0,[z8,z1519,z3,z4,z5,z6])],[(0,[z8,z2,z547,z4,z5,z1086]),(0,[z49,z8,z15,z4,z37,z6]),(0,[z8,z2,z4,z5,z1014,z41]),(0,[z8,z2,z1520,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z5,z1521]),(1,[z14,z3,z4,z5,z66]),(0,[z8,z2,z3,z411,z5,z43]),(0,[z8,z2,z3,z4,z1522,z6]),(0,[z19,z8,z2,z4,z31,z41]),(0,[z8,z2,z46,z4,z710,z6]),(0,[z8,z2,z95,z4,z5,z511])],[(0,[z8,z370,z3,z4,z5,z6]),(0,[z8,z358,z156,z4,z5,z6]),(0,[z8,z2,z3,z4,z1523,z6]),(0,[z8,z2,z3,z4,z5,z379]),(0,[z8,z2,z3,z4,z5,z1524]),(0,[z1525,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1526,z6])],[(0,[z8,z2,z1527,z4,z5,z6]),(0,[z8,z2,z3,z4,z1528,z6]),(0,[z8,z2,z3,z4,z5,z1529])],[(0,[z8,z2,z3,z4,z187,z337]),(0,[z8,z2,z3,z4,z31,z281]),(0,[z8,z2,z114,z4,z58,z6])],[(0,[z8,z2,z322,z384,z5,z6]),(0,[z8,z2,z3,z4,z1530,z6]),(0,[z8,z2,z267,z4,z5,z1419]),(0,[z587,z2,z3,z4,z5,z96]),(0,[z49,z8,z201,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z287]),(0,[z8,z3,z4,z89,z784,z6]),(0,[z8,z2,z3,z4,z1531,z6]),(0,[z8,z2,z3,z4,z31,z61])],[(0,[z8,z2,z3,z4,z5,z1532]),(0,[z8,z2,z177,z4,z37,z6]),(0,[z8,z2,z3,z4,z1533,z6]),(0,[z8,z3,z15,z50,z5,z6]),(0,[z8,z2,z3,z4,z1534,z6]),(0,[z8,z2,z3,z4,z37,z18]),(0,[z8,z3,z82,z800,z5,z6]),(1,[z8,z3,z4,z784,z6]),(0,[z19,z8,z81,z4,z5,z41]),(0,[z206,z8,z2,z4,z37,z41]),(0,[z8,z2,z3,z4,z802,z6])],[],[(0,[z8,z1535,z3,z4,z5,z6]),(0,[z8,z2,z4,z5,z212,z41]),(0,[z8,z2,z3,z4,z733,z6]),(0,[z8,z2,z3,z1536,z4,z6]),(0,[z8,z2,z3,z4,z163,z175]),(0,[z8,z2,z3,z1537,z5,z6])],[(0,[z8,z2,z3,z4,z5,z1538]),(0,[z8,z2,z24,z4,z37,z6]),(0,[z2,z24,z4,z5,z209,z41]),(0,[z8,z2,z3,z1539,z5,z6]),(0,[z103,z2,z3,z4,z5,z96]),(0,[z8,z2,z3,z506,z5,z69]),(0,[z8,z2,z3,z4,z5,z1208]),(0,[z8,z2,z4,z5,z766,z41]),(1,[z8,z2,z4,z710,z6])],[(0,[z8,z2,z3,z4,z1540,z193]),(0,[z8,z2,z95,z4,z37,z41])],[(0,[z8,z2,z14,z843,z4,z5]),(0,[z820,z8,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1541,z6]),(0,[z8,z2,z3,z4,z5,z1542]),(0,[z8,z2,z3,z4,z1543,z6]),(0,[z8,z2,z589,z4,z5,z41]),(0,[z8,z271,z3,z4,z5,z41])],[(0,[z8,z2,z64,z4,z187,z6]),(0,[z8,z2,z3,z1544,z4,z6]),(0,[z8,z2,z3,z4,z1540,z5]),(0,[z8,z2,z3,z4,z5,z1263])],[(0,[z8,z84,z3,z4,z137,z6]),(0,[z8,z2,z3,z397,z28,z6]),(0,[z8,z2,z4,z5,z37,z337]),(0,[z8,z144,z15,z4,z5,z6]),(0,[z8,z2,z15,z4,z37,z41]),(0,[z8,z42,z3,z4,z52,z43]),(0,[z8,z2,z3,z275,z5,z69]),(0,[z8,z2,z543,z4,z37,z6]),(0,[z8,z546,z2,z3,z202,z6]),(0,[z8,z102,z2,z4,z5,z150])],[(0,[z8,z2,z3,z4,z1442,z6]),(0,[z8,z2,z3,z4,z243,z6]),(0,[z8,z9,z10,z4,z5,z6]),(1,[z8,z896,z4,z5,z6]),(0,[z8,z2,z3,z1043,z5,z6]),(0,[z98,z8,z3,z4,z5,z512]),(0,[z8,z2,z3,z4,z139,z313])],[(0,[z27,z14,z3,z4,z28,z6]),(0,[z168,z2,z24,z4,z5,z43]),(0,[z142,z2,z3,z4,z5,z240]),(0,[z8,z2,z3,z4,z264,z31]),(0,[z8,z2,z3,z4,z5,z1545]),(0,[z8,z2,z3,z4,z178,z147]),(0,[z8,z2,z3,z958,z202,z6])],[(1,[z545,z24,z4,z5,z6]),(0,[z8,z2,z3,z4,z171,z69]),(0,[z546,z616,z3,z4,z5,z6])]],
   [[(0,[z8,z2,z3,z4,z31,z301]),(0,[z8,z2,z634,z4,z37,z6]),(0,[z98,z8,z2,z4,z37,z41]),(0,[z19,z132,z2,z4,z5,z41]),(0,[z8,z534,z3,z4,z5,z69])],[(0,[z829,z14,z3,z4,z5,z6]),(0,[z307,z2,z24,z4,z37,z6]),(0,[z133,z8,z2,z4,z220,z6]),(0,[z8,z2,z267,z4,z5,z276]),(0,[z8,z2,z3,z4,z5,z1546]),(0,[z8,z34,z3,z128,z5,z6]),(0,[z8,z2,z201,z4,z5,z41])],[(0,[z0,z84,z3,z4,z5,z41]),(0,[z8,z2,z3,z4,z5,z721]),(0,[z140,z2,z3,z16,z5,z6]),(0,[z8,z2,z3,z4,z5,z1547]),(0,[z8,z580,z3,z4,z52,z6]),(0,[z8,z2,z3,z75,z4,z173])],[(0,[z8,z2,z3,z4,z1548,z6]),(0,[z8,z84,z3,z4,z149,z6]),(0,[z8,z279,z267,z4,z5,z6]),(0,[z19,z8,z2,z17,z5,z41]),(0,[z8,z840,z3,z4,z5,z6])],[(0,[z8,z2,z3,z4,z401,z124]),(0,[z8,z2,z3,z336,z221,z6]),(0,[z249,z2,z3,z4,z5,z35]),(0,[z8,z2,z3,z4,z31,z183]),(0,[z8,z2,z3,z333,z4,z36])],[(0,[z8,z2,z3,z4,z37,z66]),(0,[z8,z370,z3,z4,z22,z6]),(0,[z8,z2,z67,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z1549]),(0,[z132,z2,z3,z4,z5,z183])],[(0,[z8,z2,z3,z4,z1550,z6]),(0,[z25,z8,z2,z3,z4,z791]),(0,[z8,z2,z1551,z3,z4,z5]),(0,[z1552,z2,z3,z4,z5,z6]),(0,[z8,z2,z77,z4,z1447,z6]),(0,[z8,z2,z108,z4,z37,z6]),(0,[z1073,z2,z3,z4,z31,z6]),(0,[z8,z2,z3,z1363,z5,z41]),(0,[z8,z2,z3,z233,z4,z109])],[(0,[z8,z2,z3,z397,z5,z6]),(0,[z8,z1389,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1553]),(0,[z8,z2,z4,z237,z5,z41]),(0,[z8,z2,z3,z4,z52,z78]),(0,[z1554,z2,z3,z4,z5,z6]),(0,[z8,z2,z44,z4,z31,z41])],[(0,[z8,z279,z3,z4,z5,z276]),(1,[z188,z3,z4,z5,z96]),(0,[z7,z9,z3,z4,z5,z96]),(0,[z8,z3,z4,z45,z5,z169]),(0,[z1555,z2,z3,z4,z5,z6]),(0,[z8,z670,z3,z4,z52,z6]),(0,[z8,z2,z3,z4,z37,z78])],[(0,[z8,z2,z3,z4,z1556,z6]),(0,[z8,z2,z3,z4,z343,z6]),(0,[z8,z2,z3,z4,z1557,z6])],[(0,[z8,z2,z3,z4,z5,z1558]),(0,[z168,z2,z24,z4,z5,z190]),(0,[z8,z2,z4,z700,z37,z6]),(0,[z8,z513,z3,z45,z5,z6])],[(0,[z315,z2,z3,z29,z5,z6]),(1,[z312,z2,z4,z5,z41]),(0,[z8,z2,z95,z4,z20,z6]),(0,[z8,z2,z4,z37,z455,z41])],[(0,[z8,z545,z3,z4,z5,z43]),(0,[z25,z8,z1481,z3,z4,z6]),(0,[z8,z2,z82,z4,z5,z818]),(0,[z8,z2,z95,z4,z5,z26]),(0,[z8,z2,z4,z730,z37,z6]),(0,[z8,z616,z3,z4,z31,z6])],[(0,[z8,z2,z3,z4,z401,z41]),(0,[z8,z197,z2,z4,z37,z6]),(0,[z8,z2,z3,z4,z5,z1559]),(0,[z8,z2,z1560,z4,z5,z6]),(1,[z8,z2,z4,z539,z41]),(0,[z8,z2,z121,z4,z5,z150])],[(0,[z100,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z5,z1561]),(0,[z8,z88,z3,z4,z784,z6]),(0,[z546,z2,z3,z4,z89,z6]),(0,[z8,z1562,z3,z4,z5,z6])],[(0,[z8,z2,z1563,z4,z5,z6]),(0,[z8,z214,z2,z4,z443,z6]),(0,[z8,z2,z90,z4,z37,z6]),(0,[z1564,z2,z3,z4,z5,z6]),(0,[z8,z2,z3,z4,z1565,z6]),(0,[z8,z616,z3,z4,z5,z43])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 465) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 465).take 464) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 929).take 463) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1392).take 183) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1575)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [465, 464, 463, 183] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 66).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 66).take 68).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 134).take 63).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 197).take 54).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 251).take 57).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 308).take 64).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 372).take 61).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 433).take 59).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc8 : chunkOK 5 ((bkB.flatten.drop 492).take 20).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [66, 68, 63, 54, 57, 64, 61, 59, 20] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_cons pc8 (windowsF_nil pcend)))))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_83209

theorem PEqualNP.Outside.L_meta_83209 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4278124270 * 2 ^ 32 + 4277862056) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4278124270 * 2 ^ 32 + 4277862056) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83209.solve