import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85907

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
  Nat.testBit (4008241824 * 2 ^ 32 + 4007714816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x021706db30f0f0c0#64 ++ 0x84085c1b6cc3c3c3#64 ++ 0x463f1fff71f1f1ed#64 ++ 0xbd18fc7ffdc7c7c7#64 : BitVec 256),
   (0x18cb6e3836363610#64 ++ 0x0c632db8e0d8d8d8#64 ++ 0xb9cfee38be3e3e36#64 ++ 0xfee73fb8e2f8f8f8#64 : BitVec 256),
   (0xc160b02dc01b5b48#64 ++ 0x130582c0b7006d6d#64 ++ 0xc1f0f03fc03fffff#64 ++ 0xdf07c3c0ff00ffff#64 : BitVec 256),
   (0xec00db40db402d84#64 ++ 0x23b0036d036d00b6#64 ++ 0xfe00ffc0ffc03fc7#64 ++ 0xeff803ff03ff00ff#64 : BitVec 256),
   (0xf7bd0000edad8002#64 ++ 0x43def40003b6b600#64 ++ 0xffff0000ffffc038#64 ++ 0xf7fffc0003ffff00#64 : BitVec 256),
   (0xfffefdb600000001#64 ++ 0x7bfffbf6d8000000#64 ++ 0xffffffff00000000#64 ++ 0xfbfffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0040202000020200 0x0001008080000808 0x81c0e000800e0e12 0x4207038002003838

def z1 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z2 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z3 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z4 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z5 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xffff0000ffffc038 0xf7fffc0003ffff00

def z6 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xffffffff00000000 0xfbfffffffc000000

def z7 : W := mkw 0x0000000900105040 0x0000000024004141 0x4030103f4031f1ed 0x9d00c040fd00c7c7

def z8 : W := mkw 0xc377b6fff0fbfbc8 0x970ddedbffc3efef 0xc7fffffff1ffffff 0xff1fffffffc7ffff

def z9 : W := mkw 0x0000000000000000 0x0000000000000000 0x46001fc000000000 0xa918007f00000000

def z10 : W := mkw 0x0216049200000000 0x0008581248000000 0x463f1fff00000000 0xb918fc7ffc000000

def z11 : W := mkw 0x0001024930f0f0c0 0x8400040924c3c3c3 0x0000000071f1f1ed 0x0400000001c7c7c7

def z12 : W := mkw 0x18ca6c3006060610 0x086329b0c0181818 0xb9cfee388e0e0e12 0xfae73fb8e2383838

def z13 : W := mkw 0x00000240db402d84 0x00000009036d00b6 0x00000000ffc03fc7 0x0400000003ff00ff

def z14 : W := mkw 0xec00d90000000000 0x23b0036400000000 0xfe00ffc000000000 0xebf803ff00000000

def z15 : W := mkw 0xf7bc000000000000 0x43def00000000000 0xffff000000000000 0xf3fffc0000000000

def z16 : W := mkw 0xfffffdb6edad8003 0x7bfffff6dbb6b600 0xffffffffffffc038 0xffffffffffffff00

def z17 : W := mkw 0xc161b02dedbfdb4a 0x130586c0b7b6ff6d 0xc1f0f03fffffffff 0xdf07c3c0ffffffff

def z18 : W := mkw 0x3edf6e383fb6b612 0x4cfb7db8e0fedad8 0xbfcfee38bffe3e36 0xfeff3fb8e2fff8f8

def z19 : W := mkw 0x00000009c01b5b48 0x0000000027006d6d 0x00000000c03fffff 0x040000000300ffff

def z20 : W := mkw 0x3e9e4d9200000001 0x68fa793648000000 0x3e0f0fc000000000 0x20f83c3f00000000

def z21 : W := mkw 0x00010000edad8002 0x0000040003b6b600 0x00000000ffffc038 0x0400000003ffff00

def z22 : W := mkw 0xf7ffb6fffdfffbca 0xd7dffedbfff7ffef 0xffffffffffffffff 0xffffffffffffffff

def z23 : W := mkw 0xc160b024c00b0b08 0x130582c093002c2c 0x81c0e000800e0e12 0x4207038002003838

def z24 : W := mkw 0xfffefdb6c00b0b09 0x7bfffbf6db002c2c 0xffffffff800e0e12 0xfbfffffffe003838

def z25 : W := mkw 0xec00d900cb000d04 0x23b00364032c0034 0xb800e0008e000e02 0x42e0038002380038

def z26 : W := mkw 0xfffeffbe12123611 0x7ffffbfef84848d8 0xffffffff00003e06 0xfbfffffffc0000f8

def z27 : W := mkw 0xc0009000c0000900 0x0300024003000024 0xc000f000c0003fc7 0xcf0003c0030000ff

def z28 : W := mkw 0xf7bd9000edad8902 0x43def64003b6b624 0xfffff000ffffffff 0xffffffc003ffffff

def z29 : W := mkw 0x08024d9200000001 0x2820093648000000 0x00000fc000000000 0x0000003f00000000

def z30 : W := mkw 0xc160b26ddb5b7fcc 0x130582c9b76d6dff 0xc1f0f03fffffffff 0xdf07c3c0ffffffff

def z31 : W := mkw 0xfccbff78ff763f94 0x2ff32ffde3fdd8fe 0xffcffff8fffe3ff7 0xffff3fffe3fff8ff

def z32 : W := mkw 0xf7bd000024240000 0x43def40000909000 0xffff0000be3e0030 0xf7fffc0002f8f800

def z33 : W := mkw 0xec42fdb600000001 0x3bb10bf6d8000000 0xfe00ffff00000000 0xebf803fffc000000

def z34 : W := mkw 0x1a9f4ed236e4a490 0x8c6a7d3b48db9292 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z35 : W := mkw 0x0000024010402080 0x0000000900410082 0x46001fc071c031c5 0xad18007f01c700c7

def z36 : W := mkw 0x10cb243824361210 0x0c432c90e090d848 0x01cf0038003e0030 0x10073c00e000f800

def z37 : W := mkw 0x11e8202400000001 0x5847a08090000000 0x01c0000000000000 0x0007000000000000

def z38 : W := mkw 0x13bd000024ad8002 0x404ef4000092b600 0x01ff0000003fc038 0x1007fc000000ff00

def z39 : W := mkw 0xc160202dc01b5248 0x13058080b7006d49 0xc1f0003fc03fc038 0xd707c000ff00ff00

def z40 : W := mkw 0x0215000020a08000 0x0008540000828200 0x463f000071f1c028 0xb518fc0001c7c700

def z41 : W := mkw 0xf7bf06dbfdfdf0c2 0xc7defc1b6ff7f7c3 0xffff1ffffffff1fd 0xfffffc7fffffffc7

def z42 : W := mkw 0x129d000024a48002 0x404a740000929200 0x000f000000000000 0x00003c0000000000

def z43 : W := mkw 0x10c9202824361200 0x00432480a090d848 0xb9cfe038be3e3e36 0xfee73f80e2f8f8f8

def z44 : W := mkw 0x0842fdb600000001 0x38210bf6d8000000 0x0000ffff00000000 0x080003fffc000000

def z45 : W := mkw 0xf7bd0240fdeda082 0x43def40903f7b682 0xffff1fc0fffff1fd 0xfffffc7f03ffffc7

def z46 : W := mkw 0x037724bf20bbd248 0x940ddc92fc82ef49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z47 : W := mkw 0xc0009000c0000900 0x0300024003000024 0x8000e00080000e02 0x4200038002000038

def z48 : W := mkw 0xffff6c30edad8002 0x4bfffdb0c3b6b600 0xffffee38ffffc038 0xffffffb8e3ffff00

def z49 : W := mkw 0x369d0000edad8002 0x40da740003b6b600 0x3e0f0000ffffc038 0x24f83c0003ffff00

def z50 : W := mkw 0x0001000020a08000 0x0000040000828200 0x0000000071f1c028 0x0400000001c7c700

def z51 : W := mkw 0xec00d900cb000d04 0x23b00364032c0034 0xfe00ffc08e000e02 0xebf803ff02380038

def z52 : W := mkw 0x2614000009808002 0x4098500000260200 0x0600000001c00000 0x0018000000070000

def z53 : W := mkw 0x0217049b20b0d040 0x84085c126c82c341 0x003f003f0031c028 0x1000fc00fc00c700

def z54 : W := mkw 0xc162b6ffd05b7bc8 0x97058adbff416def 0xc1f0ffffc03fffff 0xdf07c3ffff00ffff

def z55 : W := mkw 0x188b4e1036242410 0x0c622d3840d89090 0x380f0e003e000000 0x20e03c3800f80000

def z56 : W := mkw 0x0040b02d00125b48 0x100102c0b400496d 0x0000f03f00003fc7 0x080003c0fc0000ff

def z57 : W := mkw 0xd1ebb43de43f5b58 0x1f47aed0f790fd6d 0xc1fff03fc03fffff 0xdf07ffc0ff00ffff

def z58 : W := mkw 0x021606db10d0f0c0 0x8408581b6c4343c3 0x46301fff41c1f1cd 0x0918c07ffd0707c7

def z59 : W := mkw 0xe4009340db402d84 0x2390024d036d00b6 0x460011c0ffc03fc7 0x0518004703ff00ff

def z60 : W := mkw 0xed60fb6ddb5b7fcc 0x33b583edb76d6dff 0xfff0ffffffffffff 0xffffc3ffffffffff

def z61 : W := mkw 0xf7fdb02dedbfdb4a 0x53dff6c0b7b6ff6d 0xfffff03fffffffff 0xffffffc0ffffffff

def z62 : W := mkw 0xe7349005c989c94a 0x539cd24017262725 0x4630100741c1c1c9 0x0118c0401d070707

def z63 : W := mkw 0xffbdd900edad8002 0x63fef76403b6b600 0xffffffc0ffffc038 0xffffffff03ffff00

def z64 : W := mkw 0x021706dbfdfdf0c2 0x84085c1b6ff7f7c3 0x463f1ffffffff1fd 0xbd18fc7fffffffc7

def z65 : W := mkw 0x0800db40db402d84 0x2020036d036d00b6 0x0000ffc0ffc03fc7 0x0c0003ff03ff00ff

def z66 : W := mkw 0x1089000024240000 0x0042240000909000 0xb9cf0000be3e0030 0xf6e73c0002f8f800

def z67 : W := mkw 0xffff6e38ffbfb612 0x4ffffdb8e3fefed8 0xffffee38fffffe3e 0xffffffb8e3fffff8

def z68 : W := mkw 0xc1602028c01b1200 0x03058080a3006c48 0xc1f0e038c03ffe3e 0xdf07c380e300fff8

def z69 : W := mkw 0x0001020836363610 0x0400040820d8d8d8 0x00000000be3e3e36 0x0400000002f8f8f8

def z70 : W := mkw 0xc377b6ff30f0f0c0 0x970ddedbfcc3c3c3 0xc7ffffff71f1f1ed 0xff1ffffffdc7c7c7

def z71 : W := mkw 0x1bfefdb600000001 0x786ffbf6d8000000 0x01ffffff00000000 0x1807fffffc000000

def z72 : W := mkw 0x13fe24b600000001 0x584ff892d8000000 0x01ff003f00000000 0x1007fc00fc000000

def z73 : W := mkw 0xec42fff6db402d85 0x3bb10bffdb6d00b6 0xfe00ffffffc03fc7 0xeff803ffffff00ff

def z74 : W := mkw 0x0800480002000400 0x0020012000080010 0xb800e0008e000e02 0x42e0038002380038

def z75 : W := mkw 0xe4000240d9402080 0x0390000903650082 0xfe001fc0ffc031c5 0xeff8007f03ff00c7

def z76 : W := mkw 0xd9ebfe3df63f7f58 0x1f67aff8f7d8fdfd 0xf9fffe3ffe3fffff 0xffe7fff8fff8ffff

def z77 : W := mkw 0x021402c310c0e0c0 0x8008500b0c430383 0x46301fc771c1f1cd 0xad18c07f1dc707c7

def z78 : W := mkw 0xe7340000c9898002 0x439cd00003262600 0x4630000041c1c008 0x0118c00001070700

def z79 : W := mkw 0x3edefdb600000001 0x78fb7bf6d8000000 0x3e0fffff00000000 0x28f83ffffc000000

def z80 : W := mkw 0xc160b02400000000 0x130582c090000000 0xc1f0f03f00000000 0xdb07c3c0fc000000

def z81 : W := mkw 0x0215000920b0d040 0x000854002482c341 0x463f103f71f1f1ed 0xbd18fc40fdc7c7c7

def z82 : W := mkw 0x18ca6e3012002400 0x086329b8c0480090 0xb9cfee38be003e06 0xfee73fb8e2f800f8

def z83 : W := mkw 0xfffefff6db402d85 0x7bfffbffdb6d00b6 0xffffffffffc03fc7 0xffffffffffff00ff

def z84 : W := mkw 0xf7bd000024ad8002 0x43def4000092b600 0xffff0000003fc038 0xf3fffc000000ff00

def z85 : W := mkw 0x108b041024240010 0x0c422c1040909000 0x000f000000000000 0x00003c0000000000

def z86 : W := mkw 0x0160202dc01b5b48 0x10058080b7006d6d 0x01f0003fc03fffff 0x1407c000ff00ffff

def z87 : W := mkw 0x021400c300c0c0c0 0x800850030c030303 0x463011c741c1c1c9 0x0118c0471d070707

def z88 : W := mkw 0x0000000000000000 0x0000000000000000 0x403000004031c028 0x9500c0000100c700

def z89 : W := mkw 0x000206db105070c0 0x8400081b6c4141c3 0x00001fff000031c5 0x0800007ffc0000c7

def z90 : W := mkw 0x08426e3812123610 0x0c2109b8e04848d8 0x0000ee3800003e06 0x080003b8e00000f8

def z91 : W := mkw 0x00010209f63f7f58 0x0400040827d8fdfd 0x00000000fe3fffff 0x0400000003f8ffff

def z92 : W := mkw 0x0217069b30b0f040 0x84085c1a6cc2c3c1 0x003f0e3f3031f02c 0xbc00fc38fcc0c7c0

def z93 : W := mkw 0xef77fffffbfbffcc 0xb7bddfffffefefff 0xffffffffffffffff 0xffffffffffffffff

def z94 : W := mkw 0x08024e1012002410 0x0c20093840480090 0x00000e0000000000 0x0000003800000000

def z95 : W := mkw 0xec00db49db5b7fcc 0x23b0036d276d6dff 0xfe00ffc0ffffffff 0xeff803ff03ffffff

def z96 : W := mkw 0x10cb243824361210 0x0c432c90e090d848 0xb9cf0038be3e0030 0xf6e73c00e2f8f800

def z97 : W := mkw 0x0000000000000000 0x0000000000000000 0x40001000400031c5 0x8d000040010000c7

def z98 : W := mkw 0xfde8f92406060611 0x7bf7a3e490181818 0xb9c0e0008e0e0e12 0x42e7038002383838

def z99 : W := mkw 0x021604d300c0c0c0 0x800858134c030303 0x463f1fff41c1c1c9 0xb918fc7ffd070707

def z100 : W := mkw 0xf7fe24b600000001 0x5bdff892d8000000 0xffff003f00000000 0xf3fffc00fc000000

def z101 : W := mkw 0x13bc000000000000 0x404ef00000000000 0x01ff000000000000 0x1007fc0000000000

def z102 : W := mkw 0xec00db49db507dc4 0x23b0036d276d41f7 0xfe30fffffff1ffef 0xfff8c3ffffffc7ff

def z103 : W := mkw 0x0000000000000000 0x0000000000000000 0x4030103f00000000 0x9900c040fc000000

def z104 : W := mkw 0x0214000000000000 0x0008500000000000 0x463f000000000000 0xb118fc0000000000

def z105 : W := mkw 0xfffffffffdfdf0c3 0xfffffffffff7f7c3 0xfffffffffffff1fd 0xffffffffffffffc7

def z106 : W := mkw 0xc1209005c0094948 0x1304824017002525 0x403010074001c1c9 0x0100c0401d000707

def z107 : W := mkw 0x0003065830703080 0x04000c1960c1c0c2 0x460f1ff871f031e5 0xbd183c7fe1c7c0c7

def z108 : W := mkw 0xe7340000c9898002 0x439cd00003262600 0xfe300000ffc1c008 0xe7f8c00003ff0700

def z109 : W := mkw 0x0a576efb32f2f6d0 0x8c295dbbeccbcbdb 0x463fffff71f1ffef 0xbd18fffffdc7c7ff

def z110 : W := mkw 0x0160b02d001b5b48 0x100582c0b4006d6d 0x01f0f03f003fffff 0x1807c3c0fc00ffff

def z111 : W := mkw 0xe4009140c9400984 0x2390024503250026 0x460011c041c001c1 0x0118004701070007

def z112 : W := mkw 0x08426c3000000000 0x082109b0c0000000 0x0000ee3800000000 0x080003b8e0000000

def z113 : W := mkw 0x021706db36f6f6d0 0x84085c1b6cdbdbdb 0x463f1fffffffffff 0xbd18fc7fffffffff

def z114 : W := mkw 0xc800db40d2402d84 0x2320036d034900b6 0xc000ffc0c0003fc7 0xcf0003ff030000ff

def z115 : W := mkw 0xe4000000c9000000 0x0390000003240000 0xfe000000ffc00000 0xe7f8000003ff0000

def z116 : W := mkw 0xffbddb40ffedad86 0x63fef76d03ffb6b6 0xffffffc0ffffffff 0xffffffff03ffffff

def z117 : W := mkw 0x0000000100004040 0x0000000004000101 0x403010074001c1c9 0x0100c0401d000707

def z118 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xb9ffe03f00000000 0x52e7ff80fc000000

def z119 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0xb800e000ffc03fc7 0x46e0038003ff00ff

def z120 : W := mkw 0xf7bd0208ffbfb612 0x47def40823fefed8 0xffff0000fffffe3e 0xf7fffc0003fffff8

def z121 : W := mkw 0xec40fb6ddb527fcc 0x33b103edb76d49ff 0xfe00ffffffc03fc7 0xeff803ffffff00ff

def z122 : W := mkw 0xf7bc0000cd8d8002 0x43def00003363600 0xfff00000cfcfc018 0x43ffc000033f3f00

def z123 : W := mkw 0x2400014009400084 0x2090000500250002 0x060001c001c00000 0x0018000700070000

def z124 : W := mkw 0x08004a0012002400 0x0020012800480090 0xb800ee00be003e06 0xeee003b802f800f8

def z125 : W := mkw 0x37bd00002dad8002 0x40def40000b6b600 0x3fff00003fffc038 0x30fffc0000ffff00

def z126 : W := mkw 0xc000900000000000 0x0300024000000000 0xc000f00000000000 0xcb0003c000000000

def z127 : W := mkw 0xf5a80000cd0d0002 0x43d6a00003343400 0xb9c000008e0e0010 0x42e7000002383800

def z128 : W := mkw 0xc1200000c0090000 0x0304800003002400 0x403000004001c008 0x0100c00001000700

def z129 : W := mkw 0xe736959600000001 0x739cda5658000000 0x463f1fff00000000 0xb918fc7ffc000000

def z130 : W := mkw 0x0800d90002000d04 0x2020036400080034 0x0000e00000000e02 0x0000038000000038

def z131 : W := mkw 0x08436e3832323610 0x0c210db8e0c8c8d8 0x000fee3830303e26 0xbc003fb8e0c0c0f8

def z132 : W := mkw 0xe61797dbf9f0f9c4 0xa7985e5f6fe7c3e7 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z133 : W := mkw 0xd9ebfe3cf63f3f18 0x1f67aff8f3d8fcfc 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z134 : W := mkw 0xf7bf0492edad8002 0x43defc124bb6b600 0xffff1fffffffc038 0xfffffc7fffffff00

def z135 : W := mkw 0xfde8f92400000001 0x7bf7a3e490000000 0xb9c0e00000000000 0x42e7038000000000

def z136 : W := mkw 0x18cbffbe36363611 0x3c632ffef8d8d8d8 0xb9cfffffbe3e3e36 0xfee73ffffef8f8f8

def z137 : W := mkw 0x12df24bb24b6d250 0x8c4b7c92ec92db49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z138 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0xbe00efc0bfc00e02 0x62f803bf02ff0038

def z139 : W := mkw 0x00000000c00b0b08 0x0000000003002c2c 0x00000000800e0e12 0x0000000002003838

def z140 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0x81c0e000c03fffff 0x460703800300ffff

def z141 : W := mkw 0x13ff26ff30f0f0c1 0xdc4ffc9bfcc3c3c3 0x47ff1fff71f1f1ed 0xbd1ffc7ffdc7c7c7

def z142 : W := mkw 0x1088000000000000 0x0042200000000000 0xb9cf000000000000 0xf2e73c0000000000

def z143 : W := mkw 0xc1200000c0090000 0x0304800003002400 0xc1f00000c03fc038 0xd707c0000300ff00

def z144 : W := mkw 0x10cb243824361210 0x0c432c90e090d848 0x81cfe038803e3e36 0xde073f80e200f8f8

def z145 : W := mkw 0x0217049b20b0d040 0x84085c126c82c341 0x463f1fff0031c028 0xb918fc7ffc00c700

def z146 : W := mkw 0x0000000800121200 0x0000000020004848 0x00000000803e3e36 0x040000000200f8f8

def z147 : W := mkw 0x08426e3812123610 0x0c2109b8e04848d8 0x81c0ee38803e3e36 0xde0703b8e200f8f8

def z148 : W := mkw 0xfffefdb6c9000001 0x7bfffbf6db240000 0xffffffffffc00000 0xffffffffffff0000

def z149 : W := mkw 0x1ade6cb200000000 0x086b79b2c8000000 0xffffffff00000000 0xfbfffffffc000000

def z150 : W := mkw 0x000000c3004040c0 0x800000030c010103 0x000011c7000001c1 0x000000471c000007

def z151 : W := mkw 0x13bf049b24bdd042 0xc44efc126c92f741 0x01ff003f003fc038 0x1007fc00fc00ff00

def z152 : W := mkw 0x369f06db3df4f0c2 0xc4da7c1b6cf7d3c3 0x7e3f1fff7ff1f1ed 0xbdf8fc7ffdffc7c7

def z153 : W := mkw 0x0216049200000000 0x0008581248000000 0x060f0fc000000000 0x20183c3f00000000

def z154 : W := mkw 0xee17dfdbfbf0fdc4 0xa7b85f7f6fefc3f7 0xfe3ffffffff1ffef 0xfff8ffffffffc7ff

def z155 : W := mkw 0x0002049200000000 0x0000081248000000 0x00001fff00000000 0x0800007ffc000000

def z156 : W := mkw 0x18cb6e7936f6f6d0 0x8c632db9e4dbdbdb 0xb9cfee38ffffffff 0xfee73fb8e3ffffff

def z157 : W := mkw 0x0040202800121200 0x00010080a0004848 0x81c0e038803e3e36 0xde070380e200f8f8

def z158 : W := mkw 0xec00db0012002400 0x23b0036c00480090 0xfe00ffc0be003e06 0xeff803ff02f800f8

def z159 : W := mkw 0x0800db4012402d84 0x2020036d004900b6 0x0000ffc000003fc7 0x080003ff000000ff

def z160 : W := mkw 0x188a4c1000000000 0x0862293040000000 0x380f0e0000000000 0x20e03c3800000000

def z161 : W := mkw 0xfffefdb6c0000901 0x7bfffbf6db000024 0xffffffffc0003fc7 0xffffffffff0000ff

def z162 : W := mkw 0xed20db40db492d84 0x23b4836d036d24b6 0xfff0ffc0ffffffff 0xffffc3ff03ffffff

def z163 : W := mkw 0xc160b025c00b4b48 0x130582c097002d2d 0xc1f0f007c00fcfdb 0x4307c3c01f003f3f

def z164 : W := mkw 0x0040b02400020b08 0x100102c09000082c 0x0000e00000000e02 0x0000038000000038

def z165 : W := mkw 0x0000024010402080 0x0000000900410082 0x0000000071c031c5 0x0400000001c700c7

def z166 : W := mkw 0x0a174edb32f0f4c0 0x84285d3b6ccbc3d3 0xfe3ffffffff1ffef 0xfff8ffffffffc7ff

def z167 : W := mkw 0x2c004b40db402d84 0x20b0012d036d00b6 0x3e000fc0ffc03fc7 0x24f8003f03ff00ff

def z168 : W := mkw 0x18cb6e39f63f7f58 0x0c632db8e7d8fdfd 0xb9cfee38fe3fffff 0xfee73fb8e3f8ffff

def z169 : W := mkw 0x18c8682006060610 0x086321a080181818 0xb9c0e0008e0e0e12 0x42e7038002383838

def z170 : W := mkw 0xec40fb68db523f84 0x23b103eda36d48fe 0xffc0fff8fffe3ff7 0xffff03ffe3fff8ff

def z171 : W := mkw 0x18ca6c3000000000 0x086329b0c0000000 0xb9cfee3800000000 0xfae73fb8e0000000

def z172 : W := mkw 0xf7fd202dedbfd24a 0x53dff480b7b6ff49 0xffff003fffffc038 0xf7fffc00ffffff00

def z173 : W := mkw 0x004224b600000001 0x18010892d8000000 0x0000003f00000000 0x00000000fc000000

def z174 : W := mkw 0x00010249fdfdf0c2 0x8400040927f7f7c3 0x00000000fffff1fd 0x0400000003ffffc7

def z175 : W := mkw 0xffffffbe36363611 0x7ffffffef8d8d8d8 0xffffffffbe3e3e36 0xfffffffffef8f8f8

def z176 : W := mkw 0xffffff78ffffbf96 0x6ffffffde3fffefe 0xfffffff8ffffffff 0xffffffffe3ffffff

def z177 : W := mkw 0xec00d940c9400984 0x23b0036503250026 0xfe00ffc041c001c1 0xebf803ff01070007

def z178 : W := mkw 0xc1200009c01b5b48 0x0304800027006d6d 0xc1f00000c03fffff 0xd707c0000300ffff

def z179 : W := mkw 0x1adf6efb36f6f6d0 0x8c6b7dbbecdbdbdb 0xffffffffffffffff 0xffffffffffffffff

def z180 : W := mkw 0xffffffff36f6f6d1 0xfffffffffcdbdbdb 0xffffffffffffffff 0xffffffffffffffff

def z181 : W := mkw 0xfffffffffbf0fdc5 0xffffffffffefc3f7 0xfffffffffff1ffef 0xffffffffffffc7ff

def z182 : W := mkw 0xffffffff30f0f0c1 0xfffffffffcc3c3c3 0xffffffff71f1f1ed 0xfffffffffdc7c7c7

def z183 : W := mkw 0xc960fa2dd21b7f48 0x132583e8b7486dfd 0xf9f0fe3ffe3fffff 0xffe7c3f8fff8ffff

def z184 : W := mkw 0xfffefdbfc01b5b49 0x7bfffbf6ff006d6d 0xffffffffc03fffff 0xffffffffff00ffff

def z185 : W := mkw 0xc1209004c0090908 0x1304824013002424 0x0000000000000000 0x0000000000000000

def z186 : W := mkw 0x0842fe3d12127f58 0x1c210bf8f44849fd 0x0000fe3f00003fc7 0x080003f8fc0000ff

def z187 : W := mkw 0x188b4e1036242410 0x0c622d3840d89090 0xb9cf0e00be3e0030 0xf6e73c3802f8f800

def z188 : W := mkw 0xed60f92dcb1b5f4c 0x33b583e4b72c6d7d 0xf9f0f03fce3fffff 0xdfe7c3c0ff38ffff

def z189 : W := mkw 0xfdeafdb600000001 0x7bf7abf6d8000000 0xb9c0ffff00000000 0x4ae703fffc000000

def z190 : W := mkw 0xfffeffb612002401 0x7bfffbfed8480090 0xffffffffbe003e06 0xfffffffffef800f8

def z191 : W := mkw 0xec00db401b402484 0x23b0036d006d0092 0xfe00ffc03fc00000 0xebf803ff00ff0000

def z192 : W := mkw 0x13fd202d24bfd24a 0x504ff480b492ff49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z193 : W := mkw 0x00000249105070c0 0x84000009244141c3 0x00000000000031c5 0x00000000000000c7

def z194 : W := mkw 0x0001020830303000 0x0400040820c0c0c0 0x0000000030303024 0x0400000000c0c0c0

def z195 : W := mkw 0x18cb6c3024240000 0x08632db0c0909000 0xb9cfee38be3e0030 0xfee73fb8e2f8f800

def z196 : W := mkw 0xfffcf9a600000001 0x7bfff3e698000000 0xfff0f1c700000000 0x43ffc3c71c000000

def z197 : W := mkw 0xe5200000c9090000 0x0394800003242400 0xfff00000ffffc038 0xf7ffc00003ffff00

def z198 : W := mkw 0x18ca6c3800121200 0x086329b0e0004848 0xb9cfee38803e3e36 0xfee73fb8e200f8f8

def z199 : W := mkw 0xe560b02dc91b5b48 0x139582c0b7246d6d 0xfff0f03fffffffff 0xffffc3c0ffffffff

def z200 : W := mkw 0x0a17dfdb32f0fdc4 0xa4285f7f6ccbc3f7 0x463fffff71f1ffef 0xbd18fffffdc7c7ff

def z201 : W := mkw 0x0002061810103000 0x04000818604040c0 0x00000e3800003004 0x08000038e00000c0

def z202 : W := mkw 0xfde8f924cb000d05 0x7bf7a3e4932c0034 0xb9c0e0008e000e02 0x42e7038002380038

def z203 : W := mkw 0xc1200000c0090000 0x0304800003002400 0x81c00000800e0010 0x4207000002003800

def z204 : W := mkw 0xe73706dbf9f9f0c2 0xc79cdc1b6fe7e7c3 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z205 : W := mkw 0xfffefdb6c9898003 0x7bfffbf6db262600 0xffffffff41c1c008 0xfbfffffffd070700

def z206 : W := mkw 0x08004a40db402d84 0x00200129036d00b6 0xb800ee00ffc03fc7 0xeee003b803ff00ff

def z207 : W := mkw 0x0215024030e0a080 0x0008540900c38282 0x463f1fc071f1f1ed 0xbd18fc7f01c7c7c7

def z208 : W := mkw 0x13fe24b600000001 0x584ff892d8000000 0x47ff1fff00000000 0xb91ffc7ffc000000

def z209 : W := mkw 0xc160b024c00b0b08 0x130582c093002c2c 0xc1f0e000c03fce3a 0xd707c3800300ff38

def z210 : W := mkw 0x13ff24be24361211 0x5c4ffc92f890d848 0x01ff003f003e0030 0x1007fc00fc00f800

def z211 : W := mkw 0x0000020010002000 0x0000000800400080 0x00000e0030003004 0xac00003800c000c0

def z212 : W := mkw 0xf7fd2028edbf9202 0x43dff480a3b6fe48 0xffffe038fffffe3e 0xffffff80e3fffff8

def z213 : W := mkw 0x0041222836363610 0x04010488a0d8d8d8 0x81c0e038be3e3e36 0xde070380e2f8f8f8

def z214 : W := mkw 0x0000000000000000 0x0000000000000000 0xb8000000be000000 0xe6e0000002f80000

def z215 : W := mkw 0x0334008600000001 0x500cd00218000000 0x0030000700000000 0x0000c0001c000000

def z216 : W := mkw 0x021706dbfbf0fdc4 0x84085c1b6fefc3f7 0x463f1ffffff1ffef 0xbd18fc7fffffc7ff

def z217 : W := mkw 0xffff6e3836363610 0x4ffffdb8e0d8d8d8 0xffffee38be3e3e36 0xffffffb8e2f8f8f8

def z218 : W := mkw 0xe734000000000000 0x439cd00000000000 0x4630000000000000 0x0118c00000000000

def z219 : W := mkw 0x0000914000400984 0x2000024500010026 0x000011c0000001c1 0x0000004700000007

def z220 : W := mkw 0x0002041000000000 0x0000081040000000 0x000f0e3800000000 0xb8003c38e0000000

def z221 : W := mkw 0x11eb243d243f5258 0x1c47ac90f490fd49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z222 : W := mkw 0xed20db45db496dcc 0x33b4836d176d25b7 0xfe30ffc7ffc1ffcf 0xeff8c3ff1fff07ff

def z223 : W := mkw 0xffbd4a00ffada402 0x43fef52803feb690 0xffffee00fffffe3e 0xffffffb803fffff8

def z224 : W := mkw 0x1adf6eba36363610 0x0c6b7dbae8d8d8d8 0xffffffffbe3e3e36 0xfffffffffef8f8f8

def z225 : W := mkw 0x10ca243000000000 0x08432890c0000000 0x01cf003800000000 0x10073c00e0000000

def z226 : W := mkw 0x2c00db401b402d84 0x20b0036d006d00b6 0x3e00ffc03fc03fc7 0x28f803ff00ff00ff

def z227 : W := mkw 0x18cb6e3936367650 0x0c632db8e4d8d9d9 0xf9fffe3ffe3fffff 0xffe7fff8fff8ffff

def z228 : W := mkw 0xc160b024c00b0b08 0x130582c093002c2c 0xc1f0f03f800e0e12 0xdb07c3c0fe003838

def z229 : W := mkw 0x0120000000090000 0x0004800000002400 0x01f00000003fc038 0x1007c0000000ff00

def z230 : W := mkw 0xfffefdb6c0090001 0x7bfffbf6db002400 0xffffffffc03fc038 0xffffffffff00ff00

def z231 : W := mkw 0xec00d900cb000d04 0x23b00364032c0034 0xfe00e000ffc00e02 0xe7f8038003ff0038

def z232 : W := mkw 0x0040202800121200 0x00010080a0004848 0x0000e03800003e06 0x08000380e00000f8

def z233 : W := mkw 0x00000000cd0d0002 0x0000000003343400 0x000000008e0e0010 0x0000000002383800

def z234 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0x7e001fc07fc001c1 0x21f8007f01ff0007

def z235 : W := mkw 0xe7340000c9898002 0x439cd00003262600 0xc7f00000c1ffc038 0xd71fc0000307ff00

def z236 : W := mkw 0x3c88490000000001 0x68f2212400000000 0x3800000000000000 0x00e0000000000000

def z237 : W := mkw 0x369d00002da48002 0x40da740000b69200 0x3e0f00003fc00000 0x20f83c0000ff0000

def z238 : W := mkw 0xe4010000edad8002 0x0390040003b6b600 0xfe000000ffffc038 0xe7f8000003ffff00

def z239 : W := mkw 0xc163b63df03b7b48 0x17058ed8f7c0eded 0xc1fffe3ff03fffff 0xff07fff8ffc0ffff

def z240 : W := mkw 0xe4009100c9000904 0x2390024403240024 0x0000000000000000 0x0000000000000000

def z241 : W := mkw 0xec00db00db002d04 0x23b0036c036c00b4 0xb800ee00be003e06 0xeee003b802f800f8

def z242 : W := mkw 0x0160202d001b5248 0x10058080b4006d49 0x01f0003f003fc038 0x1007c000fc00ff00

def z243 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0x41f0103f403fc1f9 0x1107c040fd00ff07

def z244 : W := mkw 0xfccb6e38ff363610 0x0ff32db8e3fcd8d8 0xffcfee38fffe3e36 0xffff3fb8e3fff8f8

def z245 : W := mkw 0x0003061830303000 0x04000c1860c0c0c0 0x000f0e3830303024 0xbc003c38e0c0c0c0

def z246 : W := mkw 0x000206db105070c0 0x8400081b6c4141c3 0x40301fff4031f1ed 0x9d00c07ffd00c7c7

def z247 : W := mkw 0x0842fff612402d85 0x38210bffd84900b6 0x0000ffff00003fc7 0x080003fffc0000ff

def z248 : W := mkw 0x1adf6e3836b6b610 0x0c6b7db8e0dadad8 0xffffee38fffffe3e 0xffffffb8e3fffff8

def z249 : W := mkw 0x18c9682026260610 0x086325a080989818 0xb9cfe000be3e0e32 0xf6e73f8002f8f838

def z250 : W := mkw 0xe734918600000001 0x739cd24618000000 0x463011c700000000 0x0118c0471c000000

def z251 : W := mkw 0xf7bd9186edad8003 0x73def6461bb6b600 0xffff11c7ffffc038 0xf7fffc471fffff00

def z252 : W := mkw 0x0001024936f6f6d0 0x8400040924dbdbdb 0x00000000ffffffff 0x0400000003ffffff

def z253 : W := mkw 0xef76fdb600000001 0x7bbddbf6d8000000 0x4630ffff00000000 0x0918c3fffc000000

def z254 : W := mkw 0xfffffdb62da48003 0x7bfffff6d8b69200 0xffffffff3fc00000 0xfbfffffffcff0000

def z255 : W := mkw 0x3ffe6db600000001 0x78fff9b6d8000000 0x3fff0fff00000000 0x30fffc3ffc000000

def z256 : W := mkw 0xed60f92400000000 0x33b583e490000000 0xfff0ffff00000000 0xfbffc3fffc000000

def z257 : W := mkw 0xc33706dbf0f9f0c0 0x870cdc1b6fc3e7c3 0xc7ff1ffff1fff1fd 0xff1ffc7fffc7ffc7

def z258 : W := mkw 0xffbedd9600000001 0x7bfefb7658000000 0x7e3f1fc700000000 0x21f8fc7f1c000000

def z259 : W := mkw 0x0160202400000000 0x1005808090000000 0x01f0003f00000000 0x1007c000fc000000

def z260 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0x01cfee38003e3e36 0x18073fb8e000f8f8

def z261 : W := mkw 0xfffefdf700c0c0c1 0xfbfffbf7dc030303 0xffffffff41c1c1c9 0xfbfffffffd070707

def z262 : W := mkw 0x0001020036242410 0x0400040800d89090 0x000000003e000000 0x0000000000f80000

def z263 : W := mkw 0x3e9d4b403fe4a486 0x60fa752d00ff9292 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z264 : W := mkw 0x18cb6e38ffbfb612 0x0c632db8e3fefed8 0xb9cfee38fffffe3e 0xfee73fb8e3fffff8

def z265 : W := mkw 0xd9eafc3400000000 0x1b67abf0d0000000 0xf9fffe3f00000000 0xfbe7fff8fc000000

def z266 : W := mkw 0xc161b22df63f7f58 0x170586c8b7d8fdfd 0xc1f0f03ffe3fffff 0xdf07c3c0fff8ffff

def z267 : W := mkw 0xc33490c7c0c9c9c8 0x930cd2431f032727 0x463011c741c1c1c9 0x0118c0471d070707

def z268 : W := mkw 0x025726fb30f2f2c0 0x84095c9becc3cbcb 0xc7fffffff1ffffff 0xff1fffffffc7ffff

def z269 : W := mkw 0xfffffffeff763f95 0x7ffffffffbfdd8fe 0xfffffffffffe3ff7 0xfffffffffffff8ff

def z270 : W := mkw 0xf7bf06db30f0f0c0 0xc7defc1b6cc3c3c3 0xffff1fff71f1f1ed 0xfffffc7ffdc7c7c7

def z271 : W := mkw 0x08426efb125276d0 0x8c2109bbec4949db 0x0000ffff00003fc7 0x080003fffc0000ff

def z272 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0x81f0e03f803fce3a 0x5207c380fe00ff38

def z273 : W := mkw 0x0040202800121200 0x00010080a0004848 0x01c00038003e0030 0x10070000e000f800

def z274 : W := mkw 0xfffdfb6dffffffce 0x73fff7edb7ffffff 0xffffffffffffffff 0xffffffffffffffff

def z275 : W := mkw 0x0215000020a08000 0x0008540000828200 0x060f000031c00000 0x20183c0000c70000

def z276 : W := mkw 0xec01db49fbf0fdc4 0xa7b0076d27efc3f7 0xfe00ffc0fff1ffef 0xeff803ff03ffc7ff

def z277 : W := mkw 0x13ff243824bf9212 0x4c4ffc90e092fe48 0x01ff0038003fc038 0x1007fc00e000ff00

def z278 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0x003f003f71f1f1ed 0x1400fc00fdc7c7c7

def z279 : W := mkw 0x1888480006040410 0x0862212000181010 0x380000000e000000 0x00e0000000380000

def z280 : W := mkw 0x18cafdb600000001 0x38632bf6d8000000 0xb9cfffff00000000 0xfae73ffffc000000

def z281 : W := mkw 0x188b4e1836363610 0x0c622d3860d8d8d8 0x380f0e00be3e3e36 0x24e03c3802f8f8f8

def z282 : W := mkw 0xc962fdbfc01b5b49 0x3b258bf6ff006d6d 0xc1f0ffffc03fffff 0xdf07c3ffff00ffff

def z283 : W := mkw 0x0334000000898002 0x400cd00000022600 0x003000000001c008 0x0000c00000000700

def z284 : W := mkw 0x3e9f4e103fa4a412 0x4cfa7d3840fe9290 0x3e0f0e003fc00000 0x20f83c3800ff0000

def z285 : W := mkw 0xec42ff78db523f94 0x2fb10bfde36d48fe 0xfe00fff8ffc03fc7 0xeff803ffe3ff00ff

def z286 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xbfcfefc000000000 0x62ff3fbf00000000

def z287 : W := mkw 0xc0009009c0105940 0x0300024027004165 0xc030f03fc031ffef 0xdf00c3c0ff00c7ff

def z288 : W := mkw 0xfde86820cf0f0612 0x4bf7a1a0833c3c18 0xb9c0e0008e0e0e12 0x42e7038002383838

def z289 : W := mkw 0xed60fb64db402d84 0x33b583ed936d00b6 0xfff0ffffffc03fc7 0xffffc3ffffff00ff

def z290 : W := mkw 0xfde8f924cd0d0003 0x7bf7a3e493343400 0xb9c0e0008e0e0010 0x42e7038002383800

def z291 : W := mkw 0x3ccb6f783f763694 0x2cf32dbde0fdd8da 0xbfcfeff8bffe3e36 0xfeff3fbfe2fff8f8

def z292 : W := mkw 0x3e9f4fd230e0a081 0xecfa7d3f48c38282 0x3e0f0fc031c00000 0x20f83c3f00c70000

def z293 : W := mkw 0x021502cb30f0f0c0 0x8408540b2cc3c3c3 0x463011c771f1f1ed 0x0518c0471dc7c7c7

def z294 : W := mkw 0xf7bd0009edbfdb4a 0x43def40027b6ff6d 0xffff0000ffffffff 0xf7fffc0003ffffff

def z295 : W := mkw 0xe7349187c0094949 0x739cd2461f002525 0x463011c74001c1c9 0x0118c0471d000707

def z296 : W := mkw 0x00010249fbf0fdc4 0x8400040927efc3f7 0x00000000fff1ffef 0x0400000003ffc7ff

def z297 : W := mkw 0xe7350000e9a98002 0x439cd40003a6a600 0x463f000071f1c028 0xb518fc0001c7c700

def z298 : W := mkw 0x0042b6ff10527bc8 0x94010adbfc4149ef 0x0000ffff00003fc7 0x080003fffc0000ff

def z299 : W := mkw 0xfde8f92dc01b5b49 0x7bf7a3e4b7006d6d 0xf9f0f03fc03fffff 0xdfe7c3c0ff00ffff

def z300 : W := mkw 0xc040b02dc0125b48 0x130102c0b700496d 0xc000f03fc0003fc7 0xcf0003c0ff0000ff

def z301 : W := mkw 0xf5a90000ed2d0002 0x43d6a40003b4b400 0xb9cf0000be3e0030 0xf6e73c0002f8f800

def z302 : W := mkw 0x021704db20f0d0c0 0x84085c136c83c343 0x463f11ff41f1c1e9 0x1118fc47fd07c707

def z303 : W := mkw 0x00000000c9898002 0x0000000003262600 0x0000000041c1c008 0x0000000001070700

def z304 : W := mkw 0xc160b02c00121200 0x130582c0b0004848 0xc1f0f03f803e3e36 0xdf07c3c0fe00f8f8

def z305 : W := mkw 0x1adf6efa36f6b690 0x8c6b7dbbe8dbdada 0xbfcfeff8bffe3e36 0xfeff3fbfe2fff8f8

def z306 : W := mkw 0xfffffe3dffbfff5a 0x5ffffff8f7fefffd 0xfffffe3fffffffff 0xfffffff8ffffffff

def z307 : W := mkw 0xe5200000c9090002 0x4394800003242400 0x0000000000000000 0x0000000000000000

def z308 : W := mkw 0xee16dd9200000000 0x23b85b7648000000 0xfe3fffff00000000 0xfbf8fffffc000000

def z309 : W := mkw 0x0002049b00105040 0x840008126c004141 0x0000003f00000000 0x00000000fc000000

def z310 : W := mkw 0xe774b02dc99bdb4a 0x539dd2c0b7266f6d 0xc7f0f03fc1ffffff 0xdf1fc3c0ff07ffff

def z311 : W := mkw 0xf7bc0000c9000000 0x43def00003240000 0xffff0000ffc00000 0xf7fffc0003ff0000

def z312 : W := mkw 0x18c8682000000000 0x086321a080000000 0xb9c0e00000000000 0x42e7038000000000

def z313 : W := mkw 0xc1209005c0094948 0x1304824017002525 0xc030f007c001ffcf 0xcf00c3c01f0007ff

def z314 : W := mkw 0x2400000009000000 0x0090000000240000 0x3e0000003fc00000 0x20f8000000ff0000

def z315 : W := mkw 0x00000240db402d84 0x00000009036d00b6 0x46001fc0ffc03fc7 0xad18007f03ff00ff

def z316 : W := mkw 0xfdebff7dff7f7fdc 0x3ff7affdf7fdfdff 0xffffffffffffffff 0xffffffffffffffff

def z317 : W := mkw 0x021500c320e0c0c0 0x800854030c838303 0x463f11c771f1c1e9 0xb518fc471dc7c707

def z318 : W := mkw 0x08004b4012402484 0x2020012d00490092 0x00000fc000000000 0x0000003f00000000

def z319 : W := mkw 0xc160b02d001b5248 0x130582c0b4006d49 0xc1f0f03f003fc038 0xdb07c3c0fc00ff00

def z320 : W := mkw 0xffffffb636242411 0x7ffffffed8d89090 0xffffffff3e000000 0xfbfffffffcf80000

def z321 : W := mkw 0xfcc8f920cf060f14 0x2bf323e4833c183c 0xb9c0e0008e0e0e12 0x42e7038002383838

def z322 : W := mkw 0xfffefdbf00125b49 0x7bfffbf6fc00496d 0xffffffff00003fc7 0xfbfffffffc0000ff

def z323 : W := mkw 0x0001024030e0a080 0x8400040900c38282 0x0000000031c00000 0x0000000000c70000

def z324 : W := mkw 0x3c8b4f503f642494 0x2cf22d3d40fd9092 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z325 : W := mkw 0x0160202d001b5248 0x10058080b4006d49 0x81f0e03f803ffe3e 0xde07c380fe00fff8

def z326 : W := mkw 0x0000000900125b48 0x000000002400496d 0x0000000000003fc7 0x00000000000000ff

def z327 : W := mkw 0x0842fdbf00125b49 0x38210bf6fc00496d 0x0000ffff00003fc7 0x080003fffc0000ff

def z328 : W := mkw 0x0217049220a08000 0x00085c1248828200 0x463f1fff71f1c028 0xbd18fc7ffdc7c700

def z329 : W := mkw 0x0040202900125240 0x00010080a4004949 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z330 : W := mkw 0xc377b4bfe0bbdb48 0x970dded2ff82ef6d 0xc1fff03fc03fffff 0xdf07ffc0ff00ffff

def z331 : W := mkw 0x2c004b401b402484 0x20b0012d006d0092 0x3e000fc03fc00000 0x20f8003f00ff0000

def z332 : W := mkw 0xffbcdb40db402d84 0x63fef36d036d00b6 0xffffffc0ffc03fc7 0xffffffff03ff00ff

def z333 : W := mkw 0x08004a4012402480 0x0020012900490092 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z334 : W := mkw 0xfffffdbf20b0d041 0xfffffff6fc82c341 0xffffffff0031c028 0xfbfffffffc00c700

def z335 : W := mkw 0xec00d900c0000900 0x23b0036403000024 0xfe00ffc0c0003fc7 0xeff803ff030000ff

def z336 : W := mkw 0x021706d230e0a080 0x84085c1b48c38282 0x060f0fc031c00000 0x20183c3f00c70000

def z337 : W := mkw 0x08014a0836363610 0x0420052820d8d8d8 0xb800ee00be3e3e36 0xeee003b802f8f8f8

def z338 : W := mkw 0x0040b02dc01b5b48 0x100102c0b7006d6d 0x0000f03fc03fffff 0x0c0003c0ff00ffff

def z339 : W := mkw 0xe4009140c9400984 0x2390024503250026 0xfe0011c0ffc001c1 0xe7f8004703ff0007

def z340 : W := mkw 0xffbfdfdbfffdfdc6 0xe7feff7f6ffff7f7 0xffffffffffffffff 0xffffffffffffffff

def z341 : W := mkw 0xf5e8b02dcd1f5b4a 0x53d7a2c0b7347d6d 0xf9f0f03fce3fffff 0xdfe7c3c0ff38ffff

def z342 : W := mkw 0xc120900400000000 0x1304824010000000 0x4030100700000000 0x0100c0401c000000

def z343 : W := mkw 0x0040b02d00125b48 0x100102c0b400496d 0x81c0f03f803e3ff7 0xde0703c0fe00f8ff

def z344 : W := mkw 0xef34db40dbc9ad86 0x63bcd36d036f26b6 0xfe30ffc0ffc1ffcf 0xeff8c3ff03ff07ff

def z345 : W := mkw 0xfde8f92400000001 0x7bf7a3e490000000 0xf9f0f03f00000000 0xdbe7c3c0fc000000

def z346 : W := mkw 0xee16dfd2db402d84 0x23b85b7f4b6d00b6 0xfe3fffffffc03fc7 0xfff8ffffffff00ff

def z347 : W := mkw 0xe400910000000000 0x2390024400000000 0x460011c000000000 0x0118004700000000

def z348 : W := mkw 0xf7fcb02dc01b5b48 0x53dff2c0b7006d6d 0xfffff03fc03fffff 0xffffffc0ff00ffff

def z349 : W := mkw 0xe7349186c9898003 0x739cd2461b262600 0x463011c741c1c008 0x0118c0471d070700

def z350 : W := mkw 0xf7bc0000c9898002 0x43def00003262600 0xffff000041c1c008 0xf3fffc0001070700

def z351 : W := mkw 0x0802dfdb12507dc4 0xa4200b7f6c4941f7 0x0000ffff00003fc7 0x080003fffc0000ff

def z352 : W := mkw 0xfffefdf6c9400985 0x7bfffbf7db250026 0xffffffff41c001c1 0xfbfffffffd070007

def z353 : W := mkw 0xc160b02d00125b48 0x130582c0b400496d 0xc1f0f03f00003fc7 0xdb07c3c0fc0000ff

def z354 : W := mkw 0xf7ff24b6edad8003 0x5bdffc92dbb6b600 0xffff003fffffc038 0xf7fffc00ffffff00

def z355 : W := mkw 0x188b4e1836343410 0x0c622d3860d8d0d0 0x380f0e383e303024 0xbce03c38e0f8c0c0

def z356 : W := mkw 0xc160b02400000000 0x130582c090000000 0x81c0e00000000000 0x4207038000000000

def z357 : W := mkw 0x18cb6efb367676d0 0x8c632dbbecd9d9db 0xb9cfffffbe3e3ff7 0xfee73ffffef8f8ff

def z358 : W := mkw 0xf7fdb024edaf8b0a 0x53dff6c093b6be2c 0xffffe000ffffce3a 0xf7ffff8003ffff38

def z359 : W := mkw 0xfffefdb6cb000d05 0x7bfffbf6db2c0034 0xffffffff8e000e02 0xfbfffffffe380038

def z360 : W := mkw 0xd9ebfe3c36363610 0x1f67aff8f0d8d8d8 0xf9fffe3fbe3e3e36 0xffe7fff8fef8f8f8

def z361 : W := mkw 0x0001024930f0f0c0 0x8400040924c3c3c3 0x4030103f71f1f1ed 0x9d00c040fdc7c7c7

def z362 : W := mkw 0x0215024930f0f0c0 0x8408540924c3c3c3 0x463f000071f1f1ed 0xb518fc0001c7c7c7

def z363 : W := mkw 0xf7bd0249fdfdf0c2 0xc7def40927f7f7c3 0xffff0000fffff1fd 0xf7fffc0003ffffc7

def z364 : W := mkw 0xc376b4b600000000 0x130ddad2d8000000 0xc7ffffff00000000 0xfb1ffffffc000000

def z365 : W := mkw 0xfffffff630e0a081 0xffffffffd8c38282 0xffffffff31c00000 0xfbfffffffcc70000

def z366 : W := mkw 0xfffffdb620a08001 0x7bfffff6d8828200 0xffffffff71f1c028 0xfffffffffdc7c700

def z367 : W := mkw 0x0000004100c0c0c0 0x8000000104030303 0x0000000041c1c1c9 0x0000000001070707

def z368 : W := mkw 0x0217061830b0b000 0x04085c1860c2c2c0 0x463f0e3871f1f02c 0xbd18fc38e1c7c7c0

def z369 : W := mkw 0x3e9e4d9200000001 0x68fa793648000000 0x7e3f1fff00000000 0xb9f8fc7ffc000000

def z370 : W := mkw 0xf7be049200000000 0x43def81248000000 0xffff1fff00000000 0xfbfffc7ffc000000

def z371 : W := mkw 0xec00db4012402d84 0x23b0036d004900b6 0xfe00ffc000003fc7 0xebf803ff000000ff

def z372 : W := mkw 0xe4000240db402d84 0x03900009036d00b6 0xfe000000ffc03fc7 0xe7f8000003ff00ff

def z373 : W := mkw 0xc160b26dd05b7bc8 0x130582c9b7416def 0xc7f0fffff1ffffff 0xff1fc3ffffc7ffff

def z374 : W := mkw 0xfffefff610402081 0x7bfffbffd8410082 0xffffffff71c031c5 0xfffffffffdc700c7

def z375 : W := mkw 0xc0009009c01b5b48 0x0300024027006d6d 0xc000f000c03fffff 0xcf0003c00300ffff

def z376 : W := mkw 0xfffefff61b402485 0x7bfffbffd86d0092 0xffffffff3fc00000 0xfbfffffffcff0000

def z377 : W := mkw 0x00010249f0fbfbc8 0x8400040927c3efef 0x00000000f1ffffff 0x0400000003c7ffff

def z378 : W := mkw 0x11a80000040d0002 0x4046a00000103400 0x01c00000000e0010 0x0007000000003800

def z379 : W := mkw 0x00000000c0000900 0x0000000003000024 0x00000000c0003fc7 0x04000000030000ff

def z380 : W := mkw 0x18cbfe3d36367f58 0x1c632ff8f4d8d9fd 0xb9cffe3fbe3e3ff7 0xfee73ff8fef8f8ff

def z381 : W := mkw 0xf7fcb02400000000 0x53dff2c090000000 0xfffff03f00000000 0xfbffffc0fc000000

def z382 : W := mkw 0xe73400c3c9c9c0c2 0xc39cd0030f272703 0x463011c741c1c1c9 0x0118c0471d070707

def z383 : W := mkw 0x00402029c01b5b48 0x00010080a7006d6d 0x81c0e038c03fffff 0xde070380e300ffff

def z384 : W := mkw 0x00000009001b5248 0x0000000024006d49 0x00000000003fc038 0x000000000000ff00

def z385 : W := mkw 0xf7bd00002da48002 0x43def40000b69200 0xffff00003fc00000 0xf3fffc0000ff0000

def z386 : W := mkw 0xf7bd000020a08000 0x43def40000828200 0xffff000071f1c028 0xf7fffc0001c7c700

def z387 : W := mkw 0x3ede6db200000001 0x68fb79b6c8000000 0xbfcfeff800000000 0xfaff3fbfe0000000

def z388 : W := mkw 0xe5209145c94949cc 0x3394824517252527 0x463011c741c1c1c9 0x0118c0471d070707

def z389 : W := mkw 0xdbfffefff6ffffd8 0x9f6ffffbffdbffff 0xffffffffffffffff 0xffffffffffffffff

def z390 : W := mkw 0xc120900dc0195948 0x1304824037006565 0x4030103f4031f1ed 0x9d00c040fd00c7c7

def z391 : W := mkw 0x0000900000000900 0x0000024000000024 0x0000f00000003fc7 0x080003c0000000ff

def z392 : W := mkw 0xee15db40fbe0ad84 0x23b8576d03ef82b6 0xfe3fffc0fff1ffef 0xfff8ffff03ffc7ff

def z393 : W := mkw 0x18cb6e3830303000 0x0c632db8e0c0c0c0 0xb9cfee3830303024 0xfee73fb8e0c0c0c0

def z394 : W := mkw 0x0001000920b0d040 0x840004002482c341 0x000000000031c028 0x000000000000c700

def z395 : W := mkw 0x021706da30f0b080 0x84085c1b68c3c2c2 0x060f0ff831f03024 0xbc183c3fe0c7c0c0

def z396 : W := mkw 0x2c004b401b402484 0x20b0012d006d0092 0x7e001fc07fc031c5 0xadf8007f01ff00c7

def z397 : W := mkw 0xe560b16dc95b5bcc 0x339582c5b7256d6f 0xc7f0f1ffc1ffffff 0xdf1fc3c7ff07ffff

def z398 : W := mkw 0x0000020812123610 0x04000008204848d8 0x0000000000003e06 0x00000000000000f8

def z399 : W := mkw 0x021400830080c040 0x800850020c020301 0x003000070001c008 0x0000c0001c000700

def z400 : W := mkw 0x0840f92400000001 0x382103e490000000 0x0000e00000000000 0x0000038000000000

def z401 : W := mkw 0x1bfe6cb600000001 0x586ff9b2d8000000 0xb9ffee3f00000000 0xfae7ffb8fc000000

def z402 : W := mkw 0x2e174fdb3bf0f4c4 0xa4b85d3f6cefc3d3 0x7e3f1fff7ff1f1ed 0xbdf8fc7ffdffc7c7

def z403 : W := mkw 0x369c000000000000 0x40da700000000000 0x3e0f000000000000 0x20f83c0000000000

def z404 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0x060f0fc071f1f1ed 0x24183c3f01c7c7c7

def z405 : W := mkw 0x000306db30f0f0c0 0x84000c1b6cc3c3c3 0x00001fff71f1f1ed 0x0c00007ffdc7c7c7

def z406 : W := mkw 0x02150000edad8002 0x0008540003b6b600 0x463f0000ffffc038 0xb518fc0003ffff00

def z407 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0x063f0fff31f1c028 0x3018fc3ffcc7c700

def z408 : W := mkw 0xec02dfdbdb507dc4 0xa7b00b7f6f6d41f7 0xfe00ffffffc03fc7 0xeff803ffffff00ff

def z409 : W := mkw 0xf5a90000edad8002 0x43d6a40003b6b600 0xb9c00000ffffc038 0x46e7000003ffff00

def z410 : W := mkw 0x0000004000400080 0x0000000100010002 0x460011c041c001c1 0x0118004701070007

def z411 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0x060f1fff31c031c5 0x28183c7ffcc700c7

def z412 : W := mkw 0x348800000d040002 0x40d2200000341000 0x380000000e000000 0x00e0000000380000

def z413 : W := mkw 0x13bd000024ad8002 0x404ef4000092b600 0x47ff000071ffc038 0xb51ffc0001c7ff00

def z414 : W := mkw 0x1089000024240000 0x0042240000909000 0x380f00003e000000 0x20e03c0000f80000

def z415 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0x39cf0e383e3e0030 0x30e73c38e0f8f800

def z416 : W := mkw 0xfe9edfd2db402d85 0x6bfa7b7f4b6d00b6 0xfe0fffc0ffc03fc7 0xeff83fff03ff00ff

def z417 : W := mkw 0x000206d210402080 0x8400081b48410082 0x00000fc000000000 0x0000003f00000000

def z418 : W := mkw 0x18cb6e7836763690 0x0c632db9e0d9d8da 0xffcffff8fffe3ff7 0xffff3fffe3fff8ff

def z419 : W := mkw 0x0000000000000000 0x0000000000000000 0x8000e00080003e06 0xce000380020000f8

def z420 : W := mkw 0x0040202d00125248 0x10010080b4004949 0x0000003f00000000 0x00000000fc000000

def z421 : W := mkw 0x0003041820301000 0x04000c106080c040 0x000f003800300020 0x10003c00e000c000

def z422 : W := mkw 0x0003061836363610 0x04000c1860d8d8d8 0x000f0e38be3e3e36 0xbc003c38e2f8f8f8

def z423 : W := mkw 0x08004a0012002400 0x0020012800480090 0x38000e003e000000 0x20e0003800f80000

def z424 : W := mkw 0xfffffdbe24361211 0x7ffffff6f890d848 0xffffffff003e0030 0xfbfffffffc00f800

def z425 : W := mkw 0x021706dbf0fbfbc8 0x84085c1b6fc3efef 0x463f1ffff1ffffff 0xbd18fc7fffc7ffff

def z426 : W := mkw 0xfedffffbfff6ffd4 0xaffb7fffefffdbff 0xffffffffffffffff 0xffffffffffffffff

def z427 : W := mkw 0xfdebff3c36363611 0x7ff7affcf0d8d8d8 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z428 : W := mkw 0x08436e3836363610 0x0c210db8e0d8d8d8 0x0000ee38be3e3e36 0x0c0003b8e2f8f8f8

def z429 : W := mkw 0xf7bf049bedbdd042 0xc7defc126fb6f741 0xffff003fffffc038 0xf7fffc00ffffff00

def z430 : W := mkw 0x0000000900105040 0x0000000024004141 0x000000004031f1ed 0x040000000100c7c7

def z431 : W := mkw 0xf69d0000eda48002 0x43da740003b69200 0xfe0f0000ffc00000 0xe7f83c0003ff0000

def z432 : W := mkw 0xfda8d900cf0d0d06 0x63f6a364033c3434 0xb9c0e0008e0e0e12 0x42e7038002383838

def z433 : W := mkw 0x00010009edbfdb4a 0x0000040027b6ff6d 0x00000000ffffffff 0x0400000003ffffff

def z434 : W := mkw 0x3edf6fba36363611 0x6cfb7dbee8d8d8d8 0xbfcfeff8be3e3e36 0xfeff3fbfe2f8f8f8

def z435 : W := mkw 0x0001000020200000 0x0000040000808000 0x000f000030300020 0xb4003c0000c0c000

def z436 : W := mkw 0x1088000004040000 0x0042200000101000 0xb9c000008e0e0010 0x42e7000002383800

def z437 : W := mkw 0x2c004b401b402484 0x20b0012d006d0092 0xbe00efc0bfc03e06 0xeef803bf02ff00f8

def z438 : W := mkw 0xf7bf0618fdbdb002 0x47defc1863f6f6c0 0xffff0e38fffff03c 0xfffffc38e3ffffc0

def z439 : W := mkw 0xfdeafd3400000001 0x7bf7abf4d0000000 0xb9cfee3800000000 0xfae73fb8e0000000

def z440 : W := mkw 0x129e049200000001 0x484a781248000000 0x000f000000000000 0x00003c0000000000

def z441 : W := mkw 0x1bff6e3836bfb612 0x4c6ffdb8e0dafed8 0xb9ffee38be3ffe3e 0xfee7ffb8e2f8fff8

def z442 : W := mkw 0x00000000cb000d04 0x00000000032c0034 0x000000008e000e02 0x0000000002380038

def z443 : W := mkw 0x10890000edad8002 0x0042240003b6b600 0xb9cf0000ffffc038 0xf6e73c0003ffff00

def z444 : W := mkw 0x18894a0036242400 0x0062252800d89090 0xb9cfee00be3e3e36 0xfee73fb802f8f8f8

def z445 : W := mkw 0x021606db105070c0 0x8408581b6c4141c3 0x463f1fff000031c5 0xb918fc7ffc0000c7

def z446 : W := mkw 0x18c86a2016062610 0x086321a880581898 0xb9c0ee00be0e3e16 0xeee703b802f838f8

def z447 : W := mkw 0xfffcf92400000001 0x7bfff3e490000000 0xffffe00000000000 0xf3ffff8000000000

def z448 : W := mkw 0xe73491c6c9400985 0x739cd2471b250026 0x463011c741c001c1 0x0118c0471d070007

def z449 : W := mkw 0x1089020836363610 0x0442240820d8d8d8 0xb9cf0000be3e3e36 0xf6e73c0002f8f8f8

def z450 : W := mkw 0xf5a80000cd0d0002 0x43d6a00003343400 0xf9f00000ce3fc038 0xd7e7c0000338ff00

def z451 : W := mkw 0xc376b4bfc01b5b48 0x130ddad2ff006d6d 0xc7ffffffc03fffff 0xff1fffffff00ffff

def z452 : W := mkw 0x2614018200000001 0x6098500608000000 0x060001c000000000 0x0018000700000000

def z453 : W := mkw 0x00000000c0090000 0x0000000003002400 0x00000000c03fc038 0x040000000300ff00

def z454 : W := mkw 0x08004a0012002400 0x0020012800480090 0x0000ee0000003e06 0x080003b8000000f8

def z455 : W := mkw 0x13bf06db34fdf0c2 0xc44efc1b6cd3f7c3 0x47ff1fff71fff1fd 0xbd1ffc7ffdc7ffc7

def z456 : W := mkw 0x0000000000000000 0x0000000000000000 0x81c00000803e0030 0xd60700000200f800

def z457 : W := mkw 0x08406a2812123600 0x002101a8a04848d8 0xb9c0ee38be3e3e36 0xfee703b8e2f8f8f8

def z458 : W := mkw 0xfe9edd9200000001 0x6bfa7b7648000000 0xfe0fffc000000000 0xebf83fff00000000

def z459 : W := mkw 0x129d000024a48000 0x004a740000929200 0xffff0000ffffc038 0xf7fffc0003ffff00

def z460 : W := mkw 0x10cb263834363210 0x0c432c98e0d0d8c8 0x01cf0e38303e3034 0xbc073c38e0c0f8c0

def z461 : W := mkw 0xc374b0efc0dbdbc8 0x930dd2c3bf036f6f 0xc7f0f1ffc1ffffff 0xdf1fc3c7ff07ffff

def z462 : W := mkw 0xfffefdb6cd0d0003 0x7bfffbf6db343400 0xffffffff8e0e0010 0xfbfffffffe383800

def z463 : W := mkw 0xfde8fb64db402d85 0x7bf7a3ed936d00b6 0xffc0ffc0ffc03fc7 0xefff03ff03ff00ff

def z464 : W := mkw 0xe73797df30f0f0c1 0xf79cde5f7cc3c3c3 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z465 : W := mkw 0x00000249db5b7fcc 0x00000009276d6dff 0x00000000ffffffff 0x0400000003ffffff

def z466 : W := mkw 0x19eb6e3d363f7658 0x1c67adb8f4d8fdd9 0xb9ffee3fbe3ffe3e 0xfee7ffb8fef8fff8

def z467 : W := mkw 0xed60fb64db4b2f8c 0x33b583ed936d2cbe 0xffc0ffc0ffce3fd7 0xefff03ff03ff38ff

def z468 : W := mkw 0x369f06d23de4a082 0xc4da7c1b48f79282 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z469 : W := mkw 0x0000020012002400 0x0000000800480090 0x00000000be003e06 0x0400000002f800f8

def z470 : W := mkw 0xf7feb5b600000001 0x7bdffad6d8000000 0x47ff11ff00000000 0x111ffc47fc000000

def z471 : W := mkw 0x0a57ffff30f0f0c1 0xbc295ffffcc3c3c3 0x463fffff71f1f1ed 0xbd18fffffdc7c7c7

def z472 : W := mkw 0xfffefdbe00121201 0x7bfffbf6f8004848 0xffffffff803e3e36 0xfffffffffe00f8f8

def z473 : W := mkw 0x0000918600000001 0x3000024618000000 0x000011c700000000 0x000000471c000000

def z474 : W := mkw 0x0003065930f0f0c0 0x84000c1964c3c3c3 0x000f0e3871f1f1ed 0xbc003c38e1c7c7c7

def z475 : W := mkw 0xffbe4d9200000001 0x6bfef93648000000 0xffff0fc000000000 0xf3fffc3f00000000

def z476 : W := mkw 0x0214000000808000 0x0008500000020200 0x4630000041c1c008 0x0118c00001070700

def z477 : W := mkw 0x0842ff7812523f94 0x2c210bfde04948fe 0x0000fff800003fc7 0x080003ffe00000ff

def z478 : W := mkw 0xc160b024c0000900 0x130582c093000024 0xc1f0f03fc0003fc7 0xdf07c3c0ff0000ff

def z479 : W := mkw 0xef34d98600000001 0x73bcd36618000000 0xfe30ffc700000000 0xebf8c3ff1c000000

def z480 : W := mkw 0x00000000c9000000 0x0000000003240000 0x00000000ffc00000 0x0400000003ff0000

def z481 : W := mkw 0x0217049b20b0d040 0x84085c126c82c341 0x463f003f71f1c028 0xb518fc00fdc7c700

def z482 : W := mkw 0xf7bd9140eded8986 0x63def64503b7b626 0xffff11c0ffffc1f9 0xf7fffc4703ffff07

def z483 : W := mkw 0x0040b02400000000 0x100102c090000000 0x0000f03f00000000 0x080003c0fc000000

def z484 : W := mkw 0xf5a80000cd0d0002 0x43d6a00003343400 0xffc00000ffce0010 0xe7ff000003ff3800

def z485 : W := mkw 0xe774b1afc01b5b49 0x739dd2c6bf006d6d 0xc7f0f1ffc03fffff 0xdf1fc3c7ff00ffff

def z486 : W := mkw 0xc960fb6dd25b7fcc 0x332583edb7496dff 0xc1f0ffffc03fffff 0xdf07c3ffff00ffff

def z487 : W := mkw 0x0001024930f0f0c0 0x8400040924c3c3c3 0x46001fc071f1f1ed 0xad18007f01c7c7c7

def z488 : W := mkw 0xc962fe3dd21b7f58 0x1f258bf8f7486dfd 0xc1f0fe3fc03fffff 0xdf07c3f8ff00ffff

def z489 : W := mkw 0xc21796dbf0f0f9c0 0x87085e5b6fc3c3e7 0xc63ffffff1f1ffef 0xff18ffffffc7c7ff

def z490 : W := mkw 0xc1210000edad8002 0x0304840003b6b600 0xc1f00000ffffc038 0xd707c00003ffff00

def z491 : W := mkw 0xfffd6820efaf8612 0x4bfff5a083bebe18 0xffffe000ffffce3a 0xf7ffff8003ffff38

def z492 : W := mkw 0x129f06db34f4f0c0 0x844a7c1b6cd3d3c3 0xffff1ffffffff1fd 0xfffffc7fffffffc7

def z493 : W := mkw 0x18c8682806161610 0x086321a0a0185858 0xb9c0e0388e3e3e36 0xdee70380e238f8f8

def z494 : W := mkw 0xee17dfd2fbe0ad84 0xa7b85f7f4bef82b6 0xfe0fffc0ffc03fc7 0xeff83fff03ff00ff

def z495 : W := mkw 0xe61491c3c9c0c9c4 0xa39852470f270327 0x463011c741c1c1c9 0x0118c0471d070707

def z496 : W := mkw 0x00010208ffbfb612 0x0400040823fefed8 0x00000000fffffe3e 0x0400000003fffff8

def z497 : W := mkw 0x3e9f4fdb30f0f0c1 0xecfa7d3f6cc3c3c3 0x7e3f1fff71f1f1ed 0xbdf8fc7ffdc7c7c7

def z498 : W := mkw 0xd3feb4bfc01b5b49 0x5b4ffad2ff006d6d 0xc1fff03fc03fffff 0xdf07ffc0ff00ffff

def z499 : W := mkw 0xd9e8f824c60f0f18 0x1b67a3e093183c3c 0xb9c0e0008e0e0e12 0x42e7038002383838

def z500 : W := mkw 0x2c00490000000000 0x20b0012400000000 0x3e000fc000000000 0x20f8003f00000000

def z501 : W := mkw 0x369d00002da48002 0x40da740000b69200 0x7e3f00007ff1c028 0xb5f8fc0001ffc700

def z502 : W := mkw 0x0215000020a08000 0x0008540000828200 0x003f00000031c028 0x1000fc000000c700

def z503 : W := mkw 0xfde8f92400000001 0x7bf7a3e490000000 0xffc0ffc000000000 0xebff03ff00000000

def z504 : W := mkw 0x108b061834343000 0x04422c1860d0d0c0 0xb9cf0e38be3e3034 0xfee73c38e2f8f8c0

def z505 : W := mkw 0xffffffbff63f7f59 0x7ffffffeffd8fdfd 0xfffffffffe3fffff 0xfffffffffff8ffff

def z506 : W := mkw 0xef34dbc6db402d85 0x73bcd36f1b6d00b6 0xfe30ffc7ffc03fc7 0xeff8c3ff1fff00ff

def z507 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z508 : W := mkw 0xc800da00d2002d00 0x03200368034800b4 0xf800fe00fe003fc7 0xefe003f803f800ff

def z509 : W := mkw 0x021400cb00d0d0c0 0x800850032c034343 0x463011ff41f1f1ed 0x9d18c047fd07c7c7

def z510 : W := mkw 0x0000024012402d84 0x00000009004900b6 0x0000000000003fc7 0x00000000000000ff

def z511 : W := mkw 0x00000249105070c0 0x00000009244141c3 0x46301fff71f1f1ed 0xbd18c07ffdc7c7c7

def z512 : W := mkw 0xfffefdb606060611 0x7bfffbf6d8181818 0xffffffff8e0e0e12 0xfbfffffffe383838

def z513 : W := mkw 0xfffefdbf00105041 0x7bfffbf6fc004141 0xffffffff4031f1ed 0xfffffffffd00c7c7

def z514 : W := mkw 0xc0009240d0402980 0x03000249034100a6 0xc600ffc0f1c03fc7 0xef1803ff03c700ff

def z515 : W := mkw 0xfffeffff105070c1 0xfffffbfffc4141c3 0xffffffff000031c5 0xfbfffffffc0000c7

def z516 : W := mkw 0x00000040c9400984 0x0000000103250026 0x0000000041c001c1 0x0000000001070007

def z517 : W := mkw 0x10cb263836363610 0x0c432c98e0d8d8d8 0x01cf0038be3e3e36 0x14073c00e2f8f8f8

def z518 : W := mkw 0xf7bc0000cd0d0002 0x43def00003343400 0xffff00008e0e0010 0xf3fffc0002383800

def z519 : W := mkw 0xec00d90000000000 0x23b0036400000000 0xb800e00000000000 0x42e0038000000000

def z520 : W := mkw 0xfccaff70db402d84 0x2bf32bfdc36d00b6 0xffcffff8ffc03fc7 0xffff3fffe3ff00ff

def z521 : W := mkw 0x0217049b20b0d040 0x84085c126c82c341 0x403f103f4031f1ed 0x9d00fc40fd00c7c7

def z522 : W := mkw 0xfffffff6ffedad87 0x7bffffffdbffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z523 : W := mkw 0xe4009340d9402984 0x2390024d036500a6 0x46001fc071c031c5 0xad18007f01c700c7

def z524 : W := mkw 0x0003061930307040 0x04000c1864c0c1c1 0x403f1e3f7031f1ed 0xbd00fc78fdc0c7c7

def z525 : W := mkw 0xc040b028c0121b00 0x030102c0a300486c 0xc1c0f038c03e3ff7 0xdf0703c0e300f8ff

def z526 : W := mkw 0xe7350000edad8002 0x439cd40003b6b600 0x46300000ffffc038 0x0518c00003ffff00

def z527 : W := mkw 0xc3350000e0a98000 0x030cd4000382a600 0xc7ff0000f1ffc038 0xf71ffc0003c7ff00

def z528 : W := mkw 0x0a56fdb600000001 0x38295bf6d8000000 0x463fffff00000000 0xb918fffffc000000

def z529 : W := mkw 0x0040202000000000 0x0001008080000000 0x81c0e03800000000 0xda070380e0000000

def z530 : W := mkw 0x13bd000024ad8002 0x404ef4000092b600 0xb9ff0000be3fc038 0xf6e7fc0002f8ff00

def z531 : W := mkw 0xc962fdb600000001 0x3b258bf6d8000000 0xc1f0ffff00000000 0xdb07c3fffc000000

def z532 : W := mkw 0xf4890000ed240000 0x03d2240003b49000 0xffcf0000fffe0030 0xf7ff3c0003fff800

def z533 : W := mkw 0xfffffdb624240001 0x7bfffff6d8909000 0xffffffffbe3e0030 0xfffffffffef8f800

def z534 : W := mkw 0x18cb6e3036262610 0x0c632db8c0d89898 0xb9cfee00be0e0e12 0x62e73fb802f83838

def z535 : W := mkw 0x0160202d001b5248 0x10058080b4006d49 0x41f0103f403ff1fd 0x9d07c040fd00ffc7

def z536 : W := mkw 0x13ff24bf20b0d041 0xdc4ffc92fc82c341 0x01ff003f0031c028 0x1007fc00fc00c700

def z537 : W := mkw 0x0001000024ad8002 0x000004000092b600 0x00000000003fc038 0x000000000000ff00

def z538 : W := mkw 0xc1209000c0090900 0x0304824003002424 0xc1f0f000c03fffff 0xdf07c3c00300ffff

def z539 : W := mkw 0x0216049200000000 0x0008581248000000 0x003f003f00000000 0x1000fc00fc000000

def z540 : W := mkw 0xffffffbeffbfb613 0x7ffffffefbfefed8 0xfffffffffffffe3e 0xfffffffffffffff8

def z541 : W := mkw 0x13fe24bf001b5249 0x584ff892fc006d49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z542 : W := mkw 0xf7bc0000c0090000 0x43def00003002400 0xffff0000c03fc038 0xf7fffc000300ff00

def z543 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0x4030f03f4001ffcf 0x0900c3c0fd0007ff

def z544 : W := mkw 0xffbcd90000000000 0x63fef36400000000 0xffffffc000000000 0xfbffffff00000000

def z545 : W := mkw 0xf7bd0009edbdd042 0x43def40027b6f741 0xffff103ffffff1fd 0xfffffc40ffffffc7

def z546 : W := mkw 0x0120000500094048 0x1004800014002501 0x003000070001c008 0x0000c0001c000700

def z547 : W := mkw 0x037726ff30fbf2c8 0x940ddc9bfcc3efcb 0x47ff1fff71fff1fd 0xbd1ffc7ffdc7ffc7

def z548 : W := mkw 0xee14dbc3dbc0edc4 0xa3b8536f0f6f03b7 0xfe30ffc7ffc1ffcf 0xeff8c3ff1fff07ff

def z549 : W := mkw 0x10c8202004060210 0x0843208080101808 0x01c00000000e0010 0x0007000000003800

def z550 : W := mkw 0xfffe6c3000000000 0x4bfff9b0c0000000 0xffffee3800000000 0xfbffffb8e0000000

def z551 : W := mkw 0xc160b024c00b0b08 0x130582c093002c2c 0xc1c0f000c00e3fd7 0xcf0703c0030038ff

def z552 : W := mkw 0xfffeffffdb5b7fcd 0x7bfffbffff6d6dff 0xffffffffffffffff 0xffffffffffffffff

def z553 : W := mkw 0xffff6efbfffff6d2 0xcffffdbbefffffdb 0xffffffffffffffff 0xffffffffffffffff

def z554 : W := mkw 0x0214008200000000 0x0008500208000000 0x463011c700000000 0x0118c0471c000000

def z555 : W := mkw 0x18c96a2836363610 0x0c6325a8a0d8d8d8 0xb9c0e000be3e3e36 0x46e7038002f8f8f8

def z556 : W := mkw 0xec01db40ffedad86 0x23b0076d03ffb6b6 0xfe00ffc0ffffffff 0xeff803ff03ffffff

def z557 : W := mkw 0xe520910400000001 0x7394824410000000 0x0000000000000000 0x0000000000000000

def z558 : W := mkw 0xc161b26df0fbfbc8 0x970586c9b7c3efef 0xc1f0f03ff1ffffff 0xdf07c3c0ffc7ffff

def z559 : W := mkw 0x0000900500004948 0x1000024014000125 0x00001007000001c1 0x000000401c000007

def z560 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0x47ff000041ffc038 0x111ffc000107ff00

def z561 : W := mkw 0xed60f924cb0b0f0c 0x33b583e4932c2c3c 0xb9c0e0008e0e0e12 0x42e7038002383838

def z562 : W := mkw 0x0840fb6d12527fcc 0x302103edb44949ff 0x0000ffff00003fc7 0x080003fffc0000ff

def z563 : W := mkw 0x000100002da48002 0x0000040000b69200 0x000000003fc00000 0x0000000000ff0000

def z564 : W := mkw 0x369d00002da48002 0x40da740000b69200 0xbfcf0000bffe0030 0xf6ff3c0002fff800

def z565 : W := mkw 0x18cbff7836763f94 0x2c632ffde0d9d8fe 0xb9cffff8be3e3ff7 0xfee73fffe2f8f8ff

def z566 : W := mkw 0xfcc8fb60df462f94 0x2bf323ed837d18be 0xffc0ffc0ffce3fd7 0xefff03ff03ff38ff

def z567 : W := mkw 0x0000000000000000 0x0000000000000000 0x4600000071c00000 0xa518000001c70000

def z568 : W := mkw 0xc0000000c0000000 0x0300000003000000 0xc0000000c0000000 0xc700000003000000

def z569 : W := mkw 0x021706d230e0a080 0x84085c1b48c38282 0x463f0fc071f1c028 0xb518fc3f01c7c700

def z570 : W := mkw 0xe61706dbf9f0f0c0 0x87985c1b6fe7c3c3 0xfe3f1ffffff1f1ed 0xfff8fc7fffffc7c7

def z571 : W := mkw 0xf7bd00c3ededc0c2 0xc3def4030fb7b703 0xffff11c7ffffc1f9 0xf7fffc471fffff07

def z572 : W := mkw 0x021706d230e0a080 0x84085c1b48c38282 0x460f1fc071c031c5 0xad183c7f01c700c7

def z573 : W := mkw 0xfdeb6e38ff3f3612 0x4ff7adb8e3fcfcd8 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z574 : W := mkw 0xd1a90000e42d0000 0x0346a4000390b400 0xf9ff0000fe3fc038 0xf7e7fc0003f8ff00

def z575 : W := mkw 0xfffefdb7c0094949 0x7bfffbf6df002525 0xffffffff4001c1c9 0xfbfffffffd000707

def z576 : W := mkw 0xc120900dc01b5b48 0x1304824037006d6d 0x40301007c03fffff 0x0500c0401f00ffff

def z577 : W := mkw 0x021706d230e0a080 0x84085c1b48c38282 0x463f1fff31c00000 0xb918fc7ffcc70000

def z578 : W := mkw 0xc1200009c0195040 0x0304800027006541 0xc1f0103fc03ff1fd 0xdf07c040ff00ffc7

def z579 : W := mkw 0x021706d330e0e0c0 0x84085c1b4cc38383 0x463f1fc771c1c1c9 0x2118fc7f1dc70707

def z580 : W := mkw 0x13bd0000edad8002 0x404ef40003b6b600 0x01ff0000ffffc038 0x1407fc0003ffff00

def z581 : W := mkw 0xfe9ddb40ffe4ad86 0x63fa776d03ff92b6 0xfe0fffc0ffc03fc7 0xeff83fff03ff00ff

def z582 : W := mkw 0xc33796dff0f9f9c8 0x970cde5b7fc3e7e7 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z583 : W := mkw 0xee17dfdb30f0f0c0 0xa7b85f7f6cc3c3c3 0xfe3fffff71f1f1ed 0xfff8fffffdc7c7c7

def z584 : W := mkw 0xe4009000c9000900 0x0390024003240024 0xfe00f000ffc03fc7 0xeff803c003ff00ff

def z585 : W := mkw 0x0800db4012402d84 0x2020036d004900b6 0x4600ffc071c03fc7 0xad1803ff01c700ff

def z586 : W := mkw 0x000002401b402484 0x00000009006d0092 0x000000003fc00000 0x0000000000ff0000

def z587 : W := mkw 0xec004b40db402484 0x23b0012d036d0092 0xfe000fc0ffc00000 0xe7f8003f03ff0000

def z588 : W := mkw 0x18cb6c3826361610 0x0c632db0e098d858 0xb9cfe0388e3e0e32 0x52e73f80e238f838

def z589 : W := mkw 0xc375b02de0bbdb48 0x130dd6c0b782ef6d 0xc7fff03ff1ffffff 0xff1fffc0ffc7ffff

def z590 : W := mkw 0xec00d940cb400d84 0x23b00365032d0036 0xfe00f1c0cfc00fc3 0x43f803c7033f003f

def z591 : W := mkw 0x00010240ffedad86 0x0000040903ffb6b6 0x00000000ffffffff 0x0400000003ffffff

def z592 : W := mkw 0x08426e3812123610 0x0c2109b8e04848d8 0xb800ee38be003e06 0xeee003b8e2f800f8

def z593 : W := mkw 0x021606d210402080 0x0008581b48410082 0x463f1fff71c031c5 0xbd18fc7ffdc700c7

def z594 : W := mkw 0xf7bd0240ffedad86 0x43def40903ffb6b6 0xffff0000ffffffff 0xf7fffc0003ffffff

def z595 : W := mkw 0x0842ffff105070c1 0xbc210bfffc4141c3 0x0000ffff000031c5 0x080003fffc0000c7

def z596 : W := mkw 0x00000001c0094948 0x0000000007002525 0x000000004001c1c9 0x0000000001000707

def z597 : W := mkw 0xfffffdbfedbfdb4b 0x7bfffff6ffb6ff6d 0xffffffffffffffff 0xffffffffffffffff

def z598 : W := mkw 0x1bff6ebe36363611 0x5c6ffdbaf8d8d8d8 0xb9ffee3fbe3e3e36 0xfee7ffb8fef8f8f8

def z599 : W := mkw 0xf7fdb024edad8002 0x53dff6c093b6b600 0xfffff03fffffc038 0xffffffc0ffffff00

def z600 : W := mkw 0x0800d90000000000 0x2020036400000000 0x0000ffc000000000 0x080003ff00000000

def z601 : W := mkw 0x3e9e4fd21b402485 0x68fa793f486d0092 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z602 : W := mkw 0x0000000800101000 0x0000000020004040 0x0000003800303024 0x9c000000e000c0c0

def z603 : W := mkw 0xfccbff38ff363f14 0x2ff32ffce3fcd8fc 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z604 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0xb800ffc08e003fc7 0x4ae003ff023800ff

def z605 : W := mkw 0x0842ffbe12123611 0x3c210bfef84848d8 0x0000ffff00003e06 0x080003fffc0000f8

def z606 : W := mkw 0xe400000000000000 0x0390000000000000 0xfe00000000000000 0xe3f8000000000000

def z607 : W := mkw 0xc160b024c0090000 0x130582c093002400 0xc1f0f03fc03fc038 0xdf07c3c0ff00ff00

def z608 : W := mkw 0xffffffbe30303001 0x7ffffffef8c0c0c0 0xffffffff30303024 0xfffffffffcc0c0c0

def z609 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0x81c0f03f800e3fd7 0x4a0703c0fe0038ff

def z610 : W := mkw 0x12df26fb34f6f2d0 0x8c4b7c9becd3dbcb 0x47ff1fff71fff1fd 0xbd1ffc7ffdc7ffc7

def z611 : W := mkw 0xd3bd0000e4ad8002 0x434ef4000392b600 0xc1ff0000c03fc038 0xd707fc000300ff00

def z612 : W := mkw 0xc120000000000000 0x0304800000000000 0xc1f0000000000000 0xd307c00000000000

def z613 : W := mkw 0xfde8f924c00b0b09 0x7bf7a3e493002c2c 0xb9c0e000800e0e12 0x42e7038002003838

def z614 : W := mkw 0xffbdd900efad8d06 0x63fef76403beb634 0xffffe000ffffce3a 0xf7ffff8003ffff38

def z615 : W := mkw 0x0257b6ff30f2fbc8 0x94095edbfcc3cbef 0x463fffff71f1ffef 0xbd18fffffdc7c7ff

def z616 : W := mkw 0x0000000900105040 0x0000000024004141 0x0030003f0031c028 0x1000c000fc00c700

def z617 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0x7e3f00007fc1c008 0x21f8fc0001ff0700

def z618 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0x4600ffc041c03fc7 0x091803ff010700ff

def z619 : W := mkw 0x18cb6e3036242410 0x0c632db8c0d89090 0xb9cfee383e000000 0xfae73fb8e0f80000

def z620 : W := mkw 0x0000000900105040 0x0000000024004141 0x0000103f000031c5 0x08000040fc0000c7

def z621 : W := mkw 0xd8cbfe38f6363f10 0x0f632ff8e3d8d8fc 0xf9cffe38fe3e3ff7 0xffe73ff8e3f8f8ff

def z622 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0x003f1fff0031f1ed 0x1800fc7ffc00c7c7

def z623 : W := mkw 0x18ca6e3812123610 0x0c6329b8e04848d8 0xb9cfee3800003e06 0xfae73fb8e00000f8

def z624 : W := mkw 0xec00db4010402080 0x23b0036d00410082 0xfe00ffc071c031c5 0xeff803ff01c700c7

def z625 : W := mkw 0x3e9f4f9236242411 0x6cfa7d3e48d89090 0x3e0f0fc03e000000 0x20f83c3f00f80000

def z626 : W := mkw 0xf7bf06d2fdeda082 0xc7defc1b4bf7b682 0xffff0fc0ffffc038 0xf7fffc3f03ffff00

def z627 : W := mkw 0xe73491c700c0c0c1 0xf39cd2471c030303 0x463011c741c1c1c9 0x0118c0471d070707

def z628 : W := mkw 0x1089000024240000 0x0042240000909000 0x01cf0000003e0030 0x10073c000000f800

def z629 : W := mkw 0x0001000824361210 0x040004002090d848 0x00000000003e0030 0x000000000000f800

def z630 : W := mkw 0x0217069a30303000 0x04085c1a68c0c0c0 0x463f1fff30303024 0xbd18fc7ffcc0c0c0

def z631 : W := mkw 0xfc8bdf50ff642d94 0x2ff22f7d43fd90b6 0xfe0fffc0ffc03fc7 0xeff83fff03ff00ff

def z632 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xb9ff00008e3fc038 0x52e7fc000238ff00

def z633 : W := mkw 0x0043263830323200 0x04010c98e0c0c8c8 0x81cfee38b03e3e36 0xfe073fb8e2c0f8f8

def z634 : W := mkw 0x2c0049000b000404 0x20b00124002c0010 0x380000000e000000 0x00e0000000380000

def z635 : W := mkw 0xec00d900c9000000 0x23b0036403240000 0xfe00ffc0ffc00000 0xeff803ff03ff0000

def z636 : W := mkw 0xd1e9b02de43f5b48 0x1347a6c0b790fd6d 0xf9fff03ffe3fffff 0xffe7ffc0fff8ffff

def z637 : W := mkw 0xffbd4b40ffeda486 0x63fef52d03ffb692 0xffff0fc0ffffc038 0xf7fffc3f03ffff00

def z638 : W := mkw 0x00000009c01b5b48 0x0000000027006d6d 0x4030103fc03fffff 0x9d00c040ff00ffff

def z639 : W := mkw 0xc160b025c0094948 0x130582c097002525 0xc1f0f03f4001c1c9 0xdb07c3c0fd000707

def z640 : W := mkw 0x3e9f4d922da48003 0x68fa7d3648b69200 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z641 : W := mkw 0xc160b02cc01b1b08 0x130582c0b3006c6c 0x81c0e038803e3e36 0xde070380e200f8f8

def z642 : W := mkw 0x1adf6efb30f0f0c0 0x8c6b7dbbecc3c3c3 0xffffffff71f1f1ed 0xfffffffffdc7c7c7

def z643 : W := mkw 0xfffdf924edad8003 0x7bfff7e493b6b600 0xffffe000ffffc038 0xf7ffff8003ffff00

def z644 : W := mkw 0xc0009240db402d84 0x03000249036d00b6 0xc000f000ffc03fc7 0xcf0003c003ff00ff

def z645 : W := mkw 0xfffffdb624ad8003 0x7bfffff6d892b600 0xffffffff003fc038 0xfbfffffffc00ff00

def z646 : W := mkw 0xe6150000e9a08000 0x0398540003a68200 0xfe3f0000fff1c028 0xf7f8fc0003ffc700

def z647 : W := mkw 0xfda8db40df4d2d86 0x63f6a36d037d34b6 0xffc0ffc0ffce3fd7 0xefff03ff03ff38ff

def z648 : W := mkw 0x021400c200c08080 0x8008500308030202 0x060001c001c00000 0x0018000700070000

def z649 : W := mkw 0x188b4e1036242410 0x0c622d3840d89090 0xb80fee00be003e06 0xeee03fb802f800f8

def z650 : W := mkw 0xed60f92dc01b5b48 0x33b583e4b7006d6d 0xfff0ffffc03fffff 0xffffc3ffff00ffff

def z651 : W := mkw 0x0000024010402080 0x0000000900410082 0x06000fc031c00000 0x2018003f00c70000

def z652 : W := mkw 0x0216049b00105040 0x000858126c004141 0x463f1fff4031f1ed 0xbd18fc7ffd00c7c7

def z653 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xbfcf0000bfce0010 0x62ff3c0002ff3800

def z654 : W := mkw 0xd9eb6e38f63f3610 0x0f67adb8e3d8fcd8 0xf9ffee38fe3ffe3e 0xffe7ffb8e3f8fff8

def z655 : W := mkw 0xe4000000c9000000 0x0390000003240000 0xb80000008e000000 0x42e0000002380000

def z656 : W := mkw 0x0042243800121210 0x0c010890e0004848 0x0000003800000000 0x00000000e0000000

def z657 : W := mkw 0x08034e1832303400 0x04200d3860c8c0d0 0xb80fee38be303e26 0xfee03fb8e2f8c0f8

def z658 : W := mkw 0x1adf6ebb36b6f650 0x8c6b7dbaecdadbd9 0xb9ffee3fbe3ffe3e 0xfee7ffb8fef8fff8

def z659 : W := mkw 0x0040b02d00125b48 0x100102c0b400496d 0x4030f03f4031ffef 0x9d00c3c0fd00c7ff

def z660 : W := mkw 0xf7ff2438edbf9212 0x4fdffc90e3b6fe48 0xffff0038ffffc038 0xf7fffc00e3ffff00

def z661 : W := mkw 0xf7bc918600000001 0x73def24618000000 0xffff11c700000000 0xf3fffc471c000000

def z662 : W := mkw 0x0217049220a08000 0x84085c1248828200 0x000f000000000000 0x00003c0000000000

def z663 : W := mkw 0xe4000000c9000000 0x0390000003240000 0x4600000041c00000 0x0118000001070000

def z664 : W := mkw 0xec004a00db002400 0x03b00128036c0090 0xfe00ee00ffc03e06 0xeff803b803ff00f8

def z665 : W := mkw 0x0003061030202000 0x04000c1840c08080 0x000f0e0030000000 0x20003c3800c00000

def z666 : W := mkw 0xf7bd9005edadc94a 0x53def64017b6b725 0xffff1007ffffc1f9 0xf7fffc401fffff07

def z667 : W := mkw 0xc1209005c0094948 0x1304824017002525 0xc1f01007c03fc1f9 0xd707c0401f00ff07

def z668 : W := mkw 0xd3fdb02de4bfdb4a 0x534ff6c0b792ff6d 0xc1fff03fc03fffff 0xdf07ffc0ff00ffff

def z669 : W := mkw 0x0000000006060610 0x0000000000181818 0x000000008e0e0e12 0x0000000002383838

def z670 : W := mkw 0xd9eafc3dc01b5b48 0x1b67abf0f7006d6d 0xf9fffe3fc03fffff 0xffe7fff8ff00ffff

def z671 : W := mkw 0xffbf4d92edad8003 0x6bfefd364bb6b600 0xffff0fc0ffffc038 0xf7fffc3f03ffff00

def z672 : W := mkw 0x01602024000b0208 0x1005808090002c08 0x01c00000000e0010 0x0007000000003800

def z673 : W := mkw 0x2e174fd23be0a484 0xa4b85d3f48ef8292 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z674 : W := mkw 0xffbf4e10ffada412 0x4ffefd3843feb690 0xffff0e00ffffc038 0xf7fffc3803ffff00

def z675 : W := mkw 0x0001000024240000 0x0000040000909000 0x00000000be3e0030 0x0400000002f8f800

def z676 : W := mkw 0xfffefdbf001b5249 0x7bfffbf6fc006d49 0xffffffff003fc038 0xfbfffffffc00ff00

def z677 : W := mkw 0x18cb6e78ff763f94 0x0c632db9e3fdd8fe 0xb9cfee38fffe3ff7 0xfee73fb8e3fff8ff

def z678 : W := mkw 0xe7349140c9c98986 0x639cd24503272626 0x463011c041c1c1c9 0x0118c04701070707

def z679 : W := mkw 0x000206db105070c0 0x8400081b6c4141c3 0x46001fff71c031c5 0xad18007ffdc700c7

def z680 : W := mkw 0x00010248ff763f94 0x0400040923fdd8fe 0x00000000fffe3ff7 0x0400000003fff8ff

def z681 : W := mkw 0xec00d900cb000d04 0x23b00364032c0034 0xf800f000ce003fc7 0xcfe003c0033800ff

def z682 : W := mkw 0xfc89db40ff642d84 0x23f2276d03fd90b6 0xffcfffc0fffe3ff7 0xffff3fff03fff8ff

def z683 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0x380fee383e003e06 0x28e03fb8e0f800f8

def z684 : W := mkw 0xf5e8b024cd0f0b0a 0x53d7a2c093343c2c 0xb9c0e0008e0e0e12 0x42e7038002383838

def z685 : W := mkw 0x18cb6c3824361210 0x0c632db0e090d848 0xb9cfee38003e0030 0xfae73fb8e000f800

def z686 : W := mkw 0xd9e8f82dc61f5f58 0x1b67a3e0b7187d7d 0xf9f0f03fce3fffff 0xdfe7c3c0ff38ffff

def z687 : W := mkw 0xf5a8000000000000 0x43d6a00000000000 0xb9c0000000000000 0x42e7000000000000

def z688 : W := mkw 0x1a9f4edb36f4f4d0 0x8c6a7d3b6cdbd3d3 0x7e3f1fff7ff1f1ed 0xbdf8fc7ffdffc7c7

def z689 : W := mkw 0xe4009140c9400984 0x2390024503250026 0xc600f1c0c1c03fc7 0xcf1803c7030700ff

def z690 : W := mkw 0xec01db48ff763f94 0x27b0076d23fdd8fe 0xfe00ffc0fffe3ff7 0xeff803ff03fff8ff

def z691 : W := mkw 0x0800480000000000 0x0020012000000000 0xb800ee0000000000 0xeae003b800000000

def z692 : W := mkw 0xfffffffff0fbfbc9 0xffffffffffc3efef 0xfffffffff1ffffff 0xffffffffffc7ffff

def z693 : W := mkw 0x0800db4012402d84 0x2020036d004900b6 0xb800ffc0be003fc7 0xeee003ff02f800ff

def z694 : W := mkw 0x0000024010402080 0x0000000900410082 0x00001fc0000031c5 0x0800007f000000c7

def z695 : W := mkw 0x18ca6e3816163610 0x0c6329b8e05858d8 0xb9c0ee388e0e3e16 0x4ae703b8e23838f8

def z696 : W := mkw 0xc160b02d00105040 0x130582c0b4004141 0xc1f0f03f4031f1ed 0xdf07c3c0fd00c7c7

def z697 : W := mkw 0x000306db307070c0 0x84000c1b6cc1c1c3 0x000f1fff303031e5 0xbc003c7ffcc0c0c7

def z698 : W := mkw 0x13ff24b624ad8003 0x584ffc92d892b600 0x01ff003f003fc038 0x1007fc00fc00ff00

def z699 : W := mkw 0xe774b1a600000001 0x739dd2c698000000 0xc7f0f1ff00000000 0xdb1fc3c7fc000000

def z700 : W := mkw 0xfccbff3836363610 0x2ff32ffce0d8d8d8 0xffcffff8be3e3e36 0xffff3fffe2f8f8f8

def z701 : W := mkw 0xc0009000c0000900 0x0300024003000024 0x40001000400001c1 0x0100004001000007

def z702 : W := mkw 0xfffefff612402d85 0x7bfffbffd84900b6 0xffffffff00003fc7 0xfbfffffffc0000ff

def z703 : W := mkw 0x0840682002020610 0x082101a080080818 0x0000e00000000e02 0x0000038000000038

def z704 : W := mkw 0xec03df58fb703d84 0x27b00f7d63edc0f6 0xfe0ffff8fff03fe7 0xfff83fffe3ffc0ff

def z705 : W := mkw 0xfccafd3000000000 0x2bf32bf4c0000000 0xffcffff800000000 0xfbff3fffe0000000

def z706 : W := mkw 0xd3feb4b600000001 0x5b4ffad2d8000000 0xc1fff03f00000000 0xdb07ffc0fc000000

def z707 : W := mkw 0xfffefdb600020b09 0x7bfffbf6d800082c 0xffffffff00000e02 0xfbfffffffc000038

def z708 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xffffe000fffffe3e 0xffffff8003fffff8

def z709 : W := mkw 0xf7bd9000edad8902 0x43def64003b6b624 0xffff1000ffffc1f9 0xf7fffc4003ffff07

def z710 : W := mkw 0xc040b029c0125b40 0x030102c0a700496d 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z711 : W := mkw 0xf7be959600000001 0x73defa5658000000 0xffff1fff00000000 0xfbfffc7ffc000000

def z712 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0xc7f0f03ff1ffffff 0xff1fc3c0ffc7ffff

def z713 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0x81f0e03fc03fffff 0x5607c380ff00ffff

def z714 : W := mkw 0xed20db40db402d84 0x23b4836d036d00b6 0xfff0ffc0ffc03fc7 0xffffc3ff03ff00ff

def z715 : W := mkw 0x2c00db40db402d84 0x20b0036d036d00b6 0x3e00ffc0ffc03fc7 0x2cf803ff03ff00ff

def z716 : W := mkw 0x0215024930f0f0c0 0x0008540924c3c3c3 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z717 : W := mkw 0x1adc68e306c6c6d0 0x886b71a38c1b1b1b 0xfff0f1c7cfcfcfdb 0x43ffc3c71f3f3f3f

def z718 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0xfe3f1ffffff1f1ed 0xfff8fc7fffffc7c7

def z719 : W := mkw 0xe776b5b600000001 0x739ddad6d8000000 0xc7ffffff00000000 0xfb1ffffffc000000

def z720 : W := mkw 0xf7bd0086edad8003 0x53def4021bb6b600 0xffff0007ffffc038 0xf7fffc001fffff00

def z721 : W := mkw 0xf5a90249fdfdf0c2 0xc7d6a40927f7f7c3 0xb9c00000fffff1fd 0x46e7000003ffffc7

def z722 : W := mkw 0x1bfe6db600000001 0x786ff9b6d8000000 0x01ff0fff00000000 0x1007fc3ffc000000

def z723 : W := mkw 0x0001024934fdf0c2 0x8400040924d3f7c3 0x0000000071fff1fd 0x0400000001c7ffc7

def z724 : W := mkw 0xc800da40d2402d80 0x03200369034900b6 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z725 : W := mkw 0x13ff24bf24b6d251 0xdc4ffc92fc92db49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z726 : W := mkw 0xc377b6f6f0ebab88 0x970ddedbdbc3aeae 0x87cfefc0b1ce0e12 0x621f3fbf02c73838

def z727 : W := mkw 0x18ca6e3816163610 0x0c6329b8e05858d8 0xb9cfee388e0e3e16 0xfae73fb8e23838f8

def z728 : W := mkw 0x13fe24b600000001 0x584ff892d8000000 0x01ff1fff00000000 0x1807fc7ffc000000

def z729 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0xc7ff1ffff1fff1fd 0xff1ffc7fffc7ffc7

def z730 : W := mkw 0x3ede6db200000001 0x68fb79b6c8000000 0xffffffff00000000 0xfbfffffffc000000

def z731 : W := mkw 0xe735938e36363611 0x779cd64e38d8d8d8 0x463011c7be3e3e36 0x0518c0471ef8f8f8

def z732 : W := mkw 0x1adefdb600000001 0x386b7bf6d8000000 0xffffffff00000000 0xfbfffffffc000000

def z733 : W := mkw 0xfffefdb6cf0d0d07 0x7bfffbf6db3c3434 0xffffffff8e0e0e12 0xfbfffffffe383838

def z734 : W := mkw 0xfde8f924cf0f0f0e 0x73f7a3e4933c3c3c 0xb9c0e0008e0e0e12 0x42e7038002383838

def z735 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xb9cfee38be3e0e32 0x72e73fb8e2f8f838

def z736 : W := mkw 0x0001024930f0f0c0 0x8400040924c3c3c3 0x000000000031f1ed 0x000000000000c7c7

def z737 : W := mkw 0x3ffe6db600000001 0x78fff9b6d8000000 0xbfffefff00000000 0xfaffffbffc000000

def z738 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0xfe30ffc0fff1ffef 0xfff8c3ff03ffc7ff

def z739 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xb9ff0000ffffc038 0x56e7fc0003ffff00

def z740 : W := mkw 0x1089000024a48000 0x0042240000929200 0xb9cf0000ffffc038 0xf6e73c0003ffff00

def z741 : W := mkw 0x36ddb02d2db6db4a 0x50db76c0b4b6db6d 0x3e0ff03f3fc03fc7 0x28f83fc0fcff00ff

def z742 : W := mkw 0xc161b26df0fbfbc8 0x970586c9b7c3efef 0x81c0e000f1ffffff 0x4607038003c7ffff

def z743 : W := mkw 0x021706db32f0f4c0 0x84085c1b6ccbc3d3 0x463f1ffffff1ffef 0xbd18fc7fffffc7ff

def z744 : W := mkw 0xf4cbb578ed761b94 0x2fd32ed5e3b5d86e 0x47cf11f841fe01f1 0x111f3c47e107f807

def z745 : W := mkw 0xe736049200000000 0x439cd81248000000 0x463f1fff00000000 0xb918fc7ffc000000

def z746 : W := mkw 0x13fe26f6db402d85 0x584ff89bdb6d00b6 0x01ff003fffc03fc7 0x1407fc00ffff00ff

def z747 : W := mkw 0xee17dd9bebb0dd44 0xa7b85f766faec375 0xb83fe03f8e31ce2a 0x52e0ff80fe38c738

def z748 : W := mkw 0x18c96a2836363610 0x0c6325a8a0d8d8d8 0xb9cfe000be3e3e36 0xf6e73f8002f8f8f8

def z749 : W := mkw 0xd1a90000edad8002 0x0346a40003b6b600 0xf9ff0000ffffc038 0xf7e7fc0003ffff00

def z750 : W := mkw 0x13bd0000edad8002 0x404ef40003b6b600 0xb9ff0000ffffc038 0xf6e7fc0003ffff00

def z751 : W := mkw 0x1bbddb4036edad86 0x606ef76d00dbb6b6 0x01ffffc0003fffff 0x1807ffff0000ffff

def z752 : W := mkw 0x13ff24bb24bfd252 0xcc4ffc92ec92ff49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z753 : W := mkw 0x18ca6e3016062610 0x086329b8c0581898 0xb9cfee38be0e3e16 0xfee73fb8e2f838f8

def z754 : W := mkw 0x3e9f4ed23fe4a492 0xccfa7d3b48ff9292 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z755 : W := mkw 0xe73491c7c94949cd 0x739cd2471f252527 0x463011c741c1c1c9 0x0118c0471d070707

def z756 : W := mkw 0x18cb6e7936f6f6d0 0x8c632db9e4dbdbdb 0xffcffff8ffffffff 0xffff3fffe3ffffff

def z757 : W := mkw 0xf7bd00002dad8002 0x43def40000b6b600 0xffff00003fffc038 0xf3fffc0000ffff00

def z758 : W := mkw 0xf7bd000024a48000 0x43def40000929200 0xffff0000ffffc038 0xf7fffc0003ffff00

def z759 : W := mkw 0x00402029c01b5b48 0x00010080a7006d6d 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z760 : W := mkw 0xcb76fdb600000001 0x3b2ddbf6d8000000 0xc7ffffff00000000 0xfb1ffffffc000000

def z761 : W := mkw 0xec00db401b402d84 0x23b0036d006d00b6 0xfe00ffc03fc03fc7 0xebf803ff00ff00ff

def z762 : W := mkw 0xfdeafdb600000001 0x7bf7abf6d8000000 0xb9cfffff00000000 0xfae73ffffc000000

def z763 : W := mkw 0x0216959600000001 0x30085a5658000000 0x463f1fff00000000 0xb918fc7ffc000000

def z764 : W := mkw 0x18cb6e3036262610 0x0c632db8c0d89898 0xb9cfee38be0e0e12 0xfae73fb8e2f83838

def z765 : W := mkw 0x0160b02d001b5b48 0x100582c0b4006d6d 0x81f0f03f803fffff 0xde07c3c0fe00ffff

def z766 : W := mkw 0xe560b02dc91b5b4a 0x539582c0b7246d6d 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z767 : W := mkw 0x00010249f9f9f0c2 0x8400040927e7e7c3 0x0000000071f1f1ed 0x0400000001c7c7c7

def z768 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0xbe00efc0ffc03fc7 0x66f803bf03ff00ff

def z769 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xffffffff803e0030 0xfffffffffe00f800

def z770 : W := mkw 0x021706d230e0a080 0x00085c1b48c38282 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z771 : W := mkw 0x18cb6ebe36363611 0x1c632dbaf8d8d8d8 0xb9cfee3fbe3e3e36 0xfee73fb8fef8f8f8

def z772 : W := mkw 0x1ade6cb206060610 0x086b79b2c8181818 0xffffffff8e0e0e12 0xfbfffffffe383838

def z773 : W := mkw 0xfffefdb6c0000901 0x7bfffbf6db000024 0xffffffff80000e02 0xfbfffffffe000038

def z774 : W := mkw 0x2d606b6d1b5b76cc 0x30b581adb46d6ddb 0x3ff00fff3fffc038 0x30ffc03ffcffff00

def z775 : W := mkw 0xe560b02dc91b5b48 0x139582c0b7246d6d 0xc7f0f03fc1ffffff 0xdf1fc3c0ff07ffff

def z776 : W := mkw 0x18cb6efb367676d0 0x8c632dbbecd9d9db 0xffcffffffffe3ff7 0xffff3ffffffff8ff

def z777 : W := mkw 0xfffefdb60d040003 0x7bfffbf6d8341000 0xffffffff0e000000 0xfbfffffffc380000

def z778 : W := mkw 0x00010249f9f0f9c4 0x8400040927e7c3e7 0x0000000071f1f1ed 0x0400000001c7c7c7

def z779 : W := mkw 0x000102493bf0f4c4 0x8400040924efc3d3 0x000000007ff1f1ed 0x0400000001ffc7c7

def z780 : W := mkw 0x18c9682026260610 0x086325a080989818 0xb9cfe000be0e0e12 0x62e73f8002f83838

def z781 : W := mkw 0xfe9edd9200000001 0x6bfa7b7648000000 0xfe3fffff00000000 0xfbf8fffffc000000

def z782 : W := mkw 0xed20db44db492d8c 0x33b4836d136d24b6 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z783 : W := mkw 0x18cb6e7836763690 0x0c632db9e0d9d8da 0xb9cffff8be3e3ff7 0xfee73fffe2f8f8ff

def z784 : W := mkw 0x18cb6e3836b6b610 0x0c632db8e0dadad8 0xb9cfee38fffffe3e 0xfee73fb8e3fffff8

def z785 : W := mkw 0x18cb6e3036242400 0x08632db8c0d89090 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z786 : W := mkw 0xf5a90000edad8002 0x43d6a40003b6b600 0xb9cf0000ffffc038 0xf6e73c0003ffff00

def z787 : W := mkw 0x00010249fdfffbca 0x8400040927f7ffef 0x00000000ffffffff 0x0400000003ffffff

def z788 : W := mkw 0x18cb6eba36363610 0x0c632dbae8d8d8d8 0xb9cfffffbe3e3e36 0xfee73ffffef8f8f8

def z789 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0x7e3fffff00000000 0x29f8fffffc000000

def z790 : W := mkw 0xf7bd0082edad8002 0x43def4020bb6b600 0xffff11c7ffffc038 0xf7fffc471fffff00

def z791 : W := mkw 0x0216049200000000 0x0008581248000000 0x463f1fff400031c5 0xbd18fc7ffd0000c7

def z792 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xf9fffe3fbe3e3e36 0xffe7fff8fef8f8f8

def z793 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xb9cfe038be3e3e36 0x56e73f80e2f8f8f8

def z794 : W := mkw 0xe6160492c9000000 0x039858124b240000 0xfe3f1fffffc00000 0xfff8fc7fffff0000

def z795 : W := mkw 0x13ff24bf24bfd258 0x9c4ffc92fc92ff49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z796 : W := mkw 0x0216049200000000 0x0008581248000000 0x060f1fff00000000 0x28183c7ffc000000

def z797 : W := mkw 0xfffefdb6c9090003 0x7bfffbf6db242400 0xffffffff00000000 0xfbfffffffc000000

def z798 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xf9cffe38fe3e3ff7 0xffe73ff8e3f8f8ff

def z799 : W := mkw 0x2616059200000001 0x6098581648000000 0x463f1fff00000000 0xb918fc7ffc000000

def z800 : W := mkw 0xfffefdb6cf060f15 0x7bfffbf6db3c183c 0xffffffff8e0e0e12 0xfbfffffffe383838

def z801 : W := mkw 0x0001024930f0f0c0 0x8400040924c3c3c3 0x4030000071f1f1ed 0x9500c00001c7c7c7

def z802 : W := mkw 0xd9abde15f62d6d58 0x1f66af7857d8b5b5 0x783f1e077e01c1c9 0x21e0fc781df80707

def z803 : W := mkw 0x1adefdb600000001 0x786b7bf6d8000000 0x000fffff00000000 0x08003ffffc000000

def z804 : W := mkw 0xf7bd0182edad8003 0x63def4060bb6b600 0xffff01c0ffffc038 0xf7fffc0703ffff00

def z805 : W := mkw 0xef766e38db9bb612 0x4fbdd9b8e36e6ed8 0x4630ee3841c1fe0e 0x0918c3b8e10707f8

def z806 : W := mkw 0xfffefdb606040411 0x7bfffbf6d8181010 0xffffffff0e000000 0xfbfffffffc380000

def z807 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0xfe30ffffffc03fc7 0xfff8c3ffffff00ff

def z808 : W := mkw 0xfffefdb6000b0209 0x7bfffbf6d8002c08 0xffffffff000e0010 0xfbfffffffc003800

def z809 : W := mkw 0xf5aa06dbdd5d70c2 0xc7d6a81b6f7575c3 0xb9c01fff8e0e31d5 0x4ae7007ffe3838c7

def z810 : W := mkw 0xed20db40db492d84 0x23b4836d036d24b6 0xfe30ffc0ffc1ffcf 0xeff8c3ff03ff07ff

def z811 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0xf9f0f03ffe3fffff 0xffe7c3c0fff8ffff

def z812 : W := mkw 0x10c9222836363610 0x04432488a0d8d8d8 0xb9cfe038be3e3e36 0xfee73f80e2f8f8f8

def z813 : W := mkw 0xffbe4d9200000001 0x6bfef93648000000 0xffff1fff00000000 0xfbfffc7ffc000000

def z814 : W := mkw 0x18cb6f7836763694 0x2c632dbde0d9d8da 0xb9cfeff8be3e3e36 0xfee73fbfe2f8f8f8

def z815 : W := mkw 0x10cb243824361210 0x0c432c90e090d848 0xb9cfe038be3e3e36 0xfee73f80e2f8f8f8

def z816 : W := mkw 0x0843fdb6edad8003 0x38210ff6dbb6b600 0x0000ffffffffc038 0x0c0003ffffffff00

def z817 : W := mkw 0x08426e79125276d0 0x8c2109b9e44949db 0x0000ee3800003fc7 0x080003b8e00000ff

def z818 : W := mkw 0xec01db49fbf0fdc4 0xa7b0076d27efc3f7 0xb800e000fff1ffef 0x46e0038003ffc7ff

def z819 : W := mkw 0x0001024936f4f4d0 0x8400040924dbd3d3 0x000000007ff1f1ed 0x0400000001ffc7c7

def z820 : W := mkw 0x129e049200000000 0x004a781248000000 0xffff1fff00000000 0xfbfffc7ffc000000

def z821 : W := mkw 0xf7bc0000c9090000 0x43def00003242400 0xffff0000ffffc038 0xf7fffc0003ffff00

def z822 : W := mkw 0x18cb6c3026260610 0x08632db0c0989818 0xb9cfee38be3e0e32 0xfee73fb8e2f8f838

def z823 : W := mkw 0x0001024932f0fdc4 0x8400040924cbc3f7 0x0000000071f1ffef 0x0400000001c7c7ff

def z824 : W := mkw 0xc1602029c01b5240 0x03058080a7006d49 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z825 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0x463f1fff41f1f1ed 0x1918fc7ffd07c7c7

def z826 : W := mkw 0x0a56fdb600000001 0x38295bf6d8000000 0x060fffff00000000 0x28183ffffc000000

def z827 : W := mkw 0xfde8f924cf0d0d07 0x7bf7a3e4933c3434 0xb9c0e0008e0e0e12 0x42e7038002383838

def z828 : W := mkw 0x18cb6e7836763690 0x0c632db9e0d9d8da 0xb9cfee38fffe3ff7 0xfee73fb8e3fff8ff

def z829 : W := mkw 0x18ca6c3006060610 0x086329b0c0181818 0xb9cfee008e0e0e12 0x62e73fb802383838

def z830 : W := mkw 0xfffefdb604040001 0x7bfffbf6d8101000 0xffffffff8e0e0010 0xfbfffffffe383800

def z831 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xffffffff71c00000 0xfffffffffdc70000

def z832 : W := mkw 0xfffefdb602020611 0x7bfffbf6d8080818 0xffffffff00000e02 0xfbfffffffc000038

def z833 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xb9cfee38be0e3e16 0x6ae73fb8e2f838f8

def z834 : W := mkw 0xf5a90000ed2d0000 0x03d6a40003b4b400 0xffff0000ffffc038 0xf7fffc0003ffff00

def z835 : W := mkw 0xfffefdb6cb000d05 0x7bfffbf6db2c0034 0xffffffffce003fc7 0xffffffffff3800ff

def z836 : W := mkw 0x369d0000edad8002 0x40da740003b6b600 0xbfcf0000ffffc038 0xf6ff3c0003ffff00

def z837 : W := mkw 0x000102493df4f0c2 0x8400040924f7d3c3 0x000000007ff1f1ed 0x0400000001ffc7c7

def z838 : W := mkw 0x18cb6e3936367650 0x0c632db8e4d8d9d9 0xb9ffee3fbe3ffe3e 0xfee7ffb8fef8fff8

def z839 : W := mkw 0x00010249fbfbffcc 0x8400040927efefff 0x00000000ffffffff 0x0400000003ffffff

def z840 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0x7e00ffc07fc03fc7 0x29f803ff01ff00ff

def z841 : W := mkw 0x021706db30f2f2c0 0x84085c1b6cc3cbcb 0x463f1ffff1ffffff 0xbd18fc7fffc7ffff

def z842 : W := mkw 0x18cb6e3936367650 0x0c632db8e4d8d9d9 0xb9cfee38fe3fffff 0xfee73fb8e3f8ffff

def z843 : W := mkw 0x18cafdb600000001 0x38632bf6d8000000 0x380fffff00000000 0x28e03ffffc000000

def z844 : W := mkw 0xef76fdb600000000 0x33bddbf6d8000000 0xffffffff00000000 0xfbfffffffc000000

def z845 : W := mkw 0x18ca6cb200000000 0x086329b2c8000000 0xb9cfffff00000000 0xfae73ffffc000000

def z846 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0xc63ffffff1f1ffef 0xff18ffffffc7c7ff

def z847 : W := mkw 0x0216049200000000 0x0008581248000000 0x463f1fff71c00000 0xbd18fc7ffdc70000

def z848 : W := mkw 0x0160202d001b5248 0x10058080b4006d49 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z849 : W := mkw 0xfffefdb6c0090001 0x7bfffbf6db002400 0xffffffff800e0010 0xfbfffffffe003800

def z850 : W := mkw 0xe560b02dc91b5b48 0x139582c0b7246d6d 0xf9f0f03fce3fffff 0xdfe7c3c0ff38ffff

def z851 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xffffffff4031c028 0xfffffffffd00c700

def z852 : W := mkw 0x0a56fdb600000001 0x38295bf6d8000000 0x003fffff00000000 0x1800fffffc000000

def z853 : W := mkw 0x18cb6c3826361610 0x0c632db0e098d858 0xb9cfe038be3e0e32 0xf6e73f80e2f8f838

def z854 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0xffc0ffc0fffe3ff7 0xffff03ff03fff8ff

def z855 : W := mkw 0x00030659307070c0 0x04000c1964c1c1c3 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z856 : W := mkw 0xfffefdb600090001 0x7bfffbf6d8002400 0xffffffff003fc038 0xfbfffffffc00ff00

def z857 : W := mkw 0x0842ffff12527fcc 0xb4210bfffc4949ff 0x0000ffff00003fc7 0x080003fffc0000ff

def z858 : W := mkw 0xe73490c7c9c9c9ca 0xd39cd2431f272727 0x463011c741c1c1c9 0x0118c0471d070707

def z859 : W := mkw 0x0160b02dc01b5b48 0x100582c0b7006d6d 0x01f0f03fc03fffff 0x1c07c3c0ff00ffff

def z860 : W := mkw 0x18cb6e7936f6f6d0 0x8c632db9e4dbdbdb 0xf9fffe3fffffffff 0xffe7fff8ffffffff

def z861 : W := mkw 0x18c96a6936f6f6d0 0x8c6325a9a4dbdbdb 0xb9c0e000ffffffff 0x46e7038003ffffff

def z862 : W := mkw 0xfffefdb600020201 0x7bfffbf6d8000808 0xffffffff800e0e12 0xfbfffffffe003838

def z863 : W := mkw 0x3e9e4d9200000001 0x68fa793648000000 0x3e0f1fff00000000 0x28f83c7ffc000000

def z864 : W := mkw 0x0842ffff12527fcd 0x38210bfffc4949ff 0x0000ffff00003fc7 0x080003fffc0000ff

def z865 : W := mkw 0xffbedd9600000001 0x7bfefb7658000000 0x7e3f1fff00000000 0xb9f8fc7ffc000000

def z866 : W := mkw 0x00010249f6ffffd8 0x8400040927dbffff 0x00000000ffffffff 0x0400000003ffffff

def z867 : W := mkw 0xc0019249f0f0f9c0 0x8700064927c3c3e7 0xc000f000f1f1ffef 0xcf0003c003c7c7ff

def z868 : W := mkw 0xf69d0000eda48000 0x03da740003b69200 0xffff0000ffffc038 0xf7fffc0003ffff00

def z869 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0xc7f0ffffc03fffff 0xff1fc3ffff00ffff

def z870 : W := mkw 0xfffcf92400000000 0x73fff3e490000000 0xffffffff00000000 0xfbfffffffc000000

def z871 : W := mkw 0x18cb6e3936b6f650 0x8c632db8e4dadbd9 0xb9cfee38be3ffe3e 0xfee73fb8e2f8fff8

def z872 : W := mkw 0xe560b02dc01b5b48 0x139582c0b7006d6d 0xfff0f03fc03fffff 0xffffc3c0ff00ffff

def z873 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0x47ffffff00000000 0x191ffffffc000000

def z874 : W := mkw 0x3ffefdb600000001 0x78fffbf6d8000000 0x3fffffff00000000 0x38fffffffc000000

def z875 : W := mkw 0x18cb6e7836f6b690 0x8c632db9e0dbdada 0xb9cfee38bffe3e36 0xfee73fb8e2fff8f8

def z876 : W := mkw 0x00010249367676d0 0x8400040924d9d9db 0x00000000be3e3ff7 0x0400000002f8f8ff

def z877 : W := mkw 0x08004a40db402d84 0x00200129036d00b6 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z878 : W := mkw 0xf7feb4b600000000 0x53dffad2d8000000 0xffffffff00000000 0xfbfffffffc000000

def z879 : W := mkw 0x3ffe6db600000001 0x78fff9b6d8000000 0x7fff1fff00000000 0xb9fffc7ffc000000

def z880 : W := mkw 0x021606db10d0f0c0 0x8408581b6c4343c3 0x463f1fff41c1f1cd 0xb918fc7ffd0707c7

def z881 : W := mkw 0xe616049200000000 0x0398581248000000 0xfe3f1fff00000000 0xfbf8fc7ffc000000

def z882 : W := mkw 0x3edefdb600000001 0x78fb7bf6d8000000 0xbfcfffff00000000 0xfaff3ffffc000000

def z883 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0x7fff00007fffc038 0x31fffc0001ffff00

def z884 : W := mkw 0x0216049200808000 0x0008581248020200 0x463f1fff41c1c008 0xb918fc7ffd070700

def z885 : W := mkw 0xfffefdb6c9090001 0x7bfffbf6db242400 0xffffffffffffc038 0xffffffffffffff00

def z886 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xbfff0000bfffc038 0x72fffc0002ffff00

def z887 : W := mkw 0xfffefdb60b000405 0x7bfffbf6d82c0010 0xffffffff0e000000 0xfbfffffffc380000

def z888 : W := mkw 0xfffefdb6c9898003 0x7bfffbf6db262600 0xffffffffc1ffc038 0xffffffffff07ff00

def z889 : W := mkw 0xf7bd9004edad890a 0x53def64013b6b624 0xffff0000ffffc038 0xf7fffc0003ffff00

def z890 : W := mkw 0x18cb6ebb36367650 0x8c632dbaecd8d9d9 0xb9cfee3fbe3e3e36 0xfee73fb8fef8f8f8

def z891 : W := mkw 0x3ede6db600000001 0x78fb79b6d8000000 0x3e0f0fff00000000 0x20f83c3ffc000000

def z892 : W := mkw 0x18c9682826361610 0x086325a0a098d858 0xb9cfe038be3e3e36 0xfee73f80e2f8f8f8

def z893 : W := mkw 0x0001024934f6f2d0 0x8400040924d3dbcb 0x0000000071fff1fd 0x0400000001c7ffc7

def z894 : W := mkw 0x0160202dc01b5b48 0x10058080b7006d6d 0x81f0e03fc03fffff 0xde07c380ff00ffff

def z895 : W := mkw 0x129e049200000001 0x484a781248000000 0x463f1fff00000000 0xb918fc7ffc000000

def z896 : W := mkw 0xe73491c7c9c9c9cc 0xb39cd2471f272727 0x463011c741c1c1c9 0x0118c0471d070707

def z897 : W := mkw 0x2c00db401b402d84 0x20b0036d006d00b6 0xbe00ffc0bfc03fc7 0xeef803ff02ff00ff

def z898 : W := mkw 0x2c004b401b402484 0x20b0012d006d0092 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z899 : W := mkw 0x0001024930fbf2c8 0x8400040924c3efcb 0x0000000071fff1fd 0x0400000001c7ffc7

def z900 : W := mkw 0xc160b02d001b5b48 0x130582c0b4006d6d 0xc1f0f03f003fffff 0xdb07c3c0fc00ffff

def z901 : W := mkw 0xed20db40db492d84 0x23b4836d036d24b6 0xffc0ffc0ffce3fd7 0xefff03ff03ff38ff

def z902 : W := mkw 0xfffefdb6040d0003 0x7bfffbf6d8103400 0xffffffff000e0010 0xfbfffffffc003800

def z903 : W := mkw 0x0336049600000001 0x500cd81258000000 0x463f1fff00000000 0xb918fc7ffc000000

def z904 : W := mkw 0xe7349000c9898902 0x439cd24003262624 0x4630100041c1c1c9 0x0118c04001070707

def z905 : W := mkw 0x13be049200000000 0x404ef81248000000 0x47ff1fff00000000 0xb91ffc7ffc000000

def z906 : W := mkw 0xfde9fb6d30f0f0c1 0xfff7a7edb4c3c3c3 0xb9c0e00071f1f1ed 0x46e7038001c7c7c7

def z907 : W := mkw 0xd3bd0000e4ad8000 0x034ef4000392b600 0xffff0000ffffc038 0xf7fffc0003ffff00

def z908 : W := mkw 0x369d00002da48002 0x40da740000b69200 0xffff0000ffffc038 0xf7fffc0003ffff00

def z909 : W := mkw 0x3e9f4fd23fe4a494 0xacfa7d3f48ff9292 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z910 : W := mkw 0xfffefdb6c00b0b09 0x7bfffbf6db002c2c 0xffffffffc03fce3a 0xffffffffff00ff38

def z911 : W := mkw 0x0001024930f0f0c0 0x8400040924c3c3c3 0x0000000031f1c028 0x0000000000c7c700

def z912 : W := mkw 0x2e164d9200000000 0x20b8593648000000 0x7e3f1fff00000000 0xb9f8fc7ffc000000

def z913 : W := mkw 0x0217049b20b0d040 0x00085c126c82c341 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z914 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xffff1000fffff1fd 0xfffffc4003ffffc7

def z915 : W := mkw 0x021606db105070c0 0x0008581b6c4141c3 0x463f1fff71f1f1ed 0xbd18fc7ffdc7c7c7

def z916 : W := mkw 0x3e9e4d9bc01b5b49 0x68fa79366f006d6d 0x3e0f0fc0c03fffff 0x24f83c3f0300ffff

def z917 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xffffffff80003e06 0xfffffffffe0000f8

def z918 : W := mkw 0xed20db44db402d85 0x73b4836d136d00b6 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z919 : W := mkw 0x0002049200000000 0x0000081248000000 0x000f1fff00000000 0xb8003c7ffc000000

def z920 : W := mkw 0x00010249f0f9f9c8 0x8400040927c3e7e7 0x0000000071f1f1ed 0x0400000001c7c7c7

def z921 : W := mkw 0xe560b12dc91b5b4c 0x339582c4b7246d6d 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z922 : W := mkw 0xf7feb5b600000001 0x7bdffad6d8000000 0x47ff1fff00000000 0xb91ffc7ffc000000

def z923 : W := mkw 0xf7bd0000edad8902 0x43def40003b6b624 0xffff0000ffffffff 0xf7fffc0003ffffff

def z924 : W := mkw 0x0a566cb200000000 0x082959b2c8000000 0x463fffff00000000 0xb918fffffc000000

def z925 : W := mkw 0xec00db40db492d84 0x23b0036d036d24b6 0xfe00ffc0ffffffff 0xeff803ff03ffffff

def z926 : W := mkw 0x18ca6e3812123600 0x086329b8e04848d8 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z927 : W := mkw 0xc216949200000000 0x03085a5248000000 0xc63fffff00000000 0xfb18fffffc000000

def z928 : W := mkw 0xfffefdb600000901 0x7bfffbf6d8000024 0xffffffff00003fc7 0xfbfffffffc0000ff

def z929 : W := mkw 0xee16dd92cb000d04 0x23b85b764b2c0034 0xfe3fffff8e000e02 0xfbf8fffffe380038

def z930 : W := mkw 0x0842ff7d12527fdc 0x3c210bfdf44949ff 0x0000ffff00003fc7 0x080003fffc0000ff

def z931 : W := mkw 0x021706db36f4f4d0 0x84085c1b6cdbd3d3 0x463f1fff7ff1f1ed 0xbd18fc7ffdffc7c7

def z932 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xffff1fc0ffffc038 0xfffffc7f03ffff00

def z933 : W := mkw 0x18ca6c3806161610 0x086329b0e0185858 0xb9cfee388e3e3e36 0xfee73fb8e238f8f8

def z934 : W := mkw 0x3e9f4fd23fe4a487 0x68fa7d3f48ff9292 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z935 : W := mkw 0x18894a0836363610 0x0462252820d8d8d8 0xb9cfee00be3e3e36 0xfee73fb802f8f8f8

def z936 : W := mkw 0xfffefdb6cd0d0003 0x7bfffbf6db343400 0xffffffffffce0010 0xffffffffffff3800

def z937 : W := mkw 0xe7349004c989890a 0x539cd24013262624 0x4630000041c1c008 0x0118c00001070700

def z938 : W := mkw 0x0216049200000000 0x0008581248000000 0x463f1fff4031c028 0xbd18fc7ffd00c700

def z939 : W := mkw 0x18cb6efb36f6f6d0 0x8c632dbbecdbdbdb 0xb9cfffffffffffff 0xfee73fffffffffff

def z940 : W := mkw 0xfffefdb6c9000001 0x7bfffbf6db240000 0xffffffff41c00000 0xfbfffffffd070000

def z941 : W := mkw 0xfffefdb602000d05 0x7bfffbf6d8080034 0xffffffff00000e02 0xfbfffffffc000038

def z942 : W := mkw 0xfffe6db600000001 0x7bfff9b6d8000000 0xffff0fff00000000 0xf3fffc3ffc000000

def z943 : W := mkw 0xfffefdb6cd8d8003 0x7bfffbf6db363600 0xffffffffcfcfc018 0xfbffffffff3f3f00

def z944 : W := mkw 0xc336049200000000 0x030cd81248000000 0xc7ff1fff00000000 0xfb1ffc7ffc000000

def z945 : W := mkw 0xfffefdb6cd0f0b0b 0x7bfffbf6db343c2c 0xffffffff8e0e0e12 0xfbfffffffe383838

def z946 : W := mkw 0xec004a40db402480 0x03b00129036d0092 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z947 : W := mkw 0x18cb6c3826361610 0x0c632db0e098d858 0xb9cfee388e3e0e32 0xfae73fb8e238f838

def z948 : W := mkw 0xfde8f924cf0f0f1c 0x3bf7a3e4933c3c3c 0xb9c0e0008e0e0e12 0x42e7038002383838

def z949 : W := mkw 0xf7bd9004edad8002 0x53def64013b6b600 0xffff1007ffffc038 0xf7fffc401fffff00

def z950 : W := mkw 0x1089000024240000 0x0042240000909000 0xb9cfe000be3e3e36 0xfee73f8002f8f8f8

def z951 : W := mkw 0xfffe6cb200000000 0x4bfff9b2c8000000 0xffffffff00000000 0xfbfffffffc000000

def z952 : W := mkw 0xfffefdb6c0000001 0x7bfffbf6db000000 0xffffffffc0000000 0xffffffffff000000

def z953 : W := mkw 0xe7349187c989c94b 0x739cd2461f262725 0x463011c741c1c1c9 0x0118c0471d070707

def z954 : W := mkw 0xed20db40db492d86 0x63b4836d036d24b6 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z955 : W := mkw 0xf7bd9000edad8002 0x43def64003b6b600 0xfffff000ffffc038 0xffffffc003ffff00

def z956 : W := mkw 0x037624b600000000 0x100dd892d8000000 0x47ff1fff00000000 0xb91ffc7ffc000000

def z957 : W := mkw 0xfffefdb604060211 0x7bfffbf6d8101808 0xffffffff000e0010 0xfbfffffffc003800

def z958 : W := mkw 0xffbedd9200000000 0x63fefb7648000000 0xffffffff00000000 0xfbfffffffc000000

def z959 : W := mkw 0xc1210249f0f9f0c0 0x8704840927c3e7c3 0xc1f00000f1fff1fd 0xd707c00003c7ffc7

def z960 : W := mkw 0xfffefdb6c9000905 0x7bfffbf6db240024 0xffffffff00000000 0xfbfffffffc000000

def z961 : W := mkw 0xfffefdb6c9000901 0x7bfffbf6db240024 0xffffffffffc03fc7 0xffffffffffff00ff

def z962 : W := mkw 0x13bd000024ad8002 0x404ef4000092b600 0xffff0000ffffc038 0xf7fffc0003ffff00

def z963 : W := mkw 0xfccafdb600000001 0x3bf32bf6d8000000 0xffcfffff00000000 0xfbff3ffffc000000

def z964 : W := mkw 0x0001024932f2f6d0 0x8400040924cbcbdb 0x0000000071f1ffef 0x0400000001c7c7ff

def z965 : W := mkw 0xf7bd9000edad8902 0x43def64003b6b624 0xffffe000ffffce3a 0xf7ffff8003ffff38

def z966 : W := mkw 0xc336949600000000 0x130cda5258000000 0x463f1fff00000000 0xb918fc7ffc000000

def z967 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xbfffefff00000000 0x72ffffbffc000000

def z968 : W := mkw 0xd3feb4b600000001 0x5b4ffad2d8000000 0xc7ffffff00000000 0xfb1ffffffc000000

def z969 : W := mkw 0xfffefdb6c0000901 0x7bfffbf6db000024 0xffffffff400001c1 0xfbfffffffd000007

def z970 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0x81f0f03f803fffff 0x5a07c3c0fe00ffff

def z971 : W := mkw 0xfffefdb6c60f0f19 0x7bfffbf6db183c3c 0xffffffff8e0e0e12 0xfbfffffffe383838

def z972 : W := mkw 0xe7350000e9a98000 0x039cd40003a6a600 0xffff0000ffffc038 0xf7fffc0003ffff00

def z973 : W := mkw 0x021604db00d0d0c0 0x800858136c034343 0x463f1fff41f1f1ed 0xbd18fc7ffd07c7c7

def z974 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xf9ffee38fe3ffe3e 0xffe7ffb8e3f8fff8

def z975 : W := mkw 0x10c9202024260200 0x0043248080909808 0xb9cfe000be3e0e32 0xf6e73f8002f8f838

def z976 : W := mkw 0xfdeafd3400000000 0x3bf7abf4d0000000 0xffffffff00000000 0xfbfffffffc000000

def z977 : W := mkw 0x0001024934f4f0c0 0x8400040924d3d3c3 0x00000000fffff1fd 0x0400000003ffffc7

def z978 : W := mkw 0xec00d900c9000900 0x23b0036403240024 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z979 : W := mkw 0x0a164d9200000001 0x2828593648000000 0x463f1fff00000000 0xb918fc7ffc000000

def z980 : W := mkw 0x3e9e4d9200000001 0x68fa793648000000 0x3e3f0fff00000000 0x30f8fc3ffc000000

def z981 : W := mkw 0xe7349145c9c9c9ce 0x739cd24517272727 0x463011c741c1c1c9 0x0118c0471d070707

def z982 : W := mkw 0x3e9f4fd23fe4a486 0xe4fa7d3f48ff9292 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z983 : W := mkw 0x00010249fffdfdc6 0x8400040927fff7f7 0x00000000ffffffff 0x0400000003ffffff

def z984 : W := mkw 0x0001024930f0f0c0 0x8400040924c3c3c3 0x4000100071f1f1ed 0x8d00004001c7c7c7

def z985 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0x7fff1fff00000000 0x31fffc7ffc000000

def z986 : W := mkw 0x18cb6e3036262610 0x0c632db8c0d89898 0xb9cfee00be3e0e32 0xf6e73fb802f8f838

def z987 : W := mkw 0x37bd00002dad8002 0x40def40000b6b600 0xbfff0000bfffc038 0xf6fffc0002ffff00

def z988 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xb9cfee00be3e3e36 0x66e73fb802f8f8f8

def z989 : W := mkw 0x025624b200000000 0x00095892c8000000 0xc7ffffff00000000 0xfb1ffffffc000000

def z990 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xffffffff400031c5 0xfffffffffd0000c7

def z991 : W := mkw 0xe560b12dc01b5b48 0x339582c4b7006d6d 0xc7f0f1ffc03fffff 0xdf1fc3c7ff00ffff

def z992 : W := mkw 0x369e049200000000 0x40da781248000000 0x7e3f1fff00000000 0xb9f8fc7ffc000000

def z993 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xbfcf0000ffffc038 0x66ff3c0003ffff00

def z994 : W := mkw 0xfde8f924cd0f0b0b 0x7bf7a3e493343c2c 0xb9c0e0008e0e0e12 0x42e7038002383838

def z995 : W := mkw 0x0216049200000000 0x0008581248000000 0x003f1fff00000000 0x1800fc7ffc000000

def z996 : W := mkw 0x188b4e1836343400 0x04622d3860d8d0d0 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z997 : W := mkw 0x13ff24bf24bfd24a 0xd44ffc92fc92ff49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z998 : W := mkw 0x3e9f4fd236e4a491 0xecfa7d3f48db9292 0x3e0f0fc03fc00000 0x20f83c3f00ff0000

def z999 : W := mkw 0xef36dd9600000001 0x73bcdb7658000000 0xfe3fffff00000000 0xfbf8fffffc000000

def z1000 : W := mkw 0xed20db44db402d84 0x33b4836d136d00b6 0xfe30ffc7ffc03fc7 0xeff8c3ff1fff00ff

def z1001 : W := mkw 0x13ff24bf24bfd24b 0x584ffc92fc92ff49 0x01ff003f003fc038 0x1007fc00fc00ff00

def z1002 : W := mkw 0x021606d310c0e0c0 0x8008581b4c430383 0x463f1fff71c1f1cd 0xbd18fc7ffdc707c7

def z1003 : W := mkw 0x0001024930f0f0c0 0x8400040924c3c3c3 0x4600000071f1f1ed 0xa518000001c7c7c7

def z1004 : W := mkw 0xf7bd9100edad8002 0x63def64403b6b600 0xffff11c0ffffc038 0xf7fffc4703ffff00

def z1005 : W := mkw 0x18cb6c3824361200 0x08632db0e090d848 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z1006 : W := mkw 0xec00db4012402480 0x23b0036d00490092 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z1007 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xb9cfee388e3e3e36 0x5ae73fb8e238f8f8

def z1008 : W := mkw 0x0a16dd9200000000 0x20285b7648000000 0x463fffff00000000 0xb918fffffc000000

def z1009 : W := mkw 0x18cb6efa36763690 0x8c632dbbe8d9d8da 0xb9cfeff8be3e3e36 0xfee73fbfe2f8f8f8

def z1010 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0x463f1fff71f1c1e9 0x3118fc7ffdc7c707

def z1011 : W := mkw 0x00010249ffffffce 0x0000040927ffffff 0x00000000ffffffff 0x0400000003ffffff

def z1012 : W := mkw 0xfffefdb609000001 0x7bfffbf6d8240000 0xffffffff3fc00000 0xfbfffffffcff0000

def z1013 : W := mkw 0xe560b12dc01b5b49 0x739582c4b7006d6d 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z1014 : W := mkw 0xfffefdb609808003 0x7bfffbf6d8260200 0xffffffff01c00000 0xfbfffffffc070000

def z1015 : W := mkw 0x188b4e1036242410 0x0c622d3840d89090 0xb9cfee00be3e3e36 0xfee73fb802f8f8f8

def z1016 : W := mkw 0x021706db34f6f2d0 0x84085c1b6cd3dbcb 0x463f1fff71fff1fd 0xbd18fc7ffdc7ffc7

def z1017 : W := mkw 0x00010249f0f9f0c0 0x8400040927c3e7c3 0x00000000f1fff1fd 0x0400000003c7ffc7

def z1018 : W := mkw 0x0216049200000000 0x0008581248000000 0x063f0fff00000000 0x3018fc3ffc000000

def z1019 : W := mkw 0x2c004b40db402d84 0x20b0012d036d00b6 0xbe00efc0ffc03fc7 0xeef803bf03ff00ff

def z1020 : W := mkw 0x18cb6e7836763690 0x0c632db9e0d9d8da 0xbfcfeff8bffe3e36 0xfeff3fbfe2fff8f8

def z1021 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xffffffffbe000000 0xfffffffffef80000

def z1022 : W := mkw 0xc160b024c0090900 0x130582c093002424 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z1023 : W := mkw 0x0842fffb12527fd4 0xac210bffec4949ff 0x0000ffff00003fc7 0x080003fffc0000ff

def z1024 : W := mkw 0x18c96a2036262610 0x086325a880d89898 0xb9cfee00be3e3e36 0xfee73fb802f8f8f8

def z1025 : W := mkw 0x10cb263834363200 0x04432c98e0d0d8c8 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z1026 : W := mkw 0x0001024930f2fbc8 0x8400040924c3cbef 0x0000000071f1ffef 0x0400000001c7c7ff

def z1027 : W := mkw 0xfffefdb6c0090001 0x7bfffbf6db002400 0xffffffff4001c008 0xfbfffffffd000700

def z1028 : W := mkw 0x0842feff12527fd8 0x9c210bfbfc4949ff 0x0000ffff00003fc7 0x080003fffc0000ff

def z1029 : W := mkw 0x0800db4012402d84 0x2020036d004900b6 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z1030 : W := mkw 0x13fe24b600000001 0x584ff892d8000000 0x07ff0fff00000000 0x301ffc3ffc000000

def z1031 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xffcfee38fffe3e36 0xffff3fb8e3fff8f8

def z1032 : W := mkw 0xf7bd0000edad8002 0x43def40003b6b600 0xffff103fffffc038 0xfffffc40ffffff00

def z1033 : W := mkw 0x1bfe6cb600000001 0x586ff9b2d8000000 0xffffffff00000000 0xfbfffffffc000000

def z1034 : W := mkw 0xf4890000edad8002 0x03d2240003b6b600 0xffcf0000ffffc038 0xf7ff3c0003ffff00

def z1035 : W := mkw 0xe616959200000000 0x23985a5648000000 0x463f1fff00000000 0xb918fc7ffc000000

def z1036 : W := mkw 0x1bfefdb600000001 0x786ffbf6d8000000 0x47ffffff00000000 0xb91ffffffc000000

def z1037 : W := mkw 0x00010249f0f0f9c0 0x8400040927c3c3e7 0x00000000f1f1ffef 0x0400000003c7c7ff

def z1038 : W := mkw 0xc1209009c0195940 0x0304824027006565 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z1039 : W := mkw 0x0001024932f0f4c0 0x8400040924cbc3d3 0x00000000fff1ffef 0x0400000003ffc7ff

def z1040 : W := mkw 0xc160b02dc01b5b48 0x130582c0b7006d6d 0x41f0f03f403fffff 0x1907c3c0fd00ffff

def z1041 : W := mkw 0xfde8f924cb0b0f0d 0x7bf7a3e4932c2c3c 0xb9c0e0008e0e0e12 0x42e7038002383838

def z1042 : W := mkw 0x18cb6fba36363611 0x2c632dbee8d8d8d8 0xb9cfeff8be3e3e36 0xfee73fbfe2f8f8f8

def z1043 : W := mkw 0x129d0000edad8002 0x004a740003b6b600 0xffff0000ffffc038 0xf7fffc0003ffff00

def z1044 : W := mkw 0xe73491c3c9c9c9c6 0xe39cd2470f272727 0x463011c741c1c1c9 0x0118c0471d070707

def z1045 : W := mkw 0xfffefdb6cf0f0613 0x7bfffbf6db3c3c18 0xffffffff8e0e0e12 0xfbfffffffe383838

def z1046 : W := mkw 0x18cafdb600000001 0x38632bf6d8000000 0x01cfffff00000000 0x18073ffffc000000

def z1047 : W := mkw 0xfffefdb6c00b0b09 0x7bfffbf6db002c2c 0xffffffffc00e3fd7 0xffffffffff0038ff

def z1048 : W := mkw 0x1889480026240400 0x0062252000989010 0xb9cfe000be3e0e32 0xf6e73f8002f8f838

def z1049 : W := mkw 0x12de24b200000000 0x084b7892c8000000 0x47ff1fff00000000 0xb91ffc7ffc000000

def z1050 : W := mkw 0xfffefdb6cb0b0f0d 0x7bfffbf6db2c2c3c 0xffffffff8e0e0e12 0xfbfffffffe383838

def z1051 : W := mkw 0x025624b600000001 0x18095892d8000000 0x463f1fff00000000 0xb918fc7ffc000000

def z1052 : W := mkw 0x00010249ff7f7fdc 0x0400040927fdfdff 0x00000000ffffffff 0x0400000003ffffff

def z1053 : W := mkw 0x1a9e4c9200000000 0x086a793248000000 0x7e3f1fff00000000 0xb9f8fc7ffc000000

def z1054 : W := mkw 0x3edefdb600000001 0x78fb7bf6d8000000 0x7e3fffff00000000 0xb9f8fffffc000000

def z1055 : W := mkw 0xfedefdb600000001 0x7bfb7bf6d8000000 0xfe0fffff00000000 0xebf83ffffc000000

def z1056 : W := mkw 0xfffefdb6cd0d0003 0x7bfffbf6db343400 0xffffffffce3fc038 0xffffffffff38ff00

def z1057 : W := mkw 0x37bd00002dad8002 0x40def40000b6b600 0x7fff00007fffc038 0xb5fffc0001ffff00

def z1058 : W := mkw 0xdbfefcb600000000 0x1b6ffbf2d8000000 0xffffffff00000000 0xfbfffffffc000000

def z1059 : W := mkw 0xf7bd9104edad8003 0x73def64413b6b600 0xffff0000ffffc038 0xf7fffc0003ffff00

def z1060 : W := mkw 0x18cb6e3836363610 0x0c632db8e0d8d8d8 0xffcffff8be3e3e36 0xffff3fffe2f8f8f8

def z1061 : W := mkw 0x0001024930f0f0c0 0x8400040924c3c3c3 0x0000000031c031c5 0x0000000000c700c7

def z1062 : W := mkw 0x18c9682026260610 0x086325a080989818 0xb9cfe0008e3e0e32 0x52e73f800238f838

def z1063 : W := mkw 0x1bfefdb600000001 0x786ffbf6d8000000 0xb9ffffff00000000 0xfae7fffffc000000

def z1064 : W := mkw 0x0842fdb600000001 0x38210bf6d8000000 0x000fffff00000000 0xb8003ffffc000000

def z1065 : W := mkw 0x18cb6e3036262610 0x0c632db8c0d89898 0xb9cfee00be0e3e16 0xeee73fb802f838f8

def z1066 : W := mkw 0xc376b4b6c00b0b08 0x130ddad2db002c2c 0xc7ffffff800e0e12 0xfb1ffffffe003838

def z1067 : W := mkw 0xe4010249f9f0f0c0 0x8790040927e7c3c3 0xfe000000fff1f1ed 0xe7f8000003ffc7c7

def z1068 : W := mkw 0xfedefdb200000000 0x2bfb7bf6c8000000 0xffffffff00000000 0xfbfffffffc000000

def z1069 : W := mkw 0x18cb6e3936367650 0x0c632db8e4d8d9d9 0xb9cffe3fbe3e3ff7 0xfee73ff8fef8f8ff

def z1070 : W := mkw 0xec00db40db402d84 0x23b0036d036d00b6 0xbe00ffc0bfc03fc7 0x6af803ff02ff00ff

def z1071 : W := mkw 0xe73491c6c9c98987 0x739cd2471b272626 0x463011c741c1c1c9 0x0118c0471d070707

def z1072 : W := mkw 0x2c00db401b402d84 0x20b0036d006d00b6 0x7e00ffc07fc03fc7 0xadf803ff01ff00ff

def z1073 : W := mkw 0xfffefdb6cb000d05 0x7bfffbf6db2c0034 0xffffffffffc00e02 0xffffffffffff0038

def z1074 : W := mkw 0xf7bd9100edad8906 0x63def64403b6b624 0xffff0000ffffc038 0xf7fffc0003ffff00

def z1075 : W := mkw 0x021706db32f2f6d0 0x84085c1b6ccbcbdb 0x463f1fff71f1ffef 0xbd18fc7ffdc7c7ff

def z1076 : W := mkw 0x0842ffff125276d1 0xbc210bfffc4949db 0x0000ffff00003fc7 0x080003fffc0000ff

def z1077 : W := mkw 0xee56fdb600000001 0x3bb95bf6d8000000 0xfe3fffff00000000 0xfbf8fffffc000000

def z1078 : W := mkw 0xf7be0492cd0d0002 0x43def8124b343400 0xffff1fff8e0e0010 0xfbfffc7ffe383800

def z1079 : W := mkw 0x0256b4b600000000 0x10095ad2d8000000 0x463fffff00000000 0xb918fffffc000000

def z1080 : W := mkw 0x0a164c9200000000 0x0028593248000000 0xfe3fffff00000000 0xfbf8fffffc000000

def z1081 : W := mkw 0x0215024930f0f0c0 0x8408540924c3c3c3 0x4630000071f1f1ed 0x0518c00001c7c7c7

def z1082 : W := mkw 0x0040b02d00125b48 0x100102c0b400496d 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z1083 : W := mkw 0x0160b02d001b5b48 0x100582c0b4006d6d 0x41f0f03f403fffff 0x9d07c3c0fd00ffff

def z1084 : W := mkw 0xdbfefdb600000001 0x7b6ffbf6d8000000 0xc1ffffff00000000 0xdb07fffffc000000

def z1085 : W := mkw 0x021706db30f0f0c0 0x84085c1b6cc3c3c3 0x463f1fff71c1f1cd 0x2918fc7ffdc707c7

def z1086 : W := mkw 0xe7360492c9898002 0x439cd8124b262600 0x463f1fff41c1c008 0xb918fc7ffd070700

def z1087 : W := mkw 0x021706db34f4f0c0 0x84085c1b6cd3d3c3 0x463f1ffffffff1fd 0xbd18fc7fffffffc7

def z1088 : W := mkw 0x18cb6e3d36367658 0x1c632db8f4d8d9d9 0xb9cfee3fbe3e3e36 0xfee73fb8fef8f8f8

def z1089 : W := mkw 0xc3360492c0090000 0x030cd8124b002400 0xc7ff1fffc03fc038 0xff1ffc7fff00ff00

def z1090 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xbfcfffff00000000 0x6aff3ffffc000000

def z1091 : W := mkw 0x18cb6e79367676d0 0x8c632db9e4d9d9db 0xb9cfee38be3e3ff7 0xfee73fb8e2f8f8ff

def z1092 : W := mkw 0x18ca6c3006060610 0x086329b0c0181818 0xb9cfe0388e0e0e12 0x52e73f80e2383838

def z1093 : W := mkw 0x18c8682006060610 0x086321a080181818 0xb9cfe0008e0e0e12 0xf2e73f8002383838

def z1094 : W := mkw 0xef76fdb600000001 0x7bbddbf6d8000000 0x463fffff00000000 0xb918fffffc000000

def z1095 : W := mkw 0xfffefdb600898003 0x7bfffbf6d8022600 0xffffffff0001c008 0xfbfffffffc000700

def z1096 : W := mkw 0xfffefdb6c0090901 0x7bfffbf6db002424 0xffffffffc03fffff 0xffffffffff00ffff

def z1097 : W := mkw 0x021704db20f0d0c0 0x84085c136c83c343 0x463f1fff41f1c1e9 0xb918fc7ffd07c707

def z1098 : W := mkw 0x18cb6c3026260610 0x0c632db0c0989818 0xb9cfe0008e0e0e12 0x42e73f8002383838

def z1099 : W := mkw 0x18cb6c3826361610 0x0c632db0e098d858 0xb9cfe0388e3e3e36 0xdee73f80e238f8f8

def z1100 : W := mkw 0x18c96a2836363600 0x006325a8a0d8d8d8 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z1101 : W := mkw 0x00010249f9f0f0c0 0x8400040927e7c3c3 0x00000000fff1f1ed 0x0400000003ffc7c7

def z1102 : W := mkw 0xfffefdb602000401 0x7bfffbf6d8080010 0xffffffff8e000e02 0xfbfffffffe380038

def z1103 : W := mkw 0x00010249307070c0 0x8400040924c1c1c3 0x00000000303031e5 0x0400000000c0c0c7

def z1104 : W := mkw 0xc160b02dc91b5b48 0x130582c0b7246d6d 0xc1f0f03fffffffff 0xdf07c3c0ffffffff

def z1105 : W := mkw 0xe4009240d9402980 0x03900249036500a6 0xfe00ffc0ffc03fc7 0xeff803ff03ff00ff

def z1106 : W := mkw 0xe7350249f9f9f0c2 0xc79cd40927e7e7c3 0x4630000071f1f1ed 0x0518c00001c7c7c7

def z1107 : W := mkw 0x021704d320e0c0c0 0x80085c134c838303 0x463f1fff71f1c1e9 0xbd18fc7ffdc7c707

def z1108 : W := mkw 0xfffefdb600000001 0x7bfffbf6d8000000 0xb9ffffff00000000 0x5ae7fffffc000000

def z1109 : W := mkw 0xe7349100c9898906 0x639cd24403262624 0x4630000041c1c008 0x0118c00001070700

def z1110 : W := mkw 0x37bd0000edad8002 0x40def40003b6b600 0x3fff0000ffffc038 0x34fffc0003ffff00

def z1111 : W := mkw 0xfffefdb6c0090909 0x7bfffbf6db002424 0xffffffff00000000 0xfbfffffffc000000

def z1112 : W := mkw 0x0001024930f2f2c0 0x8400040924c3cbcb 0x00000000f1ffffff 0x0400000003c7ffff

def z1113 : W := mkw 0x18cb6efb367676d0 0x8c632dbbecd9d9db 0xf9fffffffe3fffff 0xffe7fffffff8ffff

def z1114 : W := mkw 0x00010249fffff6d2 0x8400040927ffffdb 0x00000000ffffffff 0x0400000003ffffff

def z1115 : W := mkw 0xfffefdb6c9000001 0x7bfffbf6db240000 0xffffffff8e000000 0xfbfffffffe380000

def z1116 : W := mkw 0xc160b02d00125240 0x130582c0b4004949 0xc1f0f03fc03fffff 0xdf07c3c0ff00ffff

def z1117 : W := mkw 0xfffefdb6c9898003 0x7bfffbf6db262600 0xffffffffffc1c008 0xffffffffffff0700

def z1118 : W := mkw 0xf7fe24b600000001 0x5bdff892d8000000 0xffff1fff00000000 0xfbfffc7ffc000000

def z1119 : W := mkw 0xc2169492c0000900 0x03085a524b000024 0xc63fffffc0003fc7 0xff18ffffff0000ff

def z1120 : W := mkw 0xd9eafdb600000001 0x3b67abf6d8000000 0xf9ffffff00000000 0xfbe7fffffc000000

def z1121 : W := mkw 0x00010249fff6ffd4 0x8400040927ffdbff 0x00000000ffffffff 0x0400000003ffffff

def z1122 : W := mkw 0xfffefdb600808001 0x7bfffbf6d8020200 0xffffffff41c1c008 0xfbfffffffd070700

def z1123 : W := mkw 0x18cb6e79367676d0 0x0c632db9e4d9d9db 0xffffffffffffffff 0xffffffffffffffff

def z1124 : W := mkw 0x08436e3832323600 0x04210db8e0c8c8d8 0xb9cfee38be3e3e36 0xfee73fb8e2f8f8f8

def z1125 : W := mkw 0x021706d330e0e0c0 0x84085c1b4cc38383 0x463f1fff71c1c1c9 0xb918fc7ffdc70707

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z2,z3,z8,z4,z5,z6]),(0,[z9,z10,z1,z2,z3,z4,z5]),(0,[z11,z1,z12,z3,z4,z5,z6]),(0,[z13,z1,z2,z3,z14,z5,z6]),(0,[z1,z2,z3,z4,z15,z5,z16]),(0,[z1,z2,z3,z17,z4,z5,z6])],[(0,[z1,z2,z18,z3,z4,z5,z6]),(0,[z19,z1,z2,z20,z3,z4,z5]),(0,[z21,z1,z2,z3,z4,z15,z6])],[(0,[z1,z2,z3,z4,z5,z22,z6]),(0,[z1,z2,z23,z3,z4,z5,z24]),(0,[z10,z1,z2,z3,z25,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z26]),(0,[z1,z2,z27,z3,z4,z28,z6]),(0,[z1,z29,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z30,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z31,z6]),(0,[z1,z2,z3,z4,z32,z5,z6]),(0,[z1,z2,z3,z4,z33,z5,z6])],[(1,[z1,z2,z34,z4,z5,z6]),(0,[z35,z1,z36,z2,z3,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z6]),(0,[z10,z1,z38,z2,z3,z4,z5]),(0,[z1,z2,z39,z3,z4,z5,z6])],[(0,[z40,z1,z2,z3,z4,z41,z6]),(0,[z1,z42,z2,z3,z4,z5,z6]),(1,[z1,z43,z3,z4,z5,z6]),(0,[z1,z44,z2,z3,z4,z6,z16])],[(0,[z1,z2,z3,z4,z5,z45,z6]),(0,[z11,z10,z1,z2,z3,z4,z5])],[(0,[z1,z46,z2,z3,z4,z5,z6]),(0,[z1,z2,z47,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z48]),(0,[z1,z2,z49,z3,z4,z5,z6])]],
   [[(0,[z50,z1,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z51,z4,z5]),(0,[z1,z2,z52,z3,z4,z5,z6])],[(0,[z53,z1,z36,z2,z3,z5,z6])],[(0,[z1,z2,z3,z54,z4,z5,z6]),(0,[z1,z55,z2,z3,z4,z5,z6]),(0,[z56,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z57,z4,z5,z6]),(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z59,z4,z5,z6]),(0,[z1,z2,z4,z60,z5,z61,z6]),(1,[z1,z3,z62,z4,z5,z6]),(0,[z13,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z63,z6]),(0,[z1,z64,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z21,z11,z1,z2,z3,z4,z5]),(0,[z1,z38,z2,z3,z4,z61,z6]),(0,[z1,z65,z2,z3,z4,z5,z6])],[(0,[z1,z66,z3,z4,z5,z6,z67]),(0,[z1,z2,z68,z3,z4,z5,z6]),(0,[z69,z1,z44,z2,z3,z4,z5]),(0,[z1,z2,z3,z70,z4,z5,z6]),(1,[z1,z2,z71,z3,z4,z5])],[(0,[z1,z44,z72,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z73,z5,z6])],[(0,[z1,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z75,z4,z5,z6]),(0,[z1,z2,z3,z76,z4,z5,z6]),(0,[z77,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z78,z4,z5,z6,z67]),(0,[z1,z2,z79,z3,z4,z5,z6])]],
   [[(0,[z10,z1,z2,z80,z3,z4,z5]),(0,[z81,z1,z2,z3,z4,z5,z6]),(0,[z1,z82,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z83]),(0,[z1,z2,z3,z4,z84,z5,z6])],[(0,[z1,z85,z2,z3,z4,z5,z6]),(0,[z86,z1,z2,z3,z4,z5,z6])],[(0,[z11,z87,z1,z2,z3,z4,z5]),(0,[z88,z1,z2,z3,z4,z5,z6]),(0,[z89,z1,z90,z2,z3,z4,z6]),(0,[z10,z1,z2,z3,z4,z5,z83]),(0,[z11,z1,z2,z3,z14,z4,z5]),(0,[z91,z1,z2,z3,z4,z5,z6]),(0,[z92,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z93,z5,z6]),(0,[z11,z1,z2,z3,z4,z5,z83]),(0,[z1,z94,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z95,z5,z6]),(0,[z1,z96,z2,z3,z4,z5,z6])],[(0,[z97,z1,z2,z3,z4,z5,z6]),(0,[z89,z40,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z98,z6]),(0,[z99,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z100,z6]),(0,[z1,z101,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z102,z5,z6]),(0,[z103,z1,z2,z3,z4,z5,z6]),(0,[z104,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z105]),(1,[z1,z55,z106,z4,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z108,z4,z5,z6]),(0,[z1,z109,z2,z3,z4,z5,z6]),(0,[z110,z1,z2,z3,z4,z5,z6])],[(0,[z1,z36,z2,z3,z111,z5,z6]),(0,[z1,z112,z2,z3,z4,z5,z6]),(0,[z69,z113,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z62,z4,z5,z6]),(0,[z1,z2,z3,z114,z4,z5,z6]),(0,[z1,z2,z3,z115,z5,z116,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z117,z1,z2,z3,z4,z5,z6]),(0,[z35,z53,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z118,z6]),(0,[z10,z1,z2,z3,z119,z4,z5]),(0,[z10,z1,z36,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z120,z6]),(0,[z1,z2,z3,z4,z121,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z122,z5,z6]),(0,[z1,z2,z123,z3,z4,z5,z6]),(0,[z1,z124,z66,z3,z4,z5,z6]),(0,[z1,z2,z125,z3,z4,z5,z6]),(0,[z1,z2,z126,z3,z4,z5,z6])],[(0,[z89,z2,z3,z4,z127,z5,z6]),(0,[z1,z2,z128,z3,z4,z5,z6]),(0,[z1,z90,z2,z3,z4,z6,z16])],[(1,[z1,z2,z3,z129,z4,z5]),(0,[z1,z130,z2,z3,z4,z5,z6]),(0,[z1,z131,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z132,z4,z5,z6]),(0,[z1,z2,z3,z4,z61,z116,z6])],[(0,[z1,z2,z3,z133,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z134]),(0,[z11,z2,z3,z4,z5,z135,z6]),(0,[z1,z2,z136,z3,z4,z5,z6])],[(1,[z1,z137,z2,z3,z5,z6]),(0,[z1,z2,z3,z138,z4,z5,z6]),(0,[z139,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z140,z3,z4,z5]),(0,[z1,z141,z2,z3,z4,z5,z6])],[(0,[z1,z142,z2,z3,z4,z5,z6]),(1,[z1,z2,z143,z4,z61,z6])],[(0,[z40,z1,z90,z2,z3,z4,z6]),(0,[z10,z1,z2,z3,z4,z60,z5]),(0,[z1,z144,z2,z3,z4,z5,z6]),(0,[z145,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z14,z4,z5,z83])]],
   [[(0,[z1,z137,z2,z3,z4,z5,z6]),(0,[z11,z1,z44,z2,z3,z4,z5]),(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z1,z147,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z148])],[(1,[z1,z2,z149,z3,z4,z5]),(0,[z150,z1,z2,z3,z4,z5,z6]),(0,[z1,z151,z2,z3,z4,z5,z6])],[(0,[z1,z2,z152,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z15,z16])],[(0,[z1,z2,z3,z129,z4,z5,z6]),(0,[z153,z1,z2,z3,z4,z5,z6]),(1,[z35,z2,z3,z154,z5,z6]),(0,[z155,z1,z2,z3,z4,z5,z6]),(1,[z11,z1,z156,z3,z4,z5]),(1,[z110,z1,z2,z4,z5,z6])],[(0,[z7,z157,z1,z2,z4,z5,z6]),(0,[z11,z89,z1,z2,z3,z4,z5]),(0,[z11,z157,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z158,z4,z5,z6]),(1,[z1,z159,z38,z2,z3,z6])],[(0,[z1,z160,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z161]),(0,[z1,z2,z143,z3,z162,z5,z6])],[(0,[z1,z2,z163,z3,z4,z5,z6]),(0,[z1,z2,z27,z4,z60,z5,z6])],[(0,[z164,z1,z2,z3,z4,z5,z6]),(0,[z165,z11,z1,z2,z3,z4,z5]),(0,[z1,z55,z106,z3,z4,z5,z6]),(0,[z1,z166,z2,z3,z4,z5,z6]),(0,[z1,z2,z167,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z10,z1,z2,z106,z3,z4,z5]),(0,[z1,z2,z168,z3,z4,z5,z6]),(0,[z1,z159,z2,z3,z4,z5,z6])],[(0,[z1,z169,z3,z4,z5,z31,z6]),(0,[z1,z2,z3,z4,z170,z5,z6]),(0,[z69,z1,z171,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z172,z6]),(0,[z173,z1,z2,z3,z4,z5,z6])],[(1,[z174,z1,z2,z3,z4,z5]),(0,[z10,z1,z2,z3,z4,z5,z175]),(0,[z1,z2,z3,z4,z5,z6,z176]),(0,[z1,z2,z3,z177,z4,z5,z6]),(0,[z1,z2,z178,z3,z4,z5,z6])],[(0,[z1,z179,z3,z78,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z180])],[(0,[z1,z2,z3,z4,z5,z6,z181]),(1,[z10,z2,z3,z4,z5,z182]),(0,[z11,z1,z2,z27,z3,z4,z5]),(0,[z1,z2,z3,z183,z4,z5,z6]),(0,[z1,z44,z2,z3,z4,z5,z184])],[(0,[z10,z1,z169,z2,z3,z4,z5]),(0,[z40,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z185,z3,z4,z5,z6]),(0,[z1,z186,z2,z3,z4,z5,z6]),(0,[z1,z124,z2,z3,z111,z5,z6]),(0,[z1,z187,z2,z3,z4,z5,z6])],[(0,[z1,z36,z169,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z188,z5,z6]),(0,[z1,z2,z3,z4,z5,z189,z6]),(0,[z11,z1,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z190]),(0,[z1,z2,z3,z191,z4,z5,z6]),(0,[z1,z72,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z135,z6]),(0,[z1,z192,z2,z3,z4,z5,z6])],[(0,[z1,z66,z179,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z24]),(0,[z193,z1,z2,z3,z4,z5,z6]),(0,[z194,z11,z1,z2,z3,z4,z5]),(0,[z1,z195,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z196,z6]),(0,[z11,z56,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z197,z4,z5,z6]),(0,[z1,z198,z2,z3,z4,z5,z6]),(1,[z1,z2,z199,z4,z5,z6]),(0,[z1,z200,z2,z3,z4,z5,z6])],[(0,[z201,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z202,z6])],[(0,[z1,z2,z203,z3,z4,z5,z6]),(0,[z1,z2,z3,z204,z4,z5,z6]),(0,[z1,z2,z3,z78,z4,z5,z205]),(0,[z1,z72,z2,z20,z3,z4,z5])],[(0,[z1,z169,z3,z76,z4,z5,z6]),(0,[z1,z206,z2,z3,z4,z5,z6]),(0,[z207,z1,z2,z3,z4,z5,z6])],[(0,[z1,z208,z2,z3,z4,z5,z6]),(0,[z1,z2,z209,z3,z4,z5,z6]),(0,[z10,z2,z3,z4,z5,z6,z182]),(0,[z11,z1,z171,z2,z3,z4,z5]),(0,[z1,z210,z2,z3,z4,z5,z6])],[(0,[z211,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z212,z6]),(0,[z56,z1,z2,z3,z4,z61,z6]),(0,[z213,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z214,z1,z2,z3,z4,z5,z6]),(0,[z1,z215,z2,z3,z4,z5,z6]),(0,[z1,z216,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z217])],[(0,[z1,z2,z3,z218,z4,z5,z6]),(0,[z1,z2,z71,z3,z4,z5,z6])],[(0,[z219,z1,z2,z3,z4,z5,z6])],[(0,[z220,z1,z2,z3,z4,z5,z6]),(0,[z10,z53,z1,z2,z3,z4,z5]),(0,[z1,z221,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z222,z5,z6]),(0,[z1,z2,z3,z111,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z223,z6])],[(0,[z1,z169,z2,z3,z4,z5,z6]),(0,[z40,z2,z3,z4,z5,z41,z6]),(0,[z10,z1,z2,z224,z3,z4,z5]),(0,[z11,z1,z12,z2,z3,z4,z5]),(0,[z1,z225,z2,z3,z4,z5,z6]),(0,[z1,z2,z226,z143,z3,z5,z6])],[(0,[z7,z1,z227,z3,z4,z5,z6]),(0,[z53,z2,z3,z25,z4,z5,z6]),(0,[z1,z2,z228,z3,z4,z5,z6]),(0,[z1,z113,z2,z3,z4,z5,z6]),(0,[z229,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z143,z3,z4,z5,z230])],[(0,[z1,z2,z3,z231,z4,z5,z6]),(0,[z1,z2,z156,z3,z4,z5,z6]),(0,[z232,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z233,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z234,z4,z5,z6]),(0,[z1,z2,z3,z235,z4,z5,z6]),(0,[z19,z1,z2,z3,z4,z5,z184])],[(0,[z1,z179,z3,z4,z5,z31,z6]),(0,[z1,z2,z236,z3,z4,z5,z6]),(0,[z1,z38,z2,z237,z3,z4,z6]),(0,[z1,z2,z3,z238,z4,z5,z6])],[(0,[z1,z2,z3,z239,z4,z5,z6]),(0,[z1,z2,z3,z240,z4,z5,z6]),(0,[z1,z2,z3,z241,z4,z5,z6]),(0,[z11,z1,z66,z2,z3,z4,z5]),(0,[z11,z242,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z237,z3,z4,z5]),(0,[z1,z2,z243,z3,z4,z5,z6]),(0,[z1,z2,z237,z143,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z244,z6]),(0,[z110,z1,z2,z115,z4,z5,z6])],[(0,[z245,z10,z1,z2,z3,z4,z5]),(0,[z9,z1,z2,z3,z4,z5,z6]),(0,[z246,z1,z2,z3,z4,z5,z6]),(0,[z1,z247,z2,z3,z4,z5,z6])],[(0,[z1,z2,z248,z3,z4,z5,z6]),(0,[z89,z1,z249,z3,z4,z5,z6]),(0,[z1,z36,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z250,z4,z251,z6])],[(0,[z252,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z15,z5]),(0,[z1,z2,z3,z4,z253,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z254]),(0,[z1,z2,z3,z4,z5,z184,z83])],[(0,[z11,z1,z2,z3,z25,z4,z5]),(1,[z1,z2,z255,z3,z4,z5]),(0,[z1,z72,z2,z3,z5,z6,z83])],[(0,[z1,z2,z3,z4,z256,z5,z6]),(0,[z1,z2,z3,z257,z4,z5,z6])]],
   [[(0,[z10,z1,z2,z3,z4,z5,z6]),(0,[z11,z1,z38,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z258,z6]),(1,[z1,z124,z3,z5,z31,z6]),(0,[z1,z124,z3,z4,z5,z31,z6]),(0,[z259,z1,z2,z3,z4,z5,z6]),(0,[z1,z260,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z261]),(0,[z242,z10,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z5,z6]),(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z21,z1,z90,z2,z3,z4,z6]),(0,[z242,z1,z2,z27,z4,z5,z6]),(0,[z1,z2,z237,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z61,z6]),(0,[z1,z2,z263,z3,z4,z5,z6])],[(0,[z1,z2,z264,z3,z4,z5,z6])],[(0,[z10,z2,z179,z3,z4,z5,z6]),(0,[z1,z169,z2,z3,z129,z4,z5]),(0,[z53,z1,z2,z3,z154,z5,z6]),(0,[z1,z2,z3,z265,z4,z5,z6]),(0,[z1,z66,z2,z3,z4,z6,z67]),(0,[z1,z2,z3,z266,z4,z5,z6]),(1,[z1,z2,z125,z3,z4,z6])],[(0,[z1,z2,z3,z267,z4,z5,z6]),(0,[z1,z268,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z269]),(0,[z1,z159,z2,z3,z4,z116,z6]),(0,[z1,z2,z3,z4,z5,z270,z6])],[(0,[z1,z179,z3,z76,z4,z5,z6]),(0,[z1,z271,z2,z3,z4,z5,z6]),(0,[z1,z2,z272,z3,z4,z5,z6]),(0,[z10,z1,z2,z20,z3,z4,z5]),(0,[z273,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z274,z6])],[(0,[z275,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z25,z4,z154,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z182]),(0,[z1,z2,z3,z4,z276,z5,z6]),(0,[z1,z36,z2,z3,z5,z31,z6]),(0,[z1,z277,z2,z3,z4,z5,z6]),(0,[z56,z1,z2,z4,z60,z5,z6]),(0,[z1,z2,z3,z199,z4,z5,z6]),(0,[z278,z1,z2,z3,z4,z5,z6])],[(0,[z1,z279,z2,z3,z4,z5,z6]),(1,[z11,z10,z2,z3,z4,z5]),(0,[z1,z280,z2,z3,z78,z4,z5]),(0,[z1,z281,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z282,z4,z5,z6])]],
   [[(0,[z10,z1,z2,z3,z4,z127,z5]),(0,[z1,z2,z3,z119,z4,z5,z6]),(0,[z1,z283,z2,z3,z4,z5,z6]),(0,[z1,z2,z284,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z285,z5,z6]),(1,[z1,z90,z3,z78,z4,z6]),(0,[z1,z2,z3,z4,z15,z5,z6])],[(0,[z1,z271,z2,z179,z3,z4,z6]),(0,[z1,z106,z3,z78,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z286,z6]),(0,[z10,z1,z2,z3,z8,z4,z5]),(0,[z1,z2,z287,z3,z4,z5,z6]),(0,[z10,z1,z2,z143,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z288,z6]),(0,[z1,z2,z3,z4,z289,z5,z6]),(0,[z1,z2,z3,z4,z5,z290,z6])],[(1,[z1,z2,z3,z4,z5,z205]),(0,[z1,z159,z38,z2,z3,z5,z6])],[(0,[z11,z1,z2,z80,z3,z4,z5]),(0,[z1,z2,z291,z3,z4,z5,z6]),(0,[z1,z2,z80,z3,z4,z5,z184])],[(0,[z87,z1,z179,z3,z4,z5,z6]),(1,[z1,z227,z3,z4,z5,z6]),(0,[z1,z2,z292,z3,z4,z5,z6]),(0,[z293,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z27,z3,z60,z5,z6]),(1,[z1,z2,z226,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z294,z6]),(0,[z1,z2,z3,z115,z4,z5,z6]),(0,[z1,z2,z3,z14,z4,z5,z6])],[(0,[z245,z1,z179,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z127,z5,z6]),(0,[z1,z2,z3,z295,z4,z5,z6])],[(1,[z296,z1,z2,z3,z4,z5]),(0,[z56,z1,z2,z237,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z297,z4,z5,z6]),(0,[z298,z1,z2,z3,z4,z5,z6]),(0,[z157,z10,z1,z2,z3,z4,z5]),(0,[z10,z1,z2,z3,z250,z4,z5]),(0,[z1,z159,z2,z3,z60,z5,z6]),(0,[z21,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z299,z6]),(0,[z1,z2,z300,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z301,z5,z6]),(0,[z302,z1,z2,z3,z4,z5,z6]),(0,[z303,z1,z2,z3,z4,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z16]),(0,[z1,z2,z304,z3,z4,z5,z6])],[(1,[z245,z179,z3,z4,z5,z6]),(0,[z1,z2,z305,z3,z4,z5,z6]),(0,[z1,z249,z2,z3,z4,z5,z6]),(0,[z11,z1,z36,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z306]),(0,[z69,z1,z2,z3,z4,z5,z175]),(0,[z19,z1,z2,z80,z4,z5,z6])],[(0,[z1,z2,z3,z307,z4,z5,z6]),(0,[z1,z2,z3,z4,z308,z5,z6]),(0,[z309,z1,z2,z3,z4,z5,z6]),(0,[z1,z124,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z310,z4,z5,z6]),(0,[z1,z2,z79,z143,z3,z4,z5]),(0,[z1,z2,z3,z4,z311,z5,z6])],[(1,[z1,z271,z2,z3,z4,z6]),(1,[z252,z1,z2,z3,z4,z5]),(0,[z1,z312,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z23,z3,z4,z5]),(0,[z1,z2,z313,z3,z4,z5,z6]),(0,[z1,z2,z314,z3,z4,z5,z6])],[(0,[z2,z23,z3,z8,z4,z5,z6]),(0,[z11,z1,z2,z23,z3,z4,z5]),(0,[z315,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z316,z6]),(0,[z317,z1,z2,z3,z4,z5,z6]),(0,[z1,z318,z2,z3,z4,z5,z6]),(0,[z1,z2,z319,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z320]),(0,[z1,z2,z3,z4,z5,z321,z6]),(0,[z1,z2,z3,z4,z5,z6,z322])]],
   [[(0,[z1,z2,z227,z3,z4,z5,z6]),(0,[z323,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z324,z3,z4,z5,z6]),(0,[z325,z1,z2,z3,z4,z5,z6]),(0,[z326,z1,z2,z3,z4,z5,z6]),(0,[z1,z327,z2,z3,z4,z5,z6]),(0,[z328,z1,z2,z3,z4,z5,z6])],[(1,[z329,z1,z2,z4,z5,z6]),(0,[z35,z1,z124,z2,z3,z5,z6]),(0,[z1,z2,z3,z330,z4,z5,z6]),(0,[z1,z2,z331,z3,z5,z116,z6]),(1,[z1,z2,z3,z162,z5,z6]),(0,[z1,z2,z3,z4,z5,z332,z6])],[(1,[z1,z333,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z334]),(0,[z11,z1,z2,z3,z4,z60,z5]),(0,[z1,z2,z3,z335,z4,z5,z6])],[(0,[z336,z1,z2,z8,z4,z5,z6]),(0,[z10,z336,z1,z2,z3,z4,z5]),(0,[z11,z10,z2,z3,z4,z5,z6]),(0,[z1,z337,z2,z3,z4,z5,z6]),(0,[z338,z1,z2,z3,z4,z5,z6])],[(0,[z87,z169,z2,z3,z4,z5,z6]),(1,[z87,z10,z2,z3,z4,z5]),(0,[z89,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z339,z4,z5,z6]),(0,[z1,z2,z125,z27,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z340,z6])],[(0,[z7,z11,z1,z2,z3,z4,z5]),(0,[z53,z1,z124,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z341,z5,z6]),(0,[z1,z2,z342,z3,z4,z5,z6]),(0,[z1,z124,z2,z3,z5,z31,z6]),(0,[z343,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z344,z5,z6]),(0,[z1,z2,z255,z27,z3,z4,z5]),(0,[z1,z2,z115,z199,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z345,z6]),(0,[z1,z2,z3,z4,z346,z5,z6]),(0,[z1,z2,z3,z347,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z348,z6]),(0,[z1,z2,z3,z349,z4,z5,z6])],[(0,[z1,z36,z3,z111,z4,z5,z6]),(0,[z1,z2,z3,z4,z350,z5,z6]),(0,[z1,z2,z3,z115,z4,z5,z148])],[(0,[z1,z351,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z352]),(1,[z1,z2,z79,z3,z4,z5]),(0,[z1,z2,z237,z4,z5,z61,z6]),(0,[z1,z2,z353,z3,z4,z5,z6])],[(0,[z10,z1,z2,z3,z4,z5,z116]),(0,[z2,z3,z4,z5,z135,z6,z182]),(0,[z1,z2,z3,z4,z5,z6,z175]),(0,[z1,z2,z3,z4,z5,z354,z6])],[(0,[z1,z355,z2,z3,z4,z5,z6]),(0,[z1,z2,z356,z3,z4,z5,z6]),(1,[z1,z357,z3,z4,z5,z6]),(0,[z11,z1,z2,z106,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z5,z116]),(0,[z1,z2,z3,z4,z60,z5,z6]),(0,[z56,z1,z2,z237,z3,z4,z6]),(0,[z1,z2,z3,z14,z5,z6,z83])],[(0,[z7,z336,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z358,z6]),(0,[z10,z1,z159,z2,z3,z4,z5]),(0,[z19,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z237,z3,z4,z116,z6]),(0,[z1,z2,z3,z4,z15,z6,z16])],[(0,[z1,z2,z3,z25,z4,z5,z359]),(0,[z1,z2,z3,z4,z5,z41,z6]),(0,[z10,z1,z72,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z5,z175]),(0,[z1,z2,z3,z360,z4,z5,z6]),(0,[z361,z1,z2,z3,z4,z5,z6]),(0,[z362,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z149,z3,z4,z5,z6]),(0,[z7,z10,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z363,z6]),(0,[z1,z3,z111,z78,z4,z5,z6]),(1,[z1,z66,z3,z4,z6,z67])]],
   [[(1,[z1,z2,z3,z364,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z365]),(0,[z1,z2,z3,z4,z5,z6,z366]),(0,[z367,z11,z1,z2,z3,z4,z5]),(0,[z368,z1,z2,z3,z4,z5,z6])],[(0,[z11,z1,z169,z2,z3,z4,z5]),(0,[z11,z1,z156,z3,z4,z5,z6]),(0,[z157,z1,z3,z78,z4,z5,z6])],[(0,[z1,z2,z369,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z370]),(0,[z1,z2,z3,z371,z4,z5,z6]),(0,[z1,z2,z3,z372,z4,z5,z6])],[(1,[z336,z2,z23,z4,z5,z6]),(0,[z1,z2,z3,z373,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z374]),(0,[z165,z1,z2,z3,z4,z5,z6]),(0,[z1,z106,z3,z76,z4,z5,z6]),(0,[z1,z2,z20,z4,z5,z6,z184]),(0,[z1,z72,z2,z3,z4,z5,z184]),(0,[z1,z2,z375,z3,z4,z5,z6])],[(0,[z10,z1,z124,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z376]),(0,[z13,z1,z72,z2,z3,z4,z5])],[(0,[z377,z1,z2,z3,z4,z5,z6]),(0,[z1,z378,z2,z3,z4,z5,z6]),(0,[z379,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z380,z3,z4,z5,z6])],[(0,[z19,z10,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z381,z6])],[(0,[z1,z2,z3,z382,z4,z5,z6]),(0,[z1,z2,z357,z3,z4,z5,z6]),(0,[z1,z2,z106,z3,z4,z5,z6]),(0,[z383,z1,z2,z3,z4,z5,z6]),(0,[z384,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z385,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z386,z5,z6]),(0,[z1,z2,z387,z3,z4,z5,z6]),(0,[z1,z2,z3,z388,z4,z5,z6])],[(0,[z1,z2,z3,z389,z4,z5,z6]),(0,[z1,z2,z390,z3,z4,z5,z6]),(0,[z7,z1,z2,z8,z4,z5,z6]),(0,[z69,z1,z2,z3,z4,z5,z6]),(0,[z391,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z115,z4,z116,z6])],[(0,[z1,z171,z179,z3,z4,z5,z6]),(0,[z35,z11,z1,z2,z3,z4,z5]),(0,[z296,z1,z2,z3,z4,z154,z5]),(0,[z1,z2,z3,z4,z392,z5,z6]),(0,[z1,z393,z2,z3,z4,z5,z6]),(0,[z394,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z51,z4,z5,z6]),(0,[z395,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z230])],[(0,[z1,z2,z396,z3,z4,z5,z6]),(0,[z1,z2,z3,z397,z4,z5,z6]),(0,[z398,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z71,z3,z115,z4,z5])],[(0,[z399,z1,z2,z3,z4,z5,z6]),(0,[z1,z400,z2,z3,z4,z5,z6]),(0,[z1,z2,z401,z3,z4,z5,z6]),(0,[z1,z2,z402,z3,z4,z5,z6]),(0,[z1,z2,z403,z3,z4,z5,z6]),(0,[z404,z1,z2,z3,z4,z5,z6]),(0,[z405,z1,z2,z3,z4,z5,z6])],[(0,[z194,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z41]),(0,[z10,z1,z2,z3,z4,z346,z5]),(0,[z406,z1,z2,z3,z4,z5,z6]),(0,[z407,z1,z2,z3,z4,z5,z6])],[(1,[z10,z2,z179,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z5,z41]),(0,[z1,z2,z3,z4,z408,z5,z6]),(0,[z1,z2,z3,z4,z409,z5,z6]),(0,[z1,z2,z20,z3,z4,z5,z16])],[(0,[z410,z1,z2,z3,z4,z5,z6]),(1,[z11,z2,z3,z4,z5,z135]),(1,[z99,z2,z3,z4,z5,z6]),(0,[z411,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z412,z3,z4,z5,z6]),(0,[z11,z53,z1,z2,z3,z4,z5]),(0,[z1,z413,z2,z3,z4,z5,z6]),(1,[z1,z12,z3,z4,z5,z6]),(0,[z1,z414,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z67]),(0,[z1,z415,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z416,z6])],[(0,[z417,z1,z2,z3,z4,z5,z6]),(0,[z35,z1,z418,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z370,z6]),(0,[z89,z1,z357,z3,z4,z5,z6]),(0,[z419,z1,z2,z3,z4,z5,z6]),(0,[z420,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z226,z3,z4,z5,z6])],[(0,[z421,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z67]),(0,[z422,z1,z2,z3,z4,z5,z6]),(0,[z1,z423,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z424]),(0,[z1,z425,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z426,z6]),(0,[z35,z10,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z4,z5,z67]),(0,[z1,z2,z3,z4,z5,z427,z6]),(0,[z1,z2,z255,z3,z4,z5,z6]),(0,[z1,z2,z3,z60,z5,z116,z6]),(0,[z1,z428,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z429,z6]),(0,[z56,z10,z1,z2,z3,z4,z5]),(0,[z430,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z431,z5,z6]),(0,[z1,z2,z3,z4,z5,z432,z6])],[(0,[z1,z333,z2,z179,z3,z5,z6]),(0,[z87,z10,z1,z2,z3,z4,z5]),(0,[z10,z1,z2,z3,z4,z409,z5]),(0,[z1,z3,z111,z4,z5,z31,z6]),(0,[z433,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z434,z3,z4,z5,z6])],[(0,[z435,z1,z2,z3,z4,z5,z6]),(0,[z1,z436,z2,z3,z4,z5,z6]),(1,[z53,z2,z3,z25,z5,z6]),(1,[z10,z1,z2,z3,z4,z5]),(0,[z1,z2,z437,z3,z4,z5,z6]),(0,[z1,z66,z3,z111,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z438,z6]),(0,[z1,z2,z3,z4,z5,z439,z6]),(0,[z1,z2,z369,z23,z3,z4,z5]),(0,[z1,z440,z2,z3,z4,z5,z6]),(0,[z1,z2,z441,z3,z4,z5,z6])]],
   [[(0,[z442,z1,z2,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z61]),(0,[z1,z3,z250,z4,z5,z6,z175]),(0,[z1,z443,z2,z3,z250,z4,z6])],[(0,[z35,z1,z2,z3,z154,z5,z6]),(0,[z10,z1,z2,z3,z115,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z11,z1,z2,z3,z4,z5,z61]),(0,[z11,z1,z2,z3,z4,z15,z5]),(0,[z69,z1,z2,z3,z250,z4,z5]),(1,[z242,z1,z2,z331,z5,z6]),(1,[z1,z444,z3,z4,z5,z6]),(0,[z445,z1,z2,z3,z4,z5,z6])],[(0,[z1,z446,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z447,z6]),(0,[z1,z12,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z448,z4,z5,z6]),(0,[z1,z449,z2,z3,z4,z5,z6])],[(0,[z336,z1,z2,z23,z4,z5,z6])],[(0,[z1,z2,z3,z4,z450,z5,z6]),(0,[z10,z1,z2,z3,z451,z4,z5]),(0,[z10,z1,z2,z3,z4,z5,z184]),(0,[z1,z2,z452,z3,z4,z5,z6]),(0,[z453,z1,z2,z3,z4,z5,z6])],[(0,[z10,z1,z90,z2,z3,z4,z5]),(0,[z1,z454,z2,z3,z4,z5,z6]),(0,[z1,z2,z143,z3,z4,z5,z6]),(0,[z1,z43,z2,z3,z4,z5,z6]),(0,[z1,z455,z2,z3,z4,z5,z6])],[(0,[z1,z444,z3,z4,z5,z116,z6])],[(0,[z1,z66,z169,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z182]),(0,[z456,z1,z2,z3,z4,z5,z6]),(0,[z1,z457,z2,z3,z4,z5,z6])]],
   [[(0,[z10,z1,z2,z3,z4,z5,z31]),(0,[z1,z2,z3,z4,z5,z458,z6]),(0,[z1,z159,z38,z2,z3,z4,z6])],[(0,[z1,z459,z2,z3,z4,z5,z6]),(0,[z1,z460,z2,z3,z4,z5,z6]),(0,[z10,z1,z55,z2,z3,z4,z5]),(0,[z11,z1,z2,z20,z3,z4,z5]),(1,[z157,z1,z76,z4,z5,z6]),(0,[z1,z2,z3,z4,z162,z5,z6])],[(0,[z1,z2,z3,z461,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z462]),(0,[z11,z1,z2,z3,z4,z5,z182]),(0,[z1,z2,z3,z4,z5,z463,z6]),(0,[z1,z2,z3,z464,z4,z5,z6]),(0,[z465,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z466,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z467,z5,z6]),(1,[z21,z1,z44,z2,z3,z4])],[(0,[z169,z2,z179,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z308,z5]),(1,[z40,z2,z3,z4,z41,z6]),(0,[z1,z2,z468,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z127,z5]),(0,[z469,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z470,z6]),(0,[z1,z471,z2,z3,z4,z5,z6])],[(0,[z1,z459,z2,z179,z3,z4,z6]),(0,[z10,z1,z2,z3,z78,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z472]),(0,[z473,z1,z2,z3,z4,z5,z6]),(0,[z474,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z475,z6])],[(0,[z11,z1,z2,z3,z8,z4,z5]),(0,[z11,z1,z2,z143,z3,z4,z5])],[(0,[z1,z55,z179,z3,z4,z5,z6]),(0,[z476,z1,z2,z3,z4,z5,z6]),(0,[z1,z477,z2,z3,z4,z5,z6]),(0,[z1,z2,z478,z3,z4,z5,z6])]],
   [[(0,[z1,z169,z3,z250,z4,z5,z6]),(0,[z157,z1,z2,z106,z4,z5,z6]),(0,[z1,z2,z3,z4,z479,z5,z6]),(0,[z19,z1,z2,z20,z4,z5,z6]),(0,[z1,z2,z20,z3,z4,z5,z83]),(0,[z480,z1,z2,z3,z4,z5,z6]),(0,[z21,z1,z44,z2,z3,z4,z6])],[(0,[z1,z2,z34,z179,z4,z5,z6]),(0,[z174,z1,z2,z3,z4,z5,z6]),(0,[z481,z1,z2,z3,z4,z5,z6])],[(0,[z87,z2,z3,z4,z5,z135,z6]),(0,[z1,z2,z23,z3,z4,z5,z6]),(0,[z157,z1,z66,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z482,z6]),(0,[z56,z242,z1,z2,z4,z5,z6]),(0,[z483,z1,z2,z3,z4,z5,z6])],[(1,[z1,z459,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z484,z5,z6])],[(0,[z336,z1,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z250,z4,z5]),(0,[z1,z2,z3,z485,z4,z5,z6]),(0,[z1,z2,z3,z486,z4,z5,z6]),(0,[z487,z1,z2,z3,z4,z5,z6]),(0,[z1,z72,z2,z3,z4,z5,z16])],[(0,[z252,z1,z2,z179,z3,z4,z5]),(0,[z153,z10,z1,z2,z3,z4,z5]),(0,[z155,z10,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z488,z4,z5,z6]),(0,[z1,z2,z3,z489,z4,z5,z6]),(0,[z1,z2,z490,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z148])],[(0,[z1,z2,z3,z4,z5,z491,z6]),(0,[z1,z2,z3,z364,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z154,z5]),(0,[z1,z492,z2,z3,z4,z5,z6]),(1,[z1,z171,z3,z4,z5,z175])],[(0,[z1,z493,z2,z3,z4,z5,z6])]],
   [[(0,[z10,z1,z2,z179,z3,z4,z5]),(0,[z1,z2,z3,z4,z494,z5,z6]),(0,[z1,z2,z3,z495,z4,z5,z6]),(0,[z496,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z331,z3,z4,z5,z6]),(0,[z1,z2,z497,z3,z4,z5,z6]),(0,[z1,z38,z2,z3,z5,z116,z6]),(0,[z13,z1,z72,z2,z3,z5,z6]),(0,[z1,z2,z3,z498,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z23,z4,z5,z6]),(1,[z377,z1,z2,z3,z4,z5]),(0,[z2,z3,z4,z127,z5,z41,z6]),(0,[z1,z2,z3,z499,z4,z5,z6]),(1,[z1,z443,z2,z3,z4,z6]),(0,[z1,z2,z500,z3,z4,z5,z6])],[(0,[z1,z2,z501,z3,z4,z5,z6]),(0,[z502,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z503,z6])],[(0,[z1,z504,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z505]),(0,[z1,z90,z2,z3,z4,z6,z67]),(0,[z1,z2,z3,z4,z506,z5,z6]),(0,[z1,z2,z3,z4,z5,z83,z16])],[(0,[z1,z2,z179,z3,z4,z5,z6]),(0,[z507,z11,z1,z2,z3,z4,z5]),(0,[z1,z66,z2,z3,z4,z5,z6])],[(0,[z242,z1,z2,z331,z3,z5,z6])],[(1,[z1,z2,z369,z3,z4,z5]),(0,[z1,z2,z3,z508,z4,z5,z6]),(0,[z509,z1,z2,z3,z4,z5,z6]),(0,[z510,z1,z2,z3,z4,z5,z6])],[(0,[z11,z336,z1,z2,z3,z4,z5]),(0,[z10,z1,z2,z3,z76,z4,z5]),(0,[z511,z1,z2,z3,z4,z5,z6])]],
   [[(1,[z1,z2,z3,z4,z5,z512]),(0,[z1,z2,z3,z4,z5,z6,z513]),(0,[z1,z2,z514,z3,z4,z5,z6]),(0,[z1,z2,z3,z364,z8,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z515]),(0,[z1,z444,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z359]),(1,[z1,z208,z2,z3,z4,z5]),(1,[z113,z2,z3,z4,z5,z6])],[(0,[z1,z2,z34,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z5,z135]),(0,[z516,z1,z2,z3,z4,z5,z6]),(0,[z1,z517,z2,z3,z4,z5,z6])],[(0,[z10,z1,z2,z3,z111,z4,z5]),(0,[z11,z1,z2,z3,z4,z518,z5]),(0,[z1,z2,z3,z4,z5,z251,z6])],[(0,[z245,z87,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z8,z4,z5,z6]),(0,[z323,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z519,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z520,z6]),(0,[z521,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z522])],[(0,[z1,z2,z3,z523,z4,z5,z6]),(0,[z507,z10,z1,z2,z3,z4,z5]),(0,[z524,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z525,z3,z4,z5,z6]),(0,[z1,z2,z3,z526,z4,z5,z6]),(0,[z242,z1,z2,z4,z5,z61,z6])],[(0,[z1,z2,z3,z527,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z24]),(0,[z1,z528,z2,z3,z4,z5,z6]),(0,[z529,z1,z2,z3,z4,z5,z6]),(0,[z1,z530,z2,z3,z4,z5,z6]),(0,[z1,z2,z143,z4,z5,z61,z6]),(0,[z1,z2,z3,z531,z4,z5,z6])],[(0,[z10,z1,z2,z331,z3,z4,z5]),(0,[z1,z2,z3,z4,z532,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z533]),(0,[z1,z2,z331,z27,z3,z5,z6])]],
   [[(0,[z1,z179,z3,z250,z4,z5,z6]),(0,[z7,z1,z534,z3,z4,z5,z6]),(0,[z535,z1,z2,z3,z4,z5,z6]),(0,[z1,z536,z2,z3,z4,z5,z6]),(0,[z1,z3,z62,z4,z5,z61,z6]),(0,[z537,z1,z2,z3,z4,z5,z6])],[(0,[z11,z1,z159,z2,z3,z4,z5]),(0,[z1,z2,z538,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z308,z154,z5]),(0,[z539,z10,z1,z2,z3,z4,z5]),(0,[z11,z1,z72,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z540]),(0,[z1,z541,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z542,z5,z6]),(0,[z1,z44,z2,z3,z4,z5,z83])],[(0,[z87,z1,z169,z3,z4,z5,z6]),(1,[z1,z36,z3,z111,z5,z6])],[(0,[z245,z1,z169,z3,z4,z5,z6]),(1,[z11,z1,z12,z3,z4,z5]),(0,[z1,z2,z543,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z544,z6])],[(0,[z1,z534,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z545,z6]),(0,[z10,z1,z2,z3,z4,z5,z16]),(0,[z546,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z250,z4,z5,z6]),(0,[z1,z2,z80,z4,z5,z6,z184]),(0,[z1,z72,z2,z3,z14,z4,z5])],[(0,[z1,z2,z3,z4,z5,z370,z41]),(0,[z1,z528,z2,z3,z4,z127,z5]),(0,[z220,z10,z1,z2,z3,z4,z5]),(1,[z1,z2,z27,z60,z5,z6]),(0,[z1,z547,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z548,z5,z6]),(0,[z1,z549,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z550,z6])]],
   [[(0,[z1,z2,z551,z3,z4,z5,z6]),(0,[z11,z1,z124,z2,z3,z4,z5]),(0,[z1,z90,z66,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z552])],[(0,[z1,z2,z3,z4,z5,z6,z553]),(0,[z554,z10,z1,z2,z3,z4,z5]),(0,[z10,z1,z555,z2,z3,z4,z5]),(0,[z19,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z556,z5,z6])],[(0,[z1,z2,z3,z557,z4,z5,z6]),(0,[z21,z1,z66,z2,z3,z4,z6]),(1,[z1,z280,z2,z3,z4,z5])],[(0,[z11,z1,z2,z3,z558,z4,z5]),(0,[z559,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z560,z5,z6])],[(0,[z367,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z154,z5,z6]),(0,[z50,z11,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z561,z5,z6]),(0,[z1,z562,z2,z3,z4,z5,z6]),(0,[z563,z1,z2,z3,z4,z5,z6])],[(1,[z7,z2,z8,z4,z5,z6]),(0,[z1,z2,z564,z3,z4,z5,z6]),(0,[z1,z2,z565,z3,z4,z5,z6])],[(0,[z1,z333,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z566,z6]),(0,[z567,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z568,z3,z4,z5,z6]),(0,[z569,z1,z2,z3,z4,z5,z6])],[(0,[z336,z1,z55,z2,z4,z5,z6]),(0,[z1,z2,z224,z3,z4,z5,z6]),(0,[z13,z11,z1,z2,z3,z4,z5]),(0,[z1,z280,z2,z3,z4,z5,z6]),(0,[z1,z43,z3,z4,z5,z61,z6]),(0,[z1,z2,z3,z570,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z571,z6]),(1,[z11,z1,z2,z3,z4,z5]),(0,[z572,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z573,z6]),(0,[z1,z2,z3,z574,z4,z5,z6]),(0,[z1,z66,z106,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z575]),(0,[z1,z66,z2,z3,z4,z6,z16]),(0,[z1,z2,z576,z3,z4,z5,z6]),(0,[z1,z2,z27,z3,z4,z5,z161]),(0,[z577,z1,z2,z3,z4,z5,z6])],[(0,[z329,z1,z2,z3,z4,z5,z6]),(0,[z377,z1,z2,z3,z8,z4,z5]),(0,[z1,z2,z578,z3,z4,z5,z6]),(0,[z10,z10,z1,z2,z3,z4,z5])],[(0,[z579,z1,z2,z3,z4,z5,z6]),(0,[z1,z580,z2,z3,z4,z5,z6])],[(0,[z1,z55,z2,z106,z4,z5,z6])],[(0,[z157,z1,z2,z76,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z581,z6]),(0,[z21,z1,z2,z3,z4,z5,z16])],[(0,[z35,z1,z2,z3,z4,z5,z6]),(0,[z394,z1,z2,z3,z4,z5,z6]),(0,[z89,z1,z66,z2,z3,z4,z6]),(0,[z1,z2,z3,z582,z4,z5,z6]),(0,[z1,z2,z3,z4,z583,z5,z6])],[(0,[z1,z2,z149,z179,z3,z4,z5]),(1,[z1,z534,z3,z4,z5,z6]),(1,[z1,z418,z3,z4,z5,z6]),(0,[z1,z2,z140,z3,z4,z5,z6])]],
   [[(0,[z87,z1,z2,z3,z4,z5,z6]),(0,[z13,z10,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z584,z4,z5,z6])],[(0,[z245,z1,z2,z3,z4,z5,z6]),(0,[z1,z585,z2,z3,z4,z5,z6]),(0,[z586,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z587,z4,z5,z6])],[(0,[z1,z588,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z589,z4,z5,z6]),(0,[z1,z555,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z590,z4,z5,z6]),(0,[z53,z1,z2,z3,z4,z5,z6]),(0,[z591,z1,z2,z3,z4,z5,z6]),(0,[z1,z592,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z14,z5,z83]),(0,[z593,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z594,z6])],[(0,[z245,z2,z179,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z462]),(0,[z1,z595,z2,z3,z4,z5,z6]),(0,[z596,z1,z2,z3,z4,z5,z6]),(0,[z1,z443,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z597]),(0,[z1,z38,z2,z3,z115,z4,z6]),(0,[z1,z2,z598,z3,z4,z5,z6])],[(0,[z11,z1,z2,z3,z115,z4,z5]),(0,[z242,z1,z2,z331,z4,z5,z6]),(0,[z1,z2,z80,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z599,z6]),(0,[z1,z2,z3,z4,z5,z6,z184]),(0,[z1,z600,z2,z3,z4,z5,z6]),(0,[z1,z2,z601,z3,z4,z5,z6])],[(0,[z602,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z603,z6]),(0,[z1,z2,z3,z604,z4,z5,z6]),(0,[z174,z1,z2,z3,z4,z5,z41]),(0,[z10,z1,z2,z3,z14,z4,z5]),(0,[z1,z605,z2,z3,z4,z5,z6]),(0,[z1,z2,z20,z3,z4,z5,z6]),(0,[z1,z2,z3,z606,z4,z5,z6]),(0,[z1,z2,z607,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z608]),(0,[z1,z2,z609,z3,z4,z5,z6]),(0,[z1,z610,z2,z3,z4,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z175]),(0,[z242,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z611,z4,z5,z6]),(0,[z1,z2,z612,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z613,z6])]],
   [[(0,[z1,z169,z3,z78,z4,z5,z6]),(0,[z430,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z614,z6]),(0,[z11,z1,z2,z3,z4,z5,z184]),(0,[z1,z2,z3,z4,z5,z6,z205]),(0,[z1,z615,z2,z3,z4,z5,z6])],[(0,[z1,z36,z179,z3,z4,z5,z6]),(0,[z616,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z25,z4,z5,z6]),(0,[z11,z1,z90,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z617,z5,z6]),(0,[z1,z2,z3,z618,z4,z5,z6])],[(0,[z1,z2,z418,z3,z4,z5,z6]),(0,[z40,z1,z66,z2,z3,z4,z6]),(0,[z103,z10,z1,z2,z3,z4,z5]),(0,[z104,z10,z1,z2,z3,z4,z5]),(0,[z21,z10,z1,z2,z3,z4,z5]),(0,[z1,z90,z3,z78,z4,z5,z6]),(0,[z1,z619,z2,z3,z4,z5,z6])],[(0,[z620,z1,z2,z3,z4,z5,z6]),(0,[z157,z336,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z621,z4,z5,z6]),(0,[z622,z1,z2,z3,z4,z5,z6]),(0,[z1,z623,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z624,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z5,z31]),(0,[z1,z2,z625,z3,z4,z5,z6]),(0,[z69,z1,z3,z250,z4,z5,z6])],[(0,[z7,z1,z55,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z626,z6]),(0,[z89,z1,z2,z3,z4,z127,z6]),(0,[z1,z2,z3,z627,z4,z5,z6]),(0,[z11,z1,z55,z2,z3,z4,z5]),(0,[z1,z628,z2,z3,z4,z5,z6]),(0,[z629,z1,z2,z3,z4,z5,z6]),(0,[z1,z44,z171,z2,z3,z4,z5]),(0,[z630,z1,z2,z3,z4,z5,z6]),(0,[z13,z1,z2,z3,z4,z5,z83])],[(0,[z157,z1,z3,z76,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z631,z6])],[(0,[z1,z2,z3,z4,z632,z5,z6]),(1,[z69,z1,z3,z250,z4,z5])]],
   [[(0,[z336,z2,z23,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z134,z6]),(0,[z1,z2,z3,z558,z4,z5,z6]),(0,[z1,z159,z2,z3,z115,z5,z6])],[(0,[z1,z169,z2,z3,z4,z5,z512]),(0,[z633,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z11,z1,z2,z3,z78,z4,z5]),(0,[z1,z2,z20,z80,z3,z4,z5])],[(1,[z87,z169,z3,z4,z5,z6]),(0,[z1,z2,z634,z3,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z127,z5,z462]),(0,[z10,z1,z44,z2,z3,z4,z5]),(0,[z1,z2,z3,z635,z4,z5,z6])],[(0,[z1,z2,z3,z636,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z637,z6])],[(0,[z89,z10,z1,z2,z3,z4,z5]),(0,[z638,z1,z2,z3,z4,z5,z6]),(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z639,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z251,z6]),(0,[z1,z2,z640,z3,z4,z5,z6])],[(0,[z1,z2,z641,z3,z4,z5,z6]),(0,[z11,z40,z1,z2,z3,z4,z5]),(0,[z1,z38,z2,z3,z4,z5,z6])]],
   [[(0,[z35,z1,z588,z3,z4,z5,z6]),(0,[z1,z66,z2,z3,z78,z4,z6]),(0,[z1,z2,z642,z3,z4,z5,z6]),(1,[z1,z2,z3,z115,z116,z6])],[(0,[z35,z2,z3,z4,z154,z5,z6]),(0,[z296,z1,z2,z3,z4,z5,z6]),(0,[z40,z1,z2,z3,z4,z127,z6]),(0,[z1,z2,z3,z4,z5,z643,z6]),(0,[z1,z2,z644,z3,z4,z5,z6])],[(0,[z87,z10,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z512]),(0,[z11,z1,z2,z3,z4,z154,z5]),(0,[z1,z2,z27,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z645])],[(1,[z1,z588,z3,z4,z5,z6]),(0,[z1,z2,z3,z646,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z359]),(0,[z1,z2,z3,z4,z5,z647,z6])],[(0,[z11,z1,z2,z179,z3,z4,z5]),(0,[z648,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z331,z4,z60,z5,z6]),(0,[z1,z649,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z650,z5,z6])],[(0,[z651,z1,z2,z3,z4,z5,z6]),(0,[z193,z11,z1,z2,z3,z4,z5]),(0,[z652,z1,z2,z3,z4,z5,z6]),(0,[z1,z44,z2,z3,z4,z15,z5])],[(0,[z1,z2,z3,z4,z653,z5,z6]),(0,[z69,z1,z2,z3,z4,z5,z16]),(0,[z1,z2,z3,z654,z4,z5,z6])],[(0,[z1,z137,z2,z179,z3,z5,z6]),(0,[z1,z2,z3,z655,z4,z5,z6]),(0,[z656,z1,z2,z3,z4,z5,z6]),(1,[z13,z1,z72,z2,z3,z5])]],
   [[(0,[z10,z1,z2,z27,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z184,z16]),(0,[z1,z44,z2,z3,z4,z5,z6])],[(0,[z1,z657,z2,z3,z4,z5,z6]),(0,[z1,z2,z658,z3,z4,z5,z6]),(0,[z659,z1,z2,z3,z4,z5,z6]),(0,[z11,z1,z2,z156,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z660,z6]),(0,[z1,z2,z3,z4,z661,z5,z6]),(1,[z1,z2,z3,z4,z28,z6])],[(0,[z662,z1,z2,z3,z4,z5,z6]),(0,[z40,z10,z1,z2,z3,z4,z5]),(0,[z69,z11,z1,z2,z3,z4,z5]),(0,[z157,z1,z55,z3,z4,z5,z6]),(0,[z1,z2,z3,z663,z4,z5,z6]),(0,[z1,z2,z3,z664,z4,z5,z6])],[(0,[z665,z1,z2,z3,z4,z5,z6]),(1,[z1,z528,z2,z3,z4,z5]),(0,[z10,z1,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z3,z76,z4,z5]),(0,[z1,z2,z3,z4,z5,z666,z6]),(0,[z1,z2,z667,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z161]),(0,[z1,z2,z3,z668,z4,z5,z6])],[(0,[z669,z1,z2,z3,z4,z5,z6]),(1,[z1,z249,z3,z4,z5,z6]),(0,[z1,z2,z3,z670,z4,z5,z6]),(0,[z69,z99,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z671,z6]),(0,[z21,z1,z44,z2,z3,z4,z5])],[(0,[z1,z169,z171,z3,z4,z5,z6]),(0,[z1,z2,z3,z78,z4,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z6]),(0,[z1,z44,z2,z20,z3,z4,z5])],[(0,[z672,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z673,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z5,z135]),(0,[z1,z2,z3,z4,z5,z674,z6]),(0,[z1,z124,z36,z3,z4,z5,z6]),(0,[z675,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z676]),(0,[z56,z1,z2,z143,z4,z5,z6]),(1,[z19,z1,z2,z20,z4,z5]),(0,[z1,z2,z677,z3,z4,z5,z6])],[(0,[z35,z1,z2,z3,z25,z5,z6]),(0,[z11,z1,z2,z3,z111,z4,z5]),(0,[z1,z124,z3,z78,z4,z5,z6]),(0,[z1,z3,z678,z4,z5,z116,z6]),(0,[z679,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z507,z1,z2,z3,z4,z5,z6]),(0,[z1,z208,z2,z3,z25,z4,z5]),(0,[z680,z1,z2,z3,z4,z5,z6])],[(0,[z11,z245,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z681,z4,z5,z6]),(1,[z1,z156,z3,z4,z5,z6]),(0,[z1,z55,z2,z76,z4,z5,z6]),(1,[z1,z3,z678,z4,z5,z6])],[(0,[z10,z1,z171,z2,z3,z4,z5]),(1,[z1,z2,z80,z4,z5,z184])],[(0,[z69,z10,z1,z2,z3,z4,z5]),(0,[z11,z1,z2,z228,z3,z4,z5]),(0,[z11,z1,z2,z331,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z682,z6]),(0,[z1,z683,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z684,z5,z6])],[(0,[z2,z179,z3,z4,z5,z135,z6]),(0,[z329,z1,z2,z179,z4,z5,z6]),(0,[z53,z1,z2,z3,z25,z5,z6]),(0,[z1,z2,z3,z4,z518,z5,z6]),(0,[z1,z685,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z686,z4,z5,z6]),(0,[z1,z55,z169,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z539,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z687,z5,z6]),(0,[z1,z2,z688,z3,z4,z5,z6]),(0,[z1,z2,z3,z689,z4,z5,z6]),(0,[z1,z90,z2,z3,z78,z4,z6]),(0,[z1,z2,z3,z4,z690,z5,z6])],[(0,[z1,z691,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z16])],[(0,[z1,z2,z3,z4,z5,z6,z692]),(0,[z1,z693,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z230])]],
   [[(0,[z694,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z695,z2,z3,z4,z5,z6]),(0,[z89,z1,z2,z3,z4,z41,z6]),(0,[z11,z1,z2,z3,z4,z5,z16]),(0,[z1,z2,z3,z4,z5,z28,z6])],[(0,[z1,z2,z696,z3,z4,z5,z6]),(0,[z697,z1,z2,z3,z4,z5,z6]),(0,[z1,z698,z2,z3,z4,z5,z6])],[(0,[z11,z1,z2,z3,z4,z276,z5]),(0,[z1,z2,z3,z699,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z700,z6])],[(0,[z554,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z451,z4,z5,z6]),(0,[z1,z2,z701,z3,z4,z5,z6]),(0,[z1,z90,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z678,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z702])],[(0,[z1,z703,z2,z3,z4,z5,z6]),(0,[z11,z11,z1,z2,z3,z4,z5]),(0,[z1,z171,z2,z3,z250,z4,z5]),(0,[z1,z2,z143,z3,z4,z61,z6]),(0,[z1,z2,z3,z4,z5,z116,z6])],[(0,[z1,z2,z3,z4,z704,z5,z6]),(0,[z10,z1,z66,z2,z3,z4,z5]),(0,[z10,z1,z2,z237,z3,z4,z5]),(0,[z1,z171,z3,z4,z5,z6,z175]),(0,[z1,z159,z2,z331,z3,z5,z6])],[(0,[z11,z1,z2,z3,z4,z5,z363]),(0,[z1,z2,z3,z4,z5,z705,z6]),(0,[z242,z1,z2,z3,z60,z5,z6]),(0,[z1,z2,z3,z706,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z137,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z707]),(0,[z10,z1,z90,z3,z78,z4]),(0,[z11,z2,z3,z4,z5,z202]),(0,[z1,z2,z3,z4,z708,z6]),(0,[z1,z2,z3,z4,z709,z6])],[(0,[z87,z169,z3,z4,z5,z6]),(0,[z1,z2,z710,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z711]),(0,[z1,z2,z712,z4,z5,z6]),(0,[z1,z2,z713,z4,z5,z6]),(0,[z1,z2,z3,z714,z5,z6]),(0,[z1,z2,z715,z3,z5,z6])],[(0,[z179,z3,z4,z5,z196,z6]),(0,[z11,z1,z333,z2,z3,z5])],[(0,[z10,z137,z2,z179,z3,z5]),(0,[z1,z271,z2,z34,z4,z6]),(0,[z104,z1,z2,z3,z4,z134]),(0,[z1,z2,z584,z60,z5,z6]),(0,[z716,z2,z3,z4,z5,z6])],[(0,[z169,z717,z3,z4,z5,z6]),(0,[z1,z12,z156,z3,z4,z5]),(0,[z718,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z311,z16])],[(0,[z1,z2,z3,z719,z4,z5]),(0,[z53,z208,z2,z3,z25,z5]),(0,[z11,z40,z2,z3,z4,z41]),(0,[z1,z2,z3,z4,z720,z6])],[(0,[z1,z333,z459,z2,z3,z6]),(0,[z1,z2,z3,z4,z721,z5]),(0,[z220,z1,z224,z3,z4,z5]),(0,[z1,z2,z3,z584,z116,z6]),(0,[z1,z2,z722,z3,z4,z5]),(0,[z723,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z724,z5,z6]),(0,[z1,z725,z2,z3,z5,z6]),(0,[z1,z55,z227,z4,z5,z6]),(0,[z2,z726,z8,z4,z5,z6]),(0,[z35,z2,z3,z154,z5,z6]),(0,[z1,z727,z3,z4,z5,z6]),(0,[z1,z728,z2,z3,z4,z5]),(0,[z11,z1,z156,z3,z4,z5]),(0,[z729,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z730,z3,z4,z5]),(0,[z69,z1,z3,z731,z4,z5])],[(0,[z1,z2,z732,z3,z4,z5]),(0,[z11,z1,z727,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z733])],[(0,[z1,z588,z3,z4,z5,z6]),(0,[z554,z10,z179,z3,z4,z5]),(0,[z1,z66,z3,z4,z212,z6]),(0,[z69,z1,z443,z3,z250,z4]),(0,[z2,z3,z4,z5,z734,z6])],[(0,[z10,z1,z333,z2,z3,z5]),(0,[z1,z443,z169,z3,z4,z6]),(0,[z1,z735,z3,z4,z5,z6]),(0,[z155,z1,z2,z3,z4,z409]),(0,[z367,z1,z12,z3,z4,z5]),(0,[z736,z1,z2,z3,z4,z5]),(0,[z1,z2,z737,z3,z4,z5])],[(0,[z1,z2,z3,z738,z5,z6]),(0,[z1,z2,z3,z4,z739,z6]),(0,[z11,z1,z740,z2,z3,z4]),(0,[z323,z1,z2,z228,z4,z5]),(0,[z1,z2,z741,z4,z61,z6])],[(0,[z1,z2,z3,z742,z4,z5]),(0,[z11,z1,z2,z226,z3,z5]),(0,[z743,z2,z3,z4,z5,z6])],[(0,[z174,z1,z2,z3,z4,z5]),(0,[z1,z124,z3,z744,z5,z6]),(0,[z1,z2,z3,z745,z4,z5]),(0,[z1,z2,z125,z3,z4,z161]),(0,[z13,z1,z72,z2,z3,z5]),(0,[z1,z72,z746,z2,z3,z5])],[(1,[z2,z3,z747,z5,z6]),(0,[z10,z1,z748,z3,z4,z5]),(0,[z1,z2,z3,z749,z4,z6]),(0,[z1,z66,z3,z4,z223,z6]),(0,[z1,z750,z2,z3,z4,z6]),(0,[z1,z171,z2,z3,z4,z251]),(0,[z1,z2,z751,z3,z115,z6])]],
   [[(0,[z1,z752,z2,z3,z5,z6]),(0,[z1,z753,z3,z4,z5,z6]),(0,[z10,z1,z156,z3,z4,z5]),(0,[z1,z2,z3,z4,z28,z6]),(0,[z1,z159,z2,z751,z3,z6])],[(0,[z1,z2,z754,z4,z5,z6]),(0,[z1,z159,z2,z199,z5,z6])],[(0,[z10,z171,z179,z3,z4,z5]),(0,[z1,z528,z2,z3,z4,z5]),(0,[z1,z3,z755,z4,z5,z6]),(0,[z1,z756,z3,z4,z5,z6])],[(0,[z1,z249,z3,z4,z5,z6]),(0,[z252,z10,z2,z3,z4,z5]),(0,[z10,z2,z497,z3,z4,z5]),(0,[z99,z2,z3,z4,z5,z16]),(0,[z1,z2,z3,z4,z757,z6])],[(0,[z1,z12,z3,z4,z5,z16])],[(0,[z1,z2,z3,z4,z758,z6]),(0,[z759,z1,z2,z4,z5,z6]),(0,[z11,z87,z169,z3,z4,z5]),(0,[z1,z2,z3,z760,z4,z5]),(0,[z1,z2,z3,z761,z5,z6])],[(0,[z1,z333,z2,z149,z3,z5]),(0,[z10,z1,z2,z226,z3,z5]),(0,[z1,z2,z199,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z762]),(0,[z763,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z156,z3,z4,z5,z6]),(0,[z1,z764,z3,z4,z5,z6]),(0,[z10,z141,z2,z3,z4,z5]),(0,[z765,z1,z2,z4,z5,z6]),(0,[z1,z746,z2,z3,z5,z83])],[(0,[z1,z2,z766,z4,z5,z6]),(0,[z767,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z768,z5,z6]),(0,[z1,z12,z3,z4,z5,z363]),(0,[z11,z12,z3,z4,z5,z135]),(0,[z1,z2,z3,z4,z5,z769]),(0,[z1,z2,z199,z5,z116,z6]),(0,[z1,z2,z751,z3,z116,z6])],[(0,[z11,z1,z740,z156,z3,z4]),(0,[z1,z2,z3,z4,z661,z16]),(0,[z770,z2,z3,z4,z5,z6]),(0,[z1,z771,z3,z4,z5,z6])],[(0,[z1,z2,z772,z3,z4,z5]),(0,[z1,z271,z66,z3,z4,z6]),(0,[z1,z333,z271,z2,z3,z6]),(0,[z1,z2,z3,z4,z5,z773]),(0,[z1,z124,z3,z5,z682,z6]),(0,[z1,z2,z774,z27,z5,z6])],[(0,[z10,z1,z444,z3,z4,z5]),(0,[z1,z2,z775,z4,z5,z6]),(0,[z1,z776,z3,z4,z5,z6])],[(0,[z10,z66,z179,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z777]),(0,[z336,z2,z726,z4,z5,z6]),(0,[z778,z1,z2,z3,z4,z5]),(0,[z110,z1,z2,z115,z116,z6])],[(0,[z11,z1,z137,z2,z3,z5]),(0,[z422,z179,z3,z4,z5,z6]),(0,[z1,z66,z357,z3,z4,z6]),(0,[z779,z1,z2,z3,z4,z5]),(0,[z1,z780,z3,z4,z5,z6])]],
   [[(0,[z245,z137,z179,z3,z5,z6]),(0,[z329,z1,z66,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z781])],[(0,[z2,z717,z3,z4,z5,z6]),(0,[z1,z2,z3,z782,z5,z6]),(0,[z10,z99,z2,z3,z4,z5]),(0,[z35,z588,z3,z154,z5,z6]),(0,[z1,z783,z3,z4,z5,z6]),(0,[z1,z784,z3,z4,z5,z6]),(0,[z1,z2,z255,z3,z4,z28]),(0,[z1,z785,z3,z4,z5,z6])],[(0,[z50,z1,z2,z3,z4,z363]),(1,[z1,z2,z162,z61,z6])],[(0,[z1,z2,z3,z4,z786,z6]),(0,[z787,z1,z2,z3,z4,z5]),(0,[z207,z10,z2,z3,z4,z5])],[(0,[z87,z2,z3,z129,z4,z5]),(0,[z10,z1,z788,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z789])],[(0,[z1,z2,z3,z4,z790,z6])],[(0,[z329,z1,z333,z2,z5,z6]),(0,[z1,z66,z248,z3,z4,z6]),(0,[z791,z1,z2,z3,z4,z5])],[(0,[z1,z792,z3,z4,z5,z6]),(0,[z11,z10,z12,z3,z4,z5]),(0,[z10,z1,z793,z3,z4,z5]),(0,[z1,z2,z3,z794,z4,z5])]],
   [[(0,[z245,z329,z179,z4,z5,z6]),(0,[z10,z1,z137,z2,z3,z5]),(0,[z1,z795,z2,z3,z5,z6]),(0,[z1,z36,z418,z3,z5,z6]),(0,[z796,z1,z2,z3,z4,z5]),(0,[z1,z90,z2,z3,z4,z205])],[(0,[z1,z2,z3,z4,z5,z797]),(0,[z1,z798,z3,z4,z5,z6]),(0,[z1,z2,z799,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z800]),(0,[z801,z1,z2,z3,z4,z5])],[(0,[z245,z717,z3,z4,z5,z6]),(0,[z1,z3,z250,z4,z5,z512]),(1,[z1,z802,z4,z5,z6]),(0,[z1,z2,z255,z3,z4,z5]),(0,[z1,z2,z774,z60,z5,z6]),(0,[z1,z2,z803,z3,z4,z5]),(0,[z1,z2,z199,z4,z5,z148])],[(0,[z10,z1,z66,z3,z4,z67]),(0,[z1,z2,z3,z4,z804,z6]),(1,[z1,z3,z4,z805,z6]),(0,[z1,z90,z280,z3,z78,z4]),(0,[z113,z3,z250,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z806]),(0,[z1,z2,z3,z807,z5,z6]),(0,[z1,z2,z3,z4,z5,z808]),(0,[z40,z2,z3,z4,z809,z6]),(0,[z1,z43,z3,z4,z5,z6]),(0,[z1,z2,z3,z810,z5,z6]),(0,[z1,z124,z3,z5,z31,z6]),(0,[z1,z2,z811,z4,z5,z6]),(0,[z1,z812,z3,z4,z5,z6]),(0,[z1,z428,z2,z3,z4,z16])],[(0,[z10,z271,z2,z179,z3,z4]),(0,[z252,z1,z459,z2,z3,z4]),(0,[z7,z227,z8,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z813]),(0,[z1,z814,z3,z4,z5,z6]),(0,[z1,z815,z3,z4,z5,z6]),(0,[z21,z1,z816,z2,z3,z4])],[(0,[z11,z1,z124,z3,z5,z31])],[(0,[z11,z1,z817,z2,z3,z4]),(0,[z157,z1,z802,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z818,z5]),(0,[z819,z1,z2,z3,z4,z5]),(0,[z1,z820,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z821,z6])],[(0,[z11,z1,z2,z199,z4,z5])],[(0,[z1,z746,z2,z3,z14,z5])],[(0,[z11,z1,z588,z3,z4,z5]),(0,[z11,z10,z2,z3,z4,z5]),(0,[z11,z1,z822,z3,z4,z5]),(0,[z1,z2,z751,z3,z4,z6]),(0,[z823,z1,z2,z3,z4,z5])],[(0,[z10,z1,z2,z3,z4,z790]),(0,[z539,z1,z2,z3,z119,z5]),(0,[z1,z90,z3,z78,z4,z6]),(0,[z1,z2,z71,z3,z4,z5])],[(0,[z1,z2,z824,z4,z5,z6]),(0,[z53,z610,z2,z3,z5,z6]),(0,[z825,z2,z3,z4,z5,z6])],[(0,[z329,z1,z78,z4,z5,z6]),(0,[z10,z278,z2,z3,z4,z5]),(0,[z1,z2,z3,z199,z116,z6])],[(0,[z10,z36,z179,z3,z4,z5]),(0,[z1,z826,z2,z3,z4,z5]),(0,[z10,z1,z357,z3,z4,z5]),(0,[z10,z1,z124,z3,z5,z31]),(0,[z1,z2,z3,z4,z5,z205]),(0,[z2,z3,z4,z5,z827,z6])]],
   [[(0,[z10,z1,z43,z3,z4,z5]),(0,[z11,z1,z828,z3,z4,z5])],[(0,[z1,z227,z3,z4,z5,z6]),(0,[z329,z1,z227,z4,z5,z6]),(0,[z1,z2,z3,z4,z809,z6]),(0,[z1,z2,z226,z3,z5,z6])],[(0,[z487,z10,z2,z3,z4,z5]),(0,[z99,z44,z2,z3,z4,z5]),(0,[z1,z829,z3,z4,z5,z6]),(0,[z1,z2,z199,z4,z116,z6])],[(0,[z1,z2,z34,z149,z4,z5]),(0,[z296,z1,z2,z3,z4,z5]),(0,[z1,z817,z156,z3,z4,z6])],[(0,[z1,z171,z3,z4,z5,z512]),(0,[z10,z1,z588,z3,z4,z5])],[(0,[z1,z459,z137,z2,z3,z6]),(0,[z1,z271,z2,z149,z3,z4]),(0,[z1,z2,z3,z4,z5,z830]),(0,[z1,z2,z3,z4,z5,z831]),(0,[z1,z43,z143,z4,z61,z6])],[(0,[z157,z10,z1,z76,z4,z5]),(0,[z11,z1,z817,z156,z3,z4])],[(0,[z1,z280,z179,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z832]),(0,[z1,z833,z3,z4,z5,z6]),(0,[z10,z2,z3,z464,z4,z5]),(0,[z1,z2,z3,z4,z834,z6]),(0,[z1,z3,z111,z344,z5,z6]),(0,[z1,z2,z255,z27,z60,z5])]],
   [[(0,[z1,z333,z418,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z835]),(0,[z35,z2,z3,z308,z154,z5]),(0,[z10,z1,z3,z678,z4,z5]),(0,[z1,z171,z156,z3,z4,z5]),(0,[z1,z171,z3,z731,z4,z5])],[(0,[z1,z271,z2,z3,z4,z6]),(0,[z1,z2,z836,z3,z4,z6]),(0,[z1,z444,z3,z115,z116,z6])],[(0,[z329,z1,z55,z4,z5,z6]),(0,[z837,z1,z2,z3,z4,z5])],[(0,[z252,z2,z3,z4,z5,z135]),(0,[z329,z1,z137,z2,z5,z6]),(0,[z252,z1,z271,z2,z3,z4]),(0,[z87,z10,z224,z3,z4,z5]),(0,[z1,z12,z3,z4,z5,z512]),(0,[z1,z838,z3,z4,z5,z6]),(0,[z839,z1,z2,z3,z4,z5]),(0,[z11,z216,z2,z3,z4,z5]),(0,[z157,z1,z636,z4,z5,z6])],[(0,[z2,z179,z3,z129,z4,z5]),(0,[z81,z10,z2,z3,z4,z5]),(0,[z165,z1,z2,z3,z276,z5]),(0,[z1,z2,z3,z840,z5,z6]),(0,[z841,z2,z3,z4,z5,z6]),(0,[z1,z2,z125,z27,z60,z6]),(0,[z1,z2,z143,z4,z61,z6])],[(0,[z1,z842,z3,z4,z5,z6]),(0,[z1,z843,z2,z3,z4,z5])],[(0,[z252,z1,z2,z34,z4,z5]),(0,[z1,z2,z3,z4,z844,z5]),(0,[z1,z845,z2,z3,z4,z5]),(0,[z846,z2,z3,z4,z5,z6]),(0,[z847,z1,z2,z3,z4,z5])],[(0,[z1,z2,z60,z5,z28,z6]),(0,[z1,z2,z3,z4,z5,z148])]],
   [[(0,[z87,z10,z2,z3,z4,z5]),(0,[z1,z2,z149,z3,z4,z5]),(0,[z848,z1,z2,z4,z5,z6]),(0,[z252,z113,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z849]),(0,[z1,z2,z850,z4,z5,z6]),(0,[z11,z156,z3,z4,z5,z135]),(0,[z1,z66,z264,z3,z4,z6])],[(0,[z10,z333,z2,z179,z3,z5]),(0,[z252,z329,z1,z2,z4,z5]),(0,[z1,z2,z3,z4,z5,z851]),(0,[z7,z268,z2,z4,z5,z6]),(0,[z1,z852,z2,z3,z4,z5]),(0,[z10,z2,z3,z4,z561,z5]),(0,[z1,z2,z3,z4,z15,z16])],[(0,[z87,z555,z3,z4,z5,z6]),(0,[z53,z2,z3,z25,z5,z359]),(0,[z153,z1,z2,z140,z4,z5]),(0,[z110,z1,z2,z4,z5,z6])],[(0,[z1,z333,z2,z34,z5,z6]),(0,[z87,z717,z3,z4,z5,z6]),(0,[z69,z1,z156,z3,z4,z5]),(0,[z1,z159,z38,z2,z3,z6])],[(0,[z1,z853,z3,z4,z5,z6]),(0,[z10,z404,z2,z3,z4,z5]),(0,[z10,z610,z2,z3,z4,z5]),(0,[z1,z2,z3,z854,z5,z6]),(0,[z855,z2,z3,z4,z5,z6]),(0,[z1,z3,z744,z5,z31,z6]),(0,[z1,z2,z774,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z856]),(0,[z1,z44,z2,z490,z3,z4])],[(0,[z10,z1,z534,z3,z4,z5]),(0,[z1,z857,z2,z3,z4,z6]),(0,[z11,z328,z2,z3,z4,z5]),(0,[z1,z2,z3,z731,z4,z5])],[(0,[z77,z169,z3,z4,z5,z6]),(0,[z1,z3,z858,z4,z5,z6]),(0,[z1,z66,z3,z4,z805,z6]),(0,[z1,z2,z331,z774,z5,z6]),(0,[z859,z1,z2,z4,z5,z6]),(0,[z1,z3,z115,z678,z116,z6]),(0,[z1,z746,z2,z3,z5,z6])],[(0,[z2,z3,z25,z747,z5,z6]),(0,[z11,z1,z2,z3,z115,z116]),(0,[z391,z1,z2,z60,z5,z6]),(0,[z1,z860,z3,z4,z5,z6])]],
   [[(0,[z861,z2,z179,z3,z4,z5]),(0,[z1,z357,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z862]),(0,[z1,z2,z863,z3,z4,z5]),(0,[z11,z1,z3,z62,z4,z5]),(0,[z1,z3,z731,z4,z5,z175]),(0,[z1,z864,z2,z3,z4,z6])],[(0,[z11,z1,z842,z3,z4,z5])],[(0,[z394,z1,z2,z3,z51,z5])],[(0,[z1,z2,z3,z4,z5,z865]),(1,[z2,z726,z4,z5,z6]),(0,[z10,z2,z3,z4,z5,z182]),(0,[z193,z1,z12,z3,z4,z5])],[(0,[z866,z1,z2,z3,z4,z5]),(0,[z1,z2,z867,z3,z4,z5]),(0,[z1,z2,z4,z60,z28,z6])],[(0,[z252,z245,z179,z3,z4,z5]),(0,[z1,z2,z3,z4,z868,z6])],[(0,[z10,z1,z459,z2,z3,z4]),(0,[z157,z1,z227,z4,z5,z6]),(0,[z10,z1,z2,z869,z4,z5]),(0,[z10,z1,z36,z3,z111,z5]),(0,[z11,z1,z2,z125,z3,z4]),(0,[z1,z2,z3,z4,z5,z870])],[(0,[z717,z179,z3,z4,z5,z6]),(0,[z336,z2,z23,z4,z5,z6]),(0,[z1,z871,z3,z4,z5,z6]),(0,[z11,z1,z444,z3,z4,z5]),(0,[z1,z2,z872,z4,z5,z6])]],
   [[(1,[z717,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z24]),(0,[z10,z1,z2,z3,z115,z116]),(0,[z11,z242,z1,z2,z331,z5]),(0,[z1,z2,z3,z4,z5,z873]),(0,[z1,z171,z136,z3,z4,z5]),(0,[z1,z2,z874,z3,z4,z5])],[(0,[z1,z55,z390,z4,z5,z6]),(0,[z1,z788,z3,z4,z5,z6]),(0,[z10,z1,z3,z62,z4,z5])],[(0,[z10,z471,z2,z3,z4,z5]),(0,[z11,z1,z875,z3,z4,z5])],[(0,[z11,z1,z418,z3,z4,z5]),(0,[z876,z1,z357,z3,z4,z5]),(0,[z11,z99,z2,z3,z4,z5])],[(0,[z1,z877,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z878]),(0,[z1,z2,z879,z3,z4,z5]),(0,[z10,z268,z2,z3,z4,z5]),(0,[z1,z2,z3,z197,z116,z6]),(0,[z229,z1,z2,z4,z61,z6])],[(0,[z35,z296,z2,z3,z154,z5]),(0,[z1,z2,z3,z14,z346,z5]),(0,[z10,z2,z3,z4,z583,z5])],[(0,[z156,z3,z4,z5,z135,z6]),(0,[z880,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z881,z4,z5]),(0,[z110,z1,z2,z4,z5,z148])],[(0,[z10,z1,z2,z125,z3,z4]),(0,[z1,z2,z882,z3,z4,z5])]],
   [[(0,[z10,z861,z2,z3,z4,z5]),(0,[z11,z652,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z883,z6]),(0,[z884,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z885]),(0,[z1,z2,z79,z143,z4,z61])],[(0,[z245,z271,z179,z3,z4,z6]),(0,[z252,z1,z171,z3,z4,z5]),(0,[z1,z2,z3,z4,z886,z6]),(0,[z1,z2,z3,z4,z5,z887]),(0,[z1,z2,z3,z4,z5,z888])],[(0,[z10,z2,z179,z3,z4,z5]),(0,[z1,z2,z3,z4,z889,z6]),(0,[z1,z890,z3,z4,z5,z6])],[(0,[z99,z2,z3,z4,z5,z6]),(0,[z509,z169,z3,z4,z5,z6]),(0,[z1,z2,z726,z4,z5,z6]),(0,[z11,z2,z3,z4,z5,z135]),(0,[z1,z2,z115,z199,z116,z6]),(0,[z1,z2,z891,z3,z4,z5])],[(0,[z1,z333,z66,z3,z5,z6]),(0,[z1,z892,z3,z4,z5,z6]),(0,[z10,z1,z418,z3,z4,z5]),(0,[z1,z38,z2,z751,z3,z6])],[(0,[z524,z179,z3,z4,z5,z6]),(0,[z11,z1,z66,z3,z4,z67])],[(0,[z11,z1,z2,z34,z4,z5]),(0,[z317,z10,z2,z3,z4,z5])],[(0,[z10,z2,z156,z3,z4,z5]),(0,[z893,z1,z2,z3,z4,z5]),(0,[z894,z1,z2,z4,z5,z6]),(0,[z1,z142,z2,z3,z4,z16]),(0,[z1,z895,z2,z3,z4,z5])]],
   [[(0,[z1,z717,z3,z4,z5,z6]),(0,[z1,z3,z896,z4,z5,z6]),(0,[z1,z2,z897,z3,z5,z6]),(0,[z1,z3,z78,z4,z805,z6]),(0,[z1,z2,z60,z61,z116,z6])],[(0,[z11,z329,z1,z2,z4,z5]),(0,[z1,z2,z898,z3,z5,z6]),(0,[z9,z1,z2,z3,z346,z5]),(0,[z899,z1,z2,z3,z4,z5])],[(0,[z1,z2,z197,z4,z61,z6])],[(0,[z194,z1,z156,z3,z4,z5]),(0,[z1,z2,z3,z4,z518,z16]),(0,[z1,z2,z900,z4,z5,z6])],[(0,[z10,z1,z271,z2,z3,z4]),(0,[z1,z2,z3,z901,z5,z6]),(0,[z1,z2,z3,z4,z5,z902]),(0,[z110,z10,z1,z2,z4,z5]),(0,[z10,z2,z3,z627,z4,z5]),(0,[z1,z903,z2,z3,z4,z5]),(0,[z1,z3,z904,z4,z5,z6]),(0,[z1,z38,z2,z3,z114,z6]),(0,[z1,z905,z2,z3,z4,z5])],[(0,[z10,z492,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z135,z906]),(0,[z1,z444,z3,z4,z5,z6]),(0,[z242,z1,z2,z331,z5,z6])],[(0,[z10,z2,z34,z179,z4,z5]),(0,[z1,z2,z3,z907,z4,z6]),(0,[z1,z2,z908,z3,z4,z6]),(0,[z1,z2,z909,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z910]),(0,[z911,z1,z2,z3,z4,z5]),(0,[z1,z3,z731,z4,z5,z6]),(0,[z1,z2,z741,z3,z4,z6])],[(0,[z10,z1,z2,z34,z4,z5]),(0,[z174,z40,z2,z3,z4,z41]),(0,[z11,z1,z443,z2,z3,z4]),(0,[z1,z2,z912,z3,z4,z5]),(0,[z913,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z169,z280,z3,z4,z5]),(0,[z1,z2,z3,z4,z914,z6]),(0,[z53,z2,z3,z747,z5,z6]),(0,[z915,z2,z3,z4,z5,z6]),(0,[z1,z2,z916,z4,z5,z6])],[(0,[z1,z66,z3,z4,z491,z6]),(0,[z11,z1,z357,z3,z4,z5]),(0,[z10,z113,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z917])],[(0,[z11,z1,z43,z3,z4,z5]),(0,[z69,z99,z3,z250,z4,z5]),(0,[z1,z2,z125,z3,z4,z6])],[(0,[z1,z2,z3,z918,z5,z6]),(0,[z1,z793,z3,z4,z5,z6]),(0,[z35,z2,z3,z747,z5,z6]),(0,[z1,z748,z3,z4,z5,z6]),(0,[z919,z1,z2,z3,z4,z5]),(0,[z11,z1,z871,z3,z4,z5]),(0,[z11,z1,z2,z143,z4,z61])],[(0,[z920,z1,z2,z3,z4,z5])],[(0,[z11,z245,z179,z3,z4,z5]),(0,[z10,z58,z2,z3,z4,z5]),(0,[z157,z1,z76,z4,z5,z6]),(1,[z1,z3,z744,z5,z6]),(0,[z1,z2,z3,z335,z5,z83])],[(0,[z1,z2,z921,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z922]),(0,[z7,z10,z2,z8,z4,z5]),(0,[z1,z2,z3,z4,z5,z462]),(0,[z1,z2,z3,z4,z923,z6]),(0,[z1,z2,z314,z3,z116,z6])],[(0,[z245,z34,z179,z4,z5,z6]),(0,[z2,z3,z4,z747,z5,z6]),(0,[z1,z555,z3,z250,z4,z5]),(0,[z1,z924,z2,z3,z4,z5]),(0,[z1,z2,z3,z925,z5,z6])]],
   [[(0,[z40,z2,z3,z4,z41,z6]),(0,[z10,z1,z443,z2,z3,z4]),(0,[z193,z1,z2,z3,z4,z518]),(0,[z1,z926,z3,z4,z5,z6])],[(0,[z1,z2,z27,z60,z5,z161])],[(0,[z11,z145,z2,z3,z4,z5]),(0,[z11,z1,z3,z678,z4,z5]),(0,[z1,z2,z3,z927,z4,z5]),(0,[z1,z2,z3,z4,z5,z928])],[(0,[z1,z459,z2,z149,z3,z4]),(0,[z1,z2,z3,z4,z929,z5]),(0,[z1,z90,z3,z78,z4,z205]),(1,[z1,z746,z2,z3,z5])],[(0,[z11,z89,z2,z3,z4,z127]),(0,[z10,z2,z688,z3,z4,z5]),(0,[z10,z1,z2,z143,z4,z61]),(0,[z1,z930,z2,z3,z4,z6]),(0,[z931,z2,z3,z4,z5,z6])],[(0,[z1,z55,z305,z4,z5,z6])],[(0,[z1,z2,z3,z4,z932,z6]),(0,[z35,z10,z2,z3,z154,z5]),(0,[z1,z2,z71,z199,z4,z5]),(1,[z1,z2,z751,z3,z6])],[(0,[z1,z933,z3,z4,z5,z6]),(0,[z1,z802,z76,z4,z5,z6]),(0,[z1,z2,z934,z4,z5,z6]),(0,[z1,z935,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z936]),(0,[z113,z171,z3,z4,z5,z6]),(0,[z1,z72,z2,z644,z3,z5])],[(0,[z1,z3,z937,z4,z5,z6]),(0,[z242,z1,z2,z587,z5,z6]),(0,[z938,z1,z2,z3,z4,z5]),(0,[z1,z939,z3,z4,z5,z6])],[(0,[z245,z179,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z940])],[(0,[z329,z10,z2,z179,z4,z5]),(0,[z1,z2,z3,z4,z5,z941]),(0,[z11,z1,z753,z3,z4,z5]),(0,[z1,z740,z2,z3,z4,z6]),(0,[z1,z2,z3,z60,z28,z6]),(0,[z1,z2,z3,z4,z5,z942])],[(0,[z1,z2,z3,z4,z5,z943]),(0,[z252,z1,z2,z3,z4,z5]),(0,[z1,z459,z2,z34,z4,z6]),(0,[z361,z10,z2,z3,z4,z5]),(0,[z10,z302,z2,z3,z4,z5]),(0,[z1,z106,z310,z4,z5,z6]),(0,[z1,z2,z3,z944,z4,z5])],[(0,[z245,z10,z179,z3,z4,z5]),(0,[z1,z124,z418,z3,z5,z6]),(0,[z1,z443,z2,z3,z4,z6])],[(0,[z1,z2,z79,z3,z162,z5]),(0,[z1,z2,z4,z162,z61,z6]),(0,[z1,z2,z3,z4,z5,z945])],[(0,[z1,z2,z3,z946,z5,z6]),(0,[z11,z1,z534,z3,z4,z5]),(0,[z1,z947,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z948,z6]),(0,[z1,z2,z3,z4,z949,z6]),(0,[z1,z3,z78,z4,z482,z6]),(0,[z1,z950,z3,z4,z28,z6])]],
   [[(0,[z329,z1,z2,z4,z5,z6]),(0,[z329,z1,z459,z2,z4,z6]),(0,[z1,z2,z3,z4,z5,z951]),(0,[z242,z10,z1,z2,z331,z5]),(0,[z11,z2,z3,z4,z5,z613]),(0,[z99,z2,z3,z4,z5,z175]),(0,[z1,z2,z3,z4,z5,z952]),(0,[z1,z2,z3,z162,z5,z6])],[(0,[z1,z333,z2,z3,z5,z6]),(0,[z1,z861,z2,z3,z4,z5]),(0,[z1,z333,z36,z3,z5,z6]),(0,[z1,z12,z3,z4,z5,z175]),(0,[z1,z3,z953,z4,z5,z6])],[(0,[z1,z2,z3,z954,z5,z6]),(0,[z1,z2,z369,z3,z4,z5]),(0,[z1,z2,z3,z4,z955,z6]),(0,[z1,z2,z237,z3,z162,z6])],[(0,[z1,z956,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z512]),(0,[z1,z2,z3,z4,z5,z957]),(0,[z1,z2,z3,z4,z5,z958]),(0,[z1,z2,z959,z3,z4,z5]),(0,[z21,z1,z2,z3,z4,z363]),(0,[z1,z3,z904,z4,z28,z6]),(0,[z1,z2,z226,z143,z61,z6])],[(0,[z1,z2,z3,z4,z5,z960]),(0,[z1,z2,z3,z4,z5,z359]),(0,[z2,z3,z4,z5,z906,z6])],[(0,[z293,z169,z3,z4,z5,z6]),(0,[z10,z2,z642,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z961])],[(0,[z1,z962,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z963]),(0,[z964,z1,z2,z3,z4,z5])]],
   [[(0,[z11,z1,z459,z2,z3,z4]),(0,[z697,z179,z3,z4,z5,z6]),(0,[z7,z2,z726,z4,z5,z6]),(0,[z1,z2,z3,z4,z965,z6]),(0,[z1,z822,z3,z4,z5,z6]),(0,[z11,z1,z36,z3,z111,z5]),(0,[z1,z2,z3,z966,z4,z5])],[(0,[z1,z2,z3,z4,z5,z967]),(0,[z1,z2,z3,z968,z4,z5]),(0,[z1,z2,z3,z4,z5,z969]),(0,[z1,z2,z79,z3,z4,z5])],[(0,[z11,z1,z764,z3,z4,z5]),(0,[z11,z1,z55,z106,z4,z5]),(0,[z1,z2,z3,z4,z805,z6])],[(0,[z1,z2,z970,z4,z5,z6]),(0,[z2,z3,z747,z154,z5,z6])],[(0,[z1,z271,z3,z78,z4,z6]),(0,[z2,z3,z4,z809,z41,z6]),(0,[z10,z1,z2,z713,z4,z5]),(0,[z1,z2,z3,z4,z5,z971]),(0,[z1,z2,z741,z143,z4,z6])],[(0,[z11,z1,z249,z3,z4,z5]),(0,[z10,z1,z2,z3,z807,z5]),(0,[z77,z10,z2,z3,z4,z5]),(0,[z1,z816,z2,z3,z4,z5])],[(0,[z11,z10,z156,z3,z4,z5]),(0,[z11,z110,z1,z2,z4,z5]),(0,[z1,z66,z3,z4,z6,z67]),(0,[z1,z2,z916,z3,z4,z5])],[(0,[z1,z2,z3,z364,z4,z5]),(0,[z1,z2,z3,z972,z4,z6]),(0,[z973,z2,z3,z4,z5,z6]),(0,[z1,z36,z3,z111,z5,z6])]],
   [[(0,[z329,z1,z2,z149,z4,z5]),(0,[z11,z1,z227,z3,z4,z5]),(0,[z1,z974,z3,z4,z5,z6]),(0,[z1,z975,z3,z4,z5,z6]),(0,[z11,z1,z12,z3,z4,z5]),(0,[z1,z159,z2,z3,z611,z6])],[(0,[z1,z2,z3,z4,z5,z370]),(0,[z1,z2,z3,z4,z5,z976]),(0,[z977,z1,z2,z3,z4,z5]),(0,[z1,z2,z143,z162,z61,z6]),(0,[z1,z2,z3,z978,z5,z6]),(0,[z1,z2,z20,z178,z4,z5])],[(0,[z252,z1,z3,z250,z4,z5]),(0,[z1,z979,z2,z3,z4,z5])],[(0,[z329,z1,z76,z4,z5,z6]),(0,[z1,z2,z980,z3,z4,z5]),(0,[z89,z109,z2,z3,z4,z6]),(0,[z10,z1,z55,z106,z4,z5]),(0,[z1,z2,z3,z4,z5,z906]),(0,[z11,z1,z2,z3,z4,z28]),(0,[z11,z64,z2,z3,z4,z5]),(0,[z1,z3,z981,z4,z5,z6])],[(0,[z1,z2,z982,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z251]),(0,[z1,z2,z741,z4,z5,z6]),(0,[z1,z2,z71,z3,z115,z116])],[(0,[z87,z169,z3,z4,z5,z512]),(0,[z983,z1,z2,z3,z4,z5]),(0,[z984,z1,z2,z3,z4,z5])],[(0,[z329,z1,z271,z2,z4,z6]),(0,[z10,z1,z249,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z985])],[(0,[z1,z986,z3,z4,z5,z6]),(0,[z2,z23,z726,z4,z5,z6]),(0,[z405,z10,z2,z3,z4,z5])]],
   [[(0,[z11,z593,z2,z3,z4,z5]),(0,[z242,z1,z2,z4,z28,z6])],[(0,[z107,z179,z3,z4,z5,z6]),(0,[z10,z1,z227,z3,z4,z5]),(0,[z10,z1,z12,z3,z4,z5]),(0,[z10,z1,z2,z3,z768,z5]),(0,[z1,z2,z987,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z230])],[(0,[z10,z1,z988,z3,z4,z5]),(0,[z10,z1,z2,z3,z162,z5]),(0,[z1,z989,z2,z3,z4,z5]),(0,[z1,z3,z802,z4,z5,z6]),(1,[z1,z2,z916,z4,z5])],[(0,[z1,z2,z3,z4,z5,z990]),(0,[z11,z336,z2,z23,z4,z5]),(0,[z1,z2,z991,z4,z5,z6]),(0,[z1,z2,z992,z3,z4,z5]),(1,[z1,z2,z199,z116,z6])],[(0,[z11,z1,z2,z3,z4,z5]),(0,[z11,z53,z2,z3,z25,z5]),(0,[z10,z1,z2,z3,z4,z993]),(0,[z10,z1,z2,z3,z4,z28]),(0,[z2,z3,z4,z5,z994,z6])],[(0,[z245,z149,z179,z3,z4,z5]),(0,[z995,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z51,z5,z83])],[(0,[z87,z10,z179,z3,z4,z5]),(0,[z11,z1,z271,z2,z3,z4]),(0,[z367,z10,z2,z3,z4,z5]),(0,[z1,z996,z3,z4,z5,z6]),(0,[z10,z2,z3,z4,z684,z5])],[(0,[z1,z12,z3,z4,z5,z6]),(0,[z10,z179,z3,z250,z4,z5]),(0,[z1,z997,z2,z3,z5,z6]),(0,[z103,z1,z2,z451,z4,z5])]],
   [[(0,[z1,z2,z998,z4,z5,z6]),(0,[z1,z36,z3,z523,z5,z6]),(0,[z1,z44,z2,z3,z4,z409]),(0,[z1,z44,z2,z3,z238,z4])],[(0,[z245,z333,z179,z3,z5,z6])],[(0,[z329,z10,z1,z2,z4,z5]),(0,[z1,z2,z3,z4,z999,z5]),(0,[z1,z2,z869,z4,z5,z6]),(0,[z509,z10,z2,z3,z4,z5]),(0,[z11,z1,z933,z3,z4,z5]),(0,[z1,z2,z3,z1000,z5,z6]),(0,[z1,z950,z3,z4,z5,z6]),(0,[z1,z1001,z2,z3,z5,z6])],[(0,[z1,z418,z3,z4,z5,z6]),(0,[z10,z579,z2,z3,z4,z5]),(0,[z11,z113,z2,z3,z4,z5])],[(0,[z10,z336,z2,z23,z4,z5]),(0,[z11,z2,z3,z4,z5,z906]),(0,[z1002,z2,z3,z4,z5,z6]),(0,[z1003,z1,z2,z3,z4,z5])],[(0,[z10,z1,z2,z3,z4,z5]),(0,[z53,z2,z3,z25,z5,z6]),(0,[z10,z53,z2,z3,z25,z5]),(0,[z1,z2,z3,z4,z1004,z6]),(1,[z1,z2,z60,z28,z6]),(0,[z1,z1005,z3,z4,z5,z6])],[(0,[z10,z459,z2,z179,z3,z4]),(0,[z1,z2,z3,z1006,z5,z6]),(0,[z1,z1007,z3,z4,z5,z6]),(0,[z1,z90,z357,z3,z4,z6]),(0,[z1,z1008,z2,z3,z4,z5]),(0,[z1,z816,z2,z3,z4,z16])],[(0,[z1,z1009,z3,z4,z5,z6]),(0,[z554,z1,z555,z3,z4,z5]),(0,[z1,z2,z3,z4,z15,z134]),(0,[z1010,z2,z3,z4,z5,z6]),(0,[z1011,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1012]),(0,[z1,z2,z3,z14,z5,z83])]],
   [[(0,[z1,z2,z1013,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1014])],[(0,[z10,z55,z179,z3,z4,z5]),(0,[z1,z828,z3,z4,z5,z6]),(0,[z1,z36,z3,z744,z5,z6]),(0,[z1,z1015,z3,z4,z5,z6])],[(0,[z1,z2,z143,z4,z61,z230]),(0,[z19,z1,z2,z916,z4,z5]),(0,[z13,z1,z746,z2,z3,z5])],[(0,[z10,z1,z2,z3,z4,z739]),(0,[z1016,z2,z3,z4,z5,z6]),(0,[z1017,z1,z2,z3,z4,z5])],[(0,[z1018,z1,z2,z3,z4,z5]),(0,[z1,z2,z1019,z3,z5,z6]),(0,[z1,z2,z916,z4,z5,z184]),(0,[z1,z2,z607,z4,z5,z184])],[(0,[z1,z1020,z3,z4,z5,z6]),(0,[z10,z2,z3,z4,z5,z906]),(0,[z1,z2,z3,z4,z5,z1021]),(0,[z1,z2,z3,z162,z61,z6]),(0,[z1,z2,z1022,z4,z5,z6])],[(0,[z1,z1023,z2,z3,z4,z6]),(0,[z7,z11,z2,z8,z4,z5]),(0,[z99,z2,z3,z250,z4,z5])],[(0,[z1,z1024,z3,z4,z5,z6]),(0,[z1,z12,z3,z250,z4,z5]),(0,[z1,z2,z774,z4,z5,z6]),(0,[z1,z2,z538,z4,z61,z6])]],
   [[(0,[z1,z1025,z3,z4,z5,z6]),(1,[z10,z156,z3,z4,z5]),(0,[z1,z2,z228,z4,z5,z184])],[(0,[z10,z2,z3,z4,z5,z270]),(0,[z11,z1,z947,z3,z4,z5]),(0,[z11,z1,z2,z27,z60,z5]),(0,[z1026,z1,z2,z3,z4,z5])],[(0,[z11,z577,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1027]),(0,[z1,z2,z27,z60,z28,z6]),(0,[z1,z2,z538,z60,z5,z6]),(0,[z21,z1,z44,z2,z3,z4])],[(0,[z1,z1028,z2,z3,z4,z6]),(0,[z1,z1029,z2,z3,z5,z6]),(0,[z1,z1030,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z308,z5]),(0,[z430,z1,z2,z558,z4,z5]),(0,[z1,z44,z12,z3,z4,z5]),(0,[z1,z2,z3,z635,z5,z83])],[(0,[z1,z271,z137,z2,z3,z6])],[(0,[z58,z169,z3,z4,z5,z6]),(0,[z1,z1031,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z1032]),(1,[z1,z2,z774,z5,z6])],[(0,[z1,z2,z1033,z3,z4,z5]),(0,[z35,z11,z2,z3,z154,z5]),(0,[z1,z3,z4,z744,z5,z6]),(0,[z1,z2,z3,z4,z1034,z6]),(0,[z1,z3,z111,z744,z5,z6]),(0,[z1,z2,z3,z1035,z4,z5])],[(0,[z336,z2,z23,z4,z5,z24]),(0,[z11,z630,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z542,z16])]],
   [[(0,[z1,z2,z1036,z3,z4,z5]),(0,[z40,z2,z3,z4,z370,z41]),(0,[z1037,z1,z2,z3,z4,z5]),(0,[z110,z1,z2,z71,z4,z5])],[(0,[z1,z2,z1038,z4,z5,z6]),(0,[z1039,z1,z2,z3,z4,z5]),(0,[z1,z2,z1040,z4,z5,z6]),(0,[z2,z3,z4,z5,z1041,z6]),(0,[z1,z1042,z3,z4,z5,z6])],[(0,[z1,z459,z2,z3,z4,z6]),(0,[z1,z137,z2,z34,z5,z6]),(0,[z35,z418,z3,z154,z5,z6]),(0,[z10,z1,z2,z27,z60,z5]),(0,[z1,z2,z3,z4,z251,z6]),(0,[z69,z113,z3,z250,z4,z5])],[(0,[z1,z875,z3,z4,z5,z6]),(0,[z474,z10,z2,z3,z4,z5])],[(0,[z1,z1043,z2,z3,z4,z6]),(0,[z1,z3,z1044,z4,z5,z6]),(0,[z1,z143,z62,z4,z61,z6]),(0,[z1,z2,z3,z115,z116,z6])],[(0,[z1,z2,z3,z4,z5,z1045]),(0,[z1,z171,z3,z4,z5,z175]),(0,[z56,z1,z2,z162,z5,z6])],[(0,[z1,z988,z3,z4,z5,z6]),(0,[z1,z1046,z2,z3,z4,z5])],[(0,[z1,z2,z331,z39,z5,z6])]],
   [[(0,[z377,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1047])],[(0,[z1,z1048,z3,z4,z5,z6]),(0,[z1,z1049,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1050]),(0,[z1,z1051,z2,z3,z4,z5]),(1,[z1,z816,z2,z3,z4])],[(0,[z10,z2,z3,z4,z5,z261]),(0,[z1052,z1,z2,z3,z4,z5]),(0,[z1,z2,z1053,z3,z4,z5]),(0,[z1,z44,z816,z2,z3,z4])],[(0,[z1,z271,z357,z3,z4,z6]),(0,[z1,z2,z1054,z3,z4,z5])],[(0,[z87,z169,z3,z129,z4,z5]),(0,[z1,z2,z3,z4,z5,z1055])],[(0,[z1,z2,z3,z4,z1032,z6]),(0,[z11,z445,z2,z3,z4,z5]),(0,[z1,z90,z3,z349,z4,z6])],[(0,[z87,z10,z169,z3,z4,z5]),(1,[z2,z3,z4,z5,z906]),(0,[z367,z99,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1056]),(0,[z1,z2,z1057,z3,z4,z6]),(0,[z511,z10,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z161])]],
   [[(0,[z113,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1058,z4,z5]),(0,[z1,z137,z2,z149,z3,z5]),(0,[z1,z2,z3,z4,z1059,z6]),(0,[z1,z208,z2,z3,z4,z5]),(0,[z1,z845,z357,z3,z4,z5]),(0,[z10,z1,z1060,z3,z4,z5]),(0,[z1061,z1,z2,z3,z4,z5])],[(0,[z876,z1,z2,z3,z4,z5]),(0,[z10,z109,z2,z3,z4,z5]),(0,[z1,z2,z20,z916,z4,z5]),(0,[z1,z1062,z3,z4,z5,z6])],[(0,[z336,z2,z369,z23,z4,z5]),(0,[z11,z425,z2,z3,z4,z5]),(0,[z1,z2,z1063,z3,z4,z5]),(0,[z19,z1,z2,z20,z4,z5])],[(0,[z1,z1064,z2,z3,z4,z5]),(0,[z1,z1065,z3,z4,z5,z6]),(0,[z1,z2,z3,z1066,z4,z5]),(0,[z10,z1,z2,z3,z4,z932]),(0,[z1,z2,z3,z1067,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1068]),(0,[z1,z1069,z3,z4,z5,z6]),(0,[z10,z1,z2,z3,z4,z786]),(0,[z1,z2,z802,z4,z5,z6]),(0,[z69,z1,z3,z349,z4,z5])],[(0,[z1,z36,z658,z3,z5,z6]),(0,[z293,z10,z2,z3,z4,z5]),(0,[z1,z3,z678,z4,z5,z6]),(0,[z21,z1,z2,z3,z4,z253])],[(0,[z1,z2,z3,z1070,z5,z6]),(0,[z1,z2,z80,z451,z4,z5]),(0,[z2,z3,z4,z5,z906,z182]),(0,[z11,z1,z2,z3,z4,z251]),(0,[z1,z2,z80,z4,z5,z184]),(0,[z1,z3,z1071,z4,z5,z6])],[(0,[z69,z1,z2,z3,z4,z251])]],
   [[(0,[z1,z171,z224,z3,z4,z5]),(0,[z10,z2,z3,z70,z4,z5]),(0,[z1,z817,z2,z3,z4,z6]),(0,[z1,z3,z78,z4,z666,z6]),(0,[z1,z2,z3,z115,z116,z148])],[(0,[z1,z2,z3,z4,z993,z6]),(0,[z1,z2,z1072,z3,z5,z6]),(0,[z1,z2,z125,z255,z3,z4])],[(0,[z87,z10,z555,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1073]),(0,[z11,z157,z1,z76,z4,z5])],[(0,[z474,z179,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1074,z6]),(0,[z13,z1,z2,z3,z276,z5]),(0,[z1075,z2,z3,z4,z5,z6])],[(0,[z1,z333,z3,z78,z5,z6]),(0,[z1,z1076,z2,z3,z4,z6]),(0,[z1,z2,z3,z747,z5,z6]),(0,[z1,z2,z3,z4,z1077,z5]),(0,[z1,z2,z3,z4,z5,z1078]),(0,[z11,z1,z2,z3,z162,z5]),(0,[z1,z2,z3,z744,z5,z6]),(0,[z1,z66,z2,z3,z4,z205])],[(0,[z1,z90,z3,z4,z805,z6]),(0,[z1,z2,z27,z60,z5,z6]),(0,[z1,z1079,z2,z3,z4,z5])],[(0,[z35,z166,z2,z3,z5,z6]),(0,[z10,z2,z3,z4,z5,z432]),(0,[z1,z1080,z2,z3,z4,z5]),(0,[z1081,z1,z2,z3,z4,z5])],[(0,[z10,z179,z3,z4,z5,z31]),(0,[z19,z1,z2,z558,z4,z5]),(0,[z1,z3,z4,z805,z6,z67]),(0,[z1,z2,z20,z375,z4,z5]),(0,[z1,z746,z2,z3,z4,z5])]],
   [[(0,[z1082,z1,z2,z4,z5,z6]),(0,[z7,z2,z364,z8,z4,z5]),(0,[z1,z55,z802,z4,z5,z6]),(0,[z1,z44,z2,z3,z526,z4]),(0,[z242,z1,z2,z774,z5,z6])],[(0,[z1,z280,z2,z3,z4,z5])],[(0,[z245,z459,z179,z3,z4,z6]),(0,[z252,z1,z333,z2,z3,z5]),(0,[z7,z534,z8,z4,z5,z6]),(0,[z1083,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z350,z16]),(0,[z1,z2,z3,z1084,z4,z5])],[(0,[z1,z443,z179,z3,z4,z6]),(0,[z1,z2,z20,z140,z4,z5]),(0,[z1085,z2,z3,z4,z5,z6]),(0,[z1,z2,z478,z4,z5,z184])],[(0,[z10,z179,z3,z78,z4,z5]),(0,[z7,z2,z8,z4,z5,z6]),(0,[z7,z377,z2,z8,z4,z5]),(0,[z1,z2,z3,z1086,z4,z5]),(0,[z1,z72,z2,z3,z372,z5])],[(0,[z1087,z2,z3,z4,z5,z6]),(0,[z1,z1088,z3,z4,z5,z6]),(0,[z1,z38,z2,z199,z4,z6]),(0,[z1,z816,z2,z3,z4,z15])],[(0,[z1,z2,z3,z1089,z4,z5]),(0,[z1,z740,z156,z3,z4,z6]),(1,[z1,z3,z731,z4,z5]),(0,[z1,z2,z331,z3,z28,z6])],[(0,[z1,z333,z3,z5,z31,z6]),(0,[z252,z1,z156,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1090]),(0,[z1,z1091,z3,z4,z5,z6]),(0,[z1,z72,z2,z3,z119,z5]),(0,[z1,z1092,z3,z4,z5,z6]),(0,[z1,z1093,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z34,z4,z5,z6]),(0,[z1,z2,z3,z4,z1094,z5]),(0,[z1,z2,z3,z4,z5,z1095]),(0,[z1,z2,z3,z4,z5,z1096])],[(0,[z11,z1,z159,z38,z2,z3]),(0,[z11,z2,z3,z4,z5,z290])],[(0,[z2,z3,z726,z4,z5,z6]),(0,[z1,z1060,z3,z4,z5,z6]),(0,[z1097,z2,z3,z4,z5,z6]),(0,[z1,z2,z226,z3,z5,z230])],[(0,[z1,z3,z250,z731,z4,z5])],[],[(0,[z69,z1,z3,z250,z4,z251]),(0,[z1,z1098,z3,z4,z5,z6])],[(0,[z1,z534,z3,z4,z5,z6]),(0,[z1,z2,z162,z5,z61,z6])],[(0,[z10,z2,z3,z4,z5,z180]),(0,[z1,z1099,z3,z4,z5,z6]),(0,[z10,z156,z3,z4,z5,z6]),(0,[z1,z3,z62,z4,z5,z6]),(0,[z1,z2,z3,z4,z28,z161]),(0,[z1,z1100,z3,z4,z5,z6]),(0,[z1101,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1102])],[(0,[z1103,z1,z2,z3,z4,z5]),(0,[z1,z106,z802,z4,z5,z6])],[(0,[z40,z492,z2,z3,z4,z6]),(0,[z10,z166,z2,z3,z4,z5]),(0,[z10,z1,z159,z38,z2,z3]),(0,[z1,z2,z1104,z4,z5,z6])],[],[(0,[z1,z2,z3,z1105,z5,z6]),(0,[z10,z1,z792,z3,z4,z5]),(0,[z11,z1,z784,z3,z4,z5]),(0,[z1,z2,z3,z1106,z4,z5])],[(0,[z220,z179,z3,z4,z5,z6]),(0,[z1,z3,z4,z805,z5,z6]),(0,[z1107,z2,z3,z4,z5,z6])],[(0,[z10,z179,z3,z76,z4,z5]),(0,[z1,z2,z3,z4,z5,z1108]),(0,[z40,z10,z2,z3,z4,z41]),(0,[z1,z2,z3,z162,z5,z230]),(0,[z1,z2,z751,z3,z5,z6])],[(0,[z336,z2,z688,z4,z5,z6]),(0,[z1,z3,z1109,z4,z5,z6]),(0,[z10,z1,z2,z199,z4,z5]),(0,[z11,z1,z90,z3,z78,z4]),(0,[z1,z2,z1110,z3,z4,z6])]],
   [[(0,[z220,z10,z179,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1111]),(0,[z1112,z1,z2,z3,z4,z5]),(0,[z1,z1113,z3,z4,z5,z6])],[(0,[z1114,z1,z2,z3,z4,z5]),(0,[z362,z10,z2,z3,z4,z5]),(0,[z1,z55,z106,z4,z5,z6]),(0,[z1,z2,z916,z80,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1115]),(0,[z11,z1,z1091,z3,z4,z5])],[],[(0,[z1,z2,z1116,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1117])],[(0,[z1,z2,z3,z4,z5,z1118]),(0,[z1,z2,z3,z1119,z4,z5]),(0,[z1,z2,z3,z1120,z4,z5]),(0,[z1,z2,z226,z79,z3,z5])],[(0,[z1,z2,z3,z129,z4,z5]),(0,[z1121,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1122]),(0,[z69,z1,z3,z250,z4,z5]),(0,[z1,z1123,z3,z4,z5,z6]),(0,[z1,z816,z2,z3,z4,z6])],[(0,[z252,z1,z137,z2,z3,z5]),(0,[z1,z1124,z3,z4,z5,z6]),(0,[z2,z3,z4,z809,z5,z6]),(0,[z11,z2,z3,z4,z5,z98]),(0,[z1125,z2,z3,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 534) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 534).take 534) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1068).take 122) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1190)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [534, 534, 122] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 115).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 115).take 124).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 239).take 17).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [115, 124, 17] = true :=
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

end PEqualNP.Outside.L_meta_85907

theorem PEqualNP.Outside.L_meta_85907 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 4007714816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 4007714816) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85907.solve