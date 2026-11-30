import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87931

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
  Nat.testBit (3941264008 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0803584d62bc06d8#64 ++ 0x01006b09ac5780db#64 ++ 0xf9c7f8ffe7fc0ffa#64 ++ 0xff38ff1ffcff81ff#64 : BitVec 256),
   (0x2298c322a985b16a#64 ++ 0x045318645530b62d#64 ++ 0xfeb8c723f98ff1ff#64 ++ 0x7fd718e47f31fe3f#64 : BitVec 256),
   (0x452f05c3160ada31#64 ++ 0x08a5e0b862c15b46#64 ++ 0xff3f07c31e0ffe3f#64 ++ 0xbfe7e0f863c1ffc7#64 : BitVec 256),
   (0x17c006b41d506d80#64 ++ 0x82f800d683aa0db0#64 ++ 0xbfc007fc1ff07fc3#64 ++ 0xd7f800ff83fe0ff8#64 : BitVec 256),
   (0x97f5e8001fef0000#64 ++ 0x52febd0003fde000#64 ++ 0xd7fff8001fff8004#64 ++ 0x1affff0003fff000#64 : BitVec 256),
   (0xe7feb7fbc0000000#64 ++ 0x3cffd6ff78000000#64 ++ 0xe7ffffffe0000000#64 ++ 0x1cfffffffc000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 10]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0802104d40100690 0x01004209a80200d2 0x000000dc00000e00 0x8000001b800001c0

def z1 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z2 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z3 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z4 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z5 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0xd7fff8001fff8004 0x1affff0003fff000

def z6 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z7 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0x1800000007fc0ffa 0xe300000000ff81ff

def z8 : W := mkw 0x9ff7f84d7fff06d8 0x53feff09afffe0db 0xfffff8ffffff8ffe 0xffffff1ffffff1ff

def z9 : W := mkw 0x100000041d506d80 0x8200000083aa0db0 0x180000001ff07fc3 0xc300000003fe0ff8

def z10 : W := mkw 0x97f5eeb41fff6d80 0xd2febdd683ffedb0 0xfffffffc1fffffc7 0xdfffffff83fffff8

def z11 : W := mkw 0x67ca17fbc0000000 0x2cf942ff78000000 0xa7c007ffe0000000 0x14f800fffc000000

def z12 : W := mkw 0x0800580c60b404c8 0x01000b018c168099 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z13 : W := mkw 0x452c05821402d821 0x08a580b042805b04 0x063807001803f005 0x00c700e003007e00

def z14 : W := mkw 0x556f05d7165adeb1 0x8aade0bae2cb5bd6 0xff7f07df1e7ffe3f 0xbfefe0fbe3cfffc7

def z15 : W := mkw 0x2290c220a985214a 0x045218441530a429 0x0080c020e18001c0 0x401018041c300038

def z16 : W := mkw 0xe7ffb7fbd60ada31 0x3cfff6ff7ac15b46 0xfffffffffe0ffe3f 0xbfffffffffc1ffc7

def z17 : W := mkw 0xc56634d940000000 0x38acc69b28000000 0x014738dc00000000 0x0028e71b80000000

def z18 : W := mkw 0x229883228901b122 0x0453106451203624 0x063807001803f005 0x00c700e003007e00

def z19 : W := mkw 0xe7feb7fbc901b122 0x3cffd6ff79203624 0xe7fffffff803f005 0x1cffffffff007e00

def z20 : W := mkw 0x0003004102080210 0x0000600820410042 0xf90700c3060c0e3a 0xbf20e01860c181c7

def z21 : W := mkw 0x4d2f5dcf76bedef9 0x09a5ebb9eed7dbdf 0xffffffffffffffff 0xffffffffffffffff

def z22 : W := mkw 0xb7fce322bdc7b16a 0x56ff9c6457b8f62d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z23 : W := mkw 0x0002104940000000 0x0000420928000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z24 : W := mkw 0x37d8c7b6bdd5fdea 0x86fb18f6d7babfbd 0xfff8c7ffffffffff 0xffff18ffffffffff

def z25 : W := mkw 0xaad0fa3ce0b404c8 0x355a1f479c168099 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z26 : W := mkw 0x1000000414504c80 0x82000000828a0990 0x0000000006700e00 0x8000000000ce01c0

def z27 : W := mkw 0x0000000014004800 0x0000000002800900 0x180000001e007e03 0x8300000003c00fc0

def z28 : W := mkw 0xe03eb14bc0000000 0x3c07d62978000000 0x403ff803e0000000 0x0807ff007c000000

def z29 : W := mkw 0x0001480022ac0048 0x0000290004558009 0xf9c7f823e7fc01fa 0x7f38ff047cff803f

def z30 : W := mkw 0xf7fffffbdfefda31 0x7effffff7bfdfb46 0xfffffffffffffe3f 0xbfffffffffffffc7

def z31 : W := mkw 0x0800580860a40048 0x01000b010c148009 0x0000f800e0000000 0x00001f001c000000

def z32 : W := mkw 0x600a17fbc0000000 0x2c0142ff78000000 0x200007ffe0000000 0x040000fffc000000

def z33 : W := mkw 0x05250000160a0000 0x00a4a00002c14000 0xd73f00001e0f8004 0x1ae7e00003c1f000

def z34 : W := mkw 0x100148003fefb16a 0x4200290007fdf62d 0x180000001ffff1ff 0x6300000003fffe3f

def z35 : W := mkw 0xd7ffa5c31f4bda31 0x5afff4b863e97b46 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z36 : W := mkw 0x95652800166a0000 0x52aca50002cd4000 0x0147380006700000 0x0028e70000ce0000

def z37 : W := mkw 0xb7fdeb22bfefb16a 0x56ffbd6457fdf62d 0xffffff23fffff1ff 0x7fffffe47ffffe3f

def z38 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0x194738dc07fc0ffa 0xe328e71b80ff81ff

def z39 : W := mkw 0x629ad7fbe985b16a 0x2c535aff7d30b62d 0xfeb8c7fff98ff1ff 0x7fd718ffff31fe3f

def z40 : W := mkw 0x0803584962ac0258 0x01006b092c55804b 0x4007f803e00c0038 0x2800ff007c018007

def z41 : W := mkw 0x0002104940000000 0x0000420928000000 0x014738dc00000000 0x0028e71b80000000

def z42 : W := mkw 0x0000022000002100 0x0000004400000420 0x28000720000071c3 0x450000e400000e38

def z43 : W := mkw 0x0500048014004800 0x00a0009002800900 0xbf0007c01e007e03 0x97e000f803c00fc0

def z44 : W := mkw 0xd7ffeff71fffffb1 0xdafffdfee3fffff6 0xffffffff1fffffff 0xffffffffe3ffffff

def z45 : W := mkw 0x000006b400106d80 0x800000d680020db0 0x280007fc00007fc3 0xc50000ff80000ff8

def z46 : W := mkw 0x17c000001d400000 0x02f8000003a80000 0x97c000001ff00000 0x12f8000003fe0000

def z47 : W := mkw 0xe7ffb7fbd60a4a11 0x3cfff6ff7ac14942 0xe7ffffffe6000e00 0x9cfffffffcc001c0

def z48 : W := mkw 0xe7fef7fbc9850000 0x3cffdeff7930a000 0xf7fffffff98f8004 0x1effffffff31f000

def z49 : W := mkw 0x400a05c30000da31 0x080140b860001b46 0x280007c300007e3b 0xa50000f860000fc7

def z50 : W := mkw 0xd7ffe9431fef9231 0x5afffd2863fdf246 0xd7fff8031fff803c 0x3affff0063fff007

def z51 : W := mkw 0xd7ffedc31fefda31 0x5afffdb863fdfb46 0xffffffc31ffffe3f 0xbffffff863ffffc7

def z52 : W := mkw 0x0000000400100480 0x0000000080020090 0xb9c000fc07f00fc2 0xd738001f80fe01f8

def z53 : W := mkw 0x0280022409102580 0x00500044812204b0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z54 : W := mkw 0x2a9bdb6febbdb7fa 0x05537b6dfd77b6ff 0xffffffffffffffff 0xffffffffffffffff

def z55 : W := mkw 0xf7feb7fbdd430000 0x7effd6ff7ba86000 0xe7fffffff8038004 0x1cffffffff007000

def z56 : W := mkw 0x67bfc7e3bf8ffb7b 0x0cf7f8fc77f1ff6f 0xffbfc7e3ff8fffff 0xfff7f8fc7ff1ffff

def z57 : W := mkw 0x17c006b01d406900 0x82f800d603a80d20 0x0600070018007001 0x00c000e003000e00

def z58 : W := mkw 0xf7feb7fbdd406900 0xbeffd6ff7ba80d20 0xe7fffffff8007001 0x1cffffffff000e00

def z59 : W := mkw 0x0000000000009020 0x0000000000001204 0x18000000180ff03f 0x230000000301fe07

def z60 : W := mkw 0xeffffffff6bedef9 0x3dfffffffed7dbdf 0xffffffffffffffff 0xffffffffffffffff

def z61 : W := mkw 0x20080322a000b16a 0x040100645400162d 0x28000723e00071fb 0x650000e47c000e3f

def z62 : W := mkw 0x452704c1160a4a11 0x08a4e09822c14942 0x010700c006000e00 0x8020e01800c001c0

def z63 : W := mkw 0x0803184d42380690 0x01006309a84700d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z64 : W := mkw 0xcd673cdd42380690 0x39ace79ba84700d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z65 : W := mkw 0xc7ffa5c3160ada31 0x18fff4b862c15b46 0xffffffc31e0ffe3f 0xbffffff863c1ffc7

def z66 : W := mkw 0x0001480002ac0000 0x0000290000558000 0xd1c7f80007fc0000 0x1a38ff0000ff8000

def z67 : W := mkw 0x2018810280000000 0x0403102050000000 0x4038c003e0000000 0x080718007c000000

def z68 : W := mkw 0x2a9bdb6fe2bc06d8 0x05537b6dfc5780db 0xffffffffe7fc0ffa 0xfffffffffcff81ff

def z69 : W := mkw 0x77ca17ffdd506d80 0xaef942fffbaa0db0 0xbfc007fffff07fc3 0xd7f800fffffe0ff8

def z70 : W := mkw 0x452c05821402d821 0x08a580b042805b04 0xfe380703180ff03f 0x3fc700e06301fe07

def z71 : W := mkw 0x00250000020a0000 0x0004a00000414000 0x403f0000000f8004 0x0807e0000001f000

def z72 : W := mkw 0x000040002985b16a 0x000008000530b62d 0x18000000198ff1ff 0x630000000331fe3f

def z73 : W := mkw 0xe57eb5dbc0000000 0x3cafd6bb78000000 0x417ff8dfe0000000 0x082fff1bfc000000

def z74 : W := mkw 0x00004004209404c8 0x0000080084128099 0xf9c0c0ffe7fc0ffa 0xff38181ffcff81ff

def z75 : W := mkw 0x00010000160a0000 0x0000200002c14000 0x100000001e0f8004 0x0200000003c1f000

def z76 : W := mkw 0x97f5e8001fefda31 0x52febd0003fdfb46 0xdffff8001ffffe3f 0xbbffff0003ffffc7

def z77 : W := mkw 0x9d67384d567a0690 0x53ace709aacf40d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z78 : W := mkw 0x87f4a00000000000 0x10fe940000000000 0x0638000000000000 0x00c7000000000000

def z79 : W := mkw 0xd7e636fd5d506d80 0xbafcc6dfabaa0db0 0xbfc73ffc1ff07fc3 0xd7f8e7ff83fe0ff8

def z80 : W := mkw 0x400a05c300000000 0x080140b860000000 0x200007c300000000 0x040000f860000000

def z81 : W := mkw 0x0290c00009850000 0x005218000130a000 0xd6b8c000198f8004 0x1ad718000331f000

def z82 : W := mkw 0x8035e80002af0000 0x5006bd000055e000 0x403ff800000f8004 0x0807ff000001f000

def z83 : W := mkw 0x402f0143020a9231 0x0805e02860415246 0x403f0003000f803c 0x2807e0006001f007

def z84 : W := mkw 0x57ef07f71f5affb1 0x8afde0fee3eb5ff6 0xffff07ff1fffffff 0xffffe0ffe3ffffff

def z85 : W := mkw 0x37d0c6b4bdd56dca 0x86fa18d697baadb9 0xbfc0c7fcfff07fc3 0xd7f818ff9ffe0ff8

def z86 : W := mkw 0x1540049414504c80 0x82a80092828a0990 0xb9c000fc07f00fc2 0xd738001f80fe01f8

def z87 : W := mkw 0x97f4a0001d430000 0x52fe940003a86000 0x0638000018038004 0x00c7000003007000

def z88 : W := mkw 0x0008010200009020 0x0001002040001204 0xfe380703180ff03f 0x3fc700e06301fe07

def z89 : W := mkw 0x180148043ffc6fd8 0x8300290087ff8dfb 0x180000001ffc7ffb 0xe300000003ff8fff

def z90 : W := mkw 0x1fc35efd7ffc6fd8 0x83f86bdfafff8dfb 0xffc7fffffffc7ffb 0xfff8ffffffff8fff

def z91 : W := mkw 0xe7feb7fbd402d821 0x3cffd6ff7a805b04 0xe7fffffff803f005 0x1cffffffff007e00

def z92 : W := mkw 0xa2d0b238c0000000 0x345a164718000000 0x00c0f83ce0000000 0x00181f079c000000

def z93 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0x6807f8ffe00c0ffa 0xed00ff1ffc0181ff

def z94 : W := mkw 0x100148001fef0000 0x4200290003fde000 0x100000001fff8004 0x0200000003fff000

def z95 : W := mkw 0xb7fdefb6bffffdea 0xd6ffbdf6d7ffffbd 0xffffffffffffffff 0xffffffffffffffff

def z96 : W := mkw 0x87f4a00000000000 0x10fe940000000000 0xc7fff80000000000 0x18ffff0000000000

def z97 : W := mkw 0x97f4a6b41d506d80 0x92fe94d683aa0db0 0xfffffffc1ff07fc3 0xdfffffff83fe0ff8

def z98 : W := mkw 0x0280022009002100 0x0050004401200420 0xbe800720198071c3 0x57d000e403300e38

def z99 : W := mkw 0x1540049414504c80 0x82a80092828a0990 0x014000dc06700e00 0x8028001b80ce01c0

def z100 : W := mkw 0xb7fde902bfef906a 0x56ffbd2057fdf20d 0xd7fff803ffff803c 0x3affff007ffff007

def z101 : W := mkw 0x8010e80000a50000 0x50021d000014a000 0x0000f80000000000 0x00001f0000000000

def z102 : W := mkw 0x0802104d601006d8 0x01004209ac0200db 0xb9c000ffe7f00ffa 0xf738001ffcfe01ff

def z103 : W := mkw 0x07c006b000000000 0x00f800d600000000 0xa7c007fc00000000 0x14f800ff80000000

def z104 : W := mkw 0xf7feb7ffdd506d80 0xbeffd6fffbaa0db0 0xfffffffffff07fc3 0xdffffffffffe0ff8

def z105 : W := mkw 0x92d0e80009e50000 0x525a1d00013ca000 0x00c0f80001f00000 0x00181f00003e0000

def z106 : W := mkw 0x0000400020840048 0x0000080004108009 0xf880c023e18c01fa 0x7f1018047c31803f

def z107 : W := mkw 0x0803184d42380690 0x01006309a84700d2 0xf94738df067c0e3a 0xbf28e71be0cf81c7

def z108 : W := mkw 0x8035e80002af0000 0x5006bd000055e000 0xd1fff80007ff8004 0x1a3fff0000fff000

def z109 : W := mkw 0x08000004201006d8 0x01000000840200db 0x0800000000000ffa 0xe1000000000001ff

def z110 : W := mkw 0x2010c000a085004a 0x040218001410a009 0x0000c000e0000000 0x000018001c000000

def z111 : W := mkw 0x652e17fbc0000000 0x2ca5c2ff78000000 0xe73f07ffe0000000 0x1ce7e0fffc000000

def z112 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0x06b8c720f983f1c5 0x40d718e41f307e38

def z113 : W := mkw 0x22988322a901b16a 0x045310645520362d 0x2e380723f803f1ff 0x65c700e47f007e3f

def z114 : W := mkw 0x87f6b04940000000 0x10fed60928000000 0xe7fff8ffe0000000 0x1cffff1ffc000000

def z115 : W := mkw 0x180148043fff06d8 0x4300290087ffe0db 0x180000001fff8ffe 0xe300000003fff1ff

def z116 : W := mkw 0x97f5ea201fef2100 0x52febd4403fde420 0xffffff201ffff1c7 0x5fffffe403fffe38

def z117 : W := mkw 0x32d8c336a9d5b5ea 0x865b1866d53ab6bd 0xfef8c73ff9fff1ff 0x7fdf18e7ff3ffe3f

def z118 : W := mkw 0xf7feb7fbdd400000 0x3effd6ff7ba80000 0xf7fffffffff00000 0x1efffffffffe0000

def z119 : W := mkw 0xe7f6b6f9c0000000 0x3cfed6df38000000 0x01c7f8fce0000000 0x0038ff1f9c000000

def z120 : W := mkw 0x281bd94be2ad927a 0x05037b297c55b24f 0x403ff803e00f803c 0x2807ff007c01f007

def z121 : W := mkw 0x0000048000004800 0x0000009000000900 0x280007c000007e03 0x850000f800000fc0

def z122 : W := mkw 0x12c0000009400000 0x0258000001280000 0x00c0000001f00000 0x00180000003e0000

def z123 : W := mkw 0xf7fffffbdfef0000 0x7effffff7bfde000 0xf7ffffffffff8004 0x1efffffffffff000

def z124 : W := mkw 0x8ff7f84d62bc06d8 0x11feff09ac5780db 0xfffff8ffe7fc0ffa 0xffffff1ffcff81ff

def z125 : W := mkw 0x2a9bdb6bebadb37a 0x05537b6d7d75b66f 0xfebfff23f98ff1ff 0x7fd7ffe47f31fe3f

def z126 : W := mkw 0xc56634d940000000 0x38acc69b28000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z127 : W := mkw 0x480a15cf6010def9 0x090142b9ec021bdf 0x280007ffe0007ffb 0xe50000fffc000fff

def z128 : W := mkw 0x97f4a6b41d536d80 0xd2fe94d683aa6db0 0xbff807fc1ff3ffc7 0xd7ff00ff83fe7ff8

def z129 : W := mkw 0x000006b400106d80 0x800000d680020db0 0xb9c007fc07f07fc3 0xd73800ff80fe0ff8

def z130 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0x413f00c3060f8e3c 0xa827e01860c1f1c7

def z131 : W := mkw 0xf7ffb7ffdf5affb1 0xbefff6fffbeb5ff6 0xffffffffffffffff 0xffffffffffffffff

def z132 : W := mkw 0x0000400020840048 0x0000080004108009 0x4000c003e00c0038 0x280018007c018007

def z133 : W := mkw 0xa2d0a23080000000 0x345a144610000000 0x0000000000000000 0x0000000000000000

def z134 : W := mkw 0xe7feb7fbc0009020 0x3cffd6ff78001204 0xfffffffff80ff03f 0x3fffffffff01fe07

def z135 : W := mkw 0x87f5a000160a0000 0x10feb40002c14000 0xd7fff8001e0f8004 0x1affff0003c1f000

def z136 : W := mkw 0x600a17fbc0000000 0x2c0142ff78000000 0xe1c7ffffe0000000 0x1c38fffffc000000

def z137 : W := mkw 0xf7fca7b69d506d80 0xbeff94f6d3aa0db0 0xbff807fc1ff07fc3 0xd7ff00ff83fe0ff8

def z138 : W := mkw 0x32d0c234a9d525ca 0x865a1846953aa4b9 0x00c0c03ce1f001c0 0x401818079c3e0038

def z139 : W := mkw 0x482f594f62be96f9 0x0905eb29ec57d2df 0xf9fff8ffe7ff8ffe 0xff3fff1ffcfff1ff

def z140 : W := mkw 0x0001000002080210 0x0000200000410042 0x18000000060c0e3a 0xa300000000c181c7

def z141 : W := mkw 0x97f5a8001f6b0000 0x52feb50003ed6000 0x077f38001e738004 0x00efe70003ce7000

def z142 : W := mkw 0xe7fcb7bac0000000 0x3cff96f758000000 0x06f8ff3ce0000000 0x00df1fe79c000000

def z143 : W := mkw 0x97f4a0001d430000 0x52fe940003a86000 0xc7fff80018038004 0x18ffff0003007000

def z144 : W := mkw 0x77ffc7f7bfdffffb 0x8efff8fef7fbffff 0xffffc7ffffffffff 0xfffff8ffffffffff

def z145 : W := mkw 0x92f5e8000bef0000 0x525ebd00017de000 0x40fff80001ff8004 0x081fff00003ff000

def z146 : W := mkw 0x0802104d601006d8 0x01004209ac0200db 0x280000ffe0000ffa 0xe500001ffc0001ff

def z147 : W := mkw 0x20084322a084b16a 0x040108645410962d 0xf880c723e18c71fb 0x7f1018e47c318e3f

def z148 : W := mkw 0x17c006b01d406900 0x82f800d603a80d20 0xa7c007fc18007001 0x14f800ff83000e00

def z149 : W := mkw 0xe03eb7fbc0000000 0x3c07d6ff78000000 0x603fffffe0000000 0x0c07fffffc000000

def z150 : W := mkw 0x600a17fbe000b16a 0x2c0142ff7c00162d 0x280007ffe00071fb 0x650000fffc000e3f

def z151 : W := mkw 0xe03ff94bc2af0000 0x7c07ff297855e000 0x403ff803e00f8004 0x0807ff007c01f000

def z152 : W := mkw 0x0000000400100480 0x0000000080020090 0x014000dc06700e00 0x8028001b80ce01c0

def z153 : W := mkw 0x17c148001fec0000 0x02f8290003fd8000 0xd7c7f8001ffc0000 0x1af8ff0003ff8000

def z154 : W := mkw 0x452704c1160a4a11 0x08a4e09822c14942 0xbf0707c01e007e03 0x97e0e0f803c00fc0

def z155 : W := mkw 0x00090102160ada31 0x0001202042c15b46 0xfe3807031e0ffe3f 0xbfc700e063c1ffc7

def z156 : W := mkw 0x400b05c30208da31 0x080160b860411b46 0xf90707c3060c7e3b 0xbf20e0f860c18fc7

def z157 : W := mkw 0xe7fef7fbe985214a 0x3cffdeff7d30a429 0xe7ffffffe18001c0 0x5cfffffffc300038

def z158 : W := mkw 0x97f7e8411fef0210 0x52fefd0823fde042 0xfffff8c31fff8e3e 0xbfffff1863fff1c7

def z159 : W := mkw 0x57ef07f31f4afb31 0x8afde0fe63e95f66 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z160 : W := mkw 0x0291c8000bad0000 0x005239000175a000 0xd7fff8001fff8004 0x1affff0003fff000

def z161 : W := mkw 0x0800180c40300480 0x0100030188060090 0x0040381c00700000 0x00080703800e0000

def z162 : W := mkw 0x67bcc7a2bd87f96b 0x0cf798f457b0ff2d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z163 : W := mkw 0x2290c220a985214a 0x045218441530a429 0xf880c023e18c01fa 0x7f1018047c31803f

def z164 : W := mkw 0x0000400020840048 0x0000080004108009 0x18000000018c01fa 0x630000000031803f

def z165 : W := mkw 0x17c002201d402100 0x02f8004403a80420 0xbfc007201ff071c3 0x57f800e403fe0e38

def z166 : W := mkw 0xe7feb7fbc000da31 0x3cffd6ff78001b46 0xefffffffe0007e3b 0xbdfffffffc000fc7

def z167 : W := mkw 0xe03eb14bc0000000 0x3c07d62978000000 0xe1fff8ffe0000000 0x1c3fff1ffc000000

def z168 : W := mkw 0x452704c1160a4a11 0x08a4e09822c14942 0xf90700c3060c0e3a 0xbf20e01860c181c7

def z169 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0x163800001fff8004 0x02c7000003fff000

def z170 : W := mkw 0xe7ffb7fbc20a9231 0x3cfff6ff78415246 0xe7ffffffe00f803c 0x3cfffffffc01f007

def z171 : W := mkw 0x00034041228c0258 0x000068082451804b 0xf987c0e3e78c0ffa 0xff30f81c7cf181ff

def z172 : W := mkw 0x07c216f940000000 0x00f842df28000000 0xe7c7ffffe0000000 0x1cf8fffffc000000

def z173 : W := mkw 0x2290822089012102 0x0452104411202420 0x0000000000000000 0x0000000000000000

def z174 : W := mkw 0x57ca07f71d50ffb1 0x8af940fee3aa1ff6 0xbfc007ff1ff07ffb 0xf7f800ffe3fe0fff

def z175 : W := mkw 0x37d8c7b2bdc5f96a 0x86fb18f657b8bf2d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z176 : W := mkw 0x0008410220849068 0x000108204410920d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z177 : W := mkw 0x9575e80016ef0000 0x52aebd0002dde000 0x417ff800067f8004 0x082fff0000cff000

def z178 : W := mkw 0x000006b000006900 0x800000d600000d20 0x0000070000007001 0x000000e000000e00

def z179 : W := mkw 0x97f5e8003fef0048 0x52febd0007fde009 0xfffff823ffff81fe 0x7fffff047ffff03f

def z180 : W := mkw 0xe7fef7fbe985b16a 0x3cffdeff7d30b62d 0xfffffffff98ff1ff 0x7fffffffff31fe3f

def z181 : W := mkw 0xa2d2b279c0000000 0x345a564f38000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z182 : W := mkw 0xd56f2dc3166ada31 0x5aade5b862cd5b46 0xff7f3fc31e7ffe3f 0xbfefe7f863cfffc7

def z183 : W := mkw 0x400805820000d821 0x080100b040001b04 0x0000070000007001 0x000000e000000e00

def z184 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z185 : W := mkw 0x452f05c3160a0000 0x08a5e0b862c14000 0xf73f07c31e0f8004 0x1ee7e0f863c1f000

def z186 : W := mkw 0xeffffffbe2ac0258 0x3dffffff7c55804b 0xe7ffffffe00c0038 0x3cfffffffc018007

def z187 : W := mkw 0x9ad0f80c69f504c8 0x535a1f018d3ea099 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z188 : W := mkw 0x17c216fd5d506d80 0x82f842dfabaa0db0 0xffc7fffffff07fc3 0xdff8fffffffe0ff8

def z189 : W := mkw 0x0d27584d76be06d8 0x01a4eb09aed7c0db 0xfffff8ffffff8ffe 0xffffff1ffffff1ff

def z190 : W := mkw 0x0802584d60b404c8 0x01004b09ac168099 0xe1c7f8ffe1f001c0 0x5c38ff1ffc3e0038

def z191 : W := mkw 0xa010b008c0000000 0x3402160118000000 0x0000f800e0000000 0x00001f001c000000

def z192 : W := mkw 0x450a05c31400da31 0x08a140b862801b46 0xbf0007c31e007e3b 0xb7e000f863c00fc7

def z193 : W := mkw 0xe7fca7b28901b122 0x3cff94f651203624 0x063807001803f005 0x00c700e003007e00

def z194 : W := mkw 0x0000000000000000 0x0000000000000000 0xb8800020018001c2 0x5710000400300038

def z195 : W := mkw 0xe7fca7b280000000 0x3cff94f650000000 0xa7f807fc00000000 0x14ff00ff80000000

def z196 : W := mkw 0x4524048014024801 0x08a4809002804900 0x0000000000000000 0x0000000000000000

def z197 : W := mkw 0x0803184d42380690 0x01006309a84700d2 0xb9c738fc07f00fc2 0xd738e71f80fe01f8

def z198 : W := mkw 0x0803584d6bbdb7fa 0x01006b09ad77b6ff 0xf9c7f8ffffffffff 0xff38ff1fffffffff

def z199 : W := mkw 0x00010000160ada31 0x0000200002c15b46 0x180000001e0ffe3f 0xa300000003c1ffc7

def z200 : W := mkw 0x452e05c300000000 0x08a5c0b860000000 0xe73f07c300000000 0x1ce7e0f860000000

def z201 : W := mkw 0x9ff7fefd7fff6fd8 0xd3feffdfafffedfb 0xffffffffffffffff 0xffffffffffffffff

def z202 : W := mkw 0x482f594b62ae9279 0x0905eb296c55d24f 0x403ff803e00f803c 0x2807ff007c01f007

def z203 : W := mkw 0x0525480016ae0000 0x00a4a90002d5c000 0xd7fff8001fff8004 0x1affff0003fff000

def z204 : W := mkw 0x0801480436bedef9 0x0100290086d7dbdf 0x180000001fffffff 0xe300000003ffffff

def z205 : W := mkw 0x8040301840000000 0x3008060308000000 0x0040381c00000000 0x0008070380000000

def z206 : W := mkw 0x0a93d84d6bbd06d8 0x01527b09ad77a0db 0xfffff8ffffff8ffe 0xffffff1ffffff1ff

def z207 : W := mkw 0xaad3fa7de2bc06d8 0x355a7f4fbc5780db 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z208 : W := mkw 0x9ff7f8497fef0258 0x53feff092ffde04b 0xd7fff803ffff803c 0x3affff007ffff007

def z209 : W := mkw 0x17c000001d400000 0x02f8000003a80000 0x0600000018000000 0x00c0000003000000

def z210 : W := mkw 0xe7fef7fbe0840048 0x3cffdeff7c108009 0xffffffffe18c01fa 0x7ffffffffc31803f

def z211 : W := mkw 0xb7fca3229d43b122 0x56ff946453a87624 0x063807001803f005 0x00c700e003007e00

def z212 : W := mkw 0x402f0143160ada31 0x0805e02862c15b46 0x583f00031e0ffe3f 0xab07e00063c1ffc7

def z213 : W := mkw 0x12c0023409502580 0x82580046812a04b0 0xbec0073c19f071c3 0x57d800e7833e0e38

def z214 : W := mkw 0x07c006b009002100 0x00f800d601200420 0xbfc007fc198071c3 0x57f800ff83300e38

def z215 : W := mkw 0x452f15cb560ada31 0x08a5e2b96ac15b46 0xfffffffffe0ffe3f 0xbfffffffffc1ffc7

def z216 : W := mkw 0x0000400020840048 0x0000080004108009 0x0080c020e18001c0 0x401018041c300038

def z217 : W := mkw 0x17c306f51f586f90 0x82f860dea3eb0df2 0xffc707ff1ffc7ffb 0xfff8e0ffe3ff8fff

def z218 : W := mkw 0xd7fded821fefd821 0x5affbdb043fdfb04 0xd7ffff001ffff005 0x1affffe003fffe00

def z219 : W := mkw 0x000040002985b16a 0x000008000530b62d 0xf880c023f98ff1ff 0x7f1018047f31fe3f

def z220 : W := mkw 0x57e706f51f5a6f91 0x8afce0dea3eb4df2 0xbfc707fc1ff07fc3 0xd7f8e0ff83fe0ff8

def z221 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0xf880c023e7fc0ffa 0xff1018047cff81ff

def z222 : W := mkw 0x452c05821402d821 0x08a580b042805b04 0xbf3807c01e03fe07 0x97e700f803c07fc0

def z223 : W := mkw 0x2a98db2ee9b5b5ea 0x05531b65dd36b6bd 0xfef8ff3ff9fff1ff 0x7fdf1fe7ff3ffe3f

def z224 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0x2e0007fc18007fc3 0xc5c000ff83000ff8

def z225 : W := mkw 0x0000000000000000 0x0000000000000000 0xe080c023e0000000 0x1c1018047c000000

def z226 : W := mkw 0xc7e636f940000000 0x38fcc6df28000000 0xa7c73ffc00000000 0x14f8e7ff80000000

def z227 : W := mkw 0x0000000000000000 0x0000000000000000 0x91c0000007f00000 0x1238000000fe0000

def z228 : W := mkw 0x1fc3584d7ffc06d8 0x03f86b09afff80db 0xffc7f8fffffc0ffa 0xfff8ff1fffff81ff

def z229 : W := mkw 0x000841022985b16a 0x000108204530b62d 0xfe380703198ff1ff 0x7fc700e06331fe3f

def z230 : W := mkw 0x652f07e3b60afb7b 0x0ca5e0fc76c15f6f 0xff3f07e3fe0fffff 0xffe7e0fc7fc1ffff

def z231 : W := mkw 0xc7f6b4d940000000 0x38fed69b28000000 0xc7fff8dc00000000 0x18ffff1b80000000

def z232 : W := mkw 0x37d887b69d506d80 0x86fb10f6d3aa0db0 0xfff8c7fffff07fc3 0xdfff18fffffe0ff8

def z233 : W := mkw 0x2299c322bf8ffb7b 0x0453386457f1ff6f 0xfeb8c723ff8fffff 0xffd718e47ff1ffff

def z234 : W := mkw 0x050304c116084a10 0x00a0609822c10942 0xff0707c31e0c7e3b 0xbfe0e0f863c18fc7

def z235 : W := mkw 0xefffffffe2bc06d8 0x3dfffffffc5780db 0xffffffffe7fc0ffa 0xfffffffffcff81ff

def z236 : W := mkw 0xc56f35db560ada31 0x38ade6bb6ac15b46 0xff7f3fdf1e0ffe3f 0xbfefe7fbe3c1ffc7

def z237 : W := mkw 0x0500048414104c80 0x00a0009082820990 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z238 : W := mkw 0x653fc5c3b68fda7b 0x0ca7f8b876d1fb4f 0xff3fc7c3fe0ffe3f 0xbfe7f8f87fc1ffc7

def z239 : W := mkw 0x600a114bc0000000 0x2c01422978000000 0x00000003e0000000 0x000000007c000000

def z240 : W := mkw 0x0803184942280210 0x0100630928450042 0x0007380000000000 0x0000e70000000000

def z241 : W := mkw 0x97f7f8495fef0000 0x52feff092bfde000 0xf7fff8ffffff8004 0x1effff1ffffff000

def z242 : W := mkw 0xe7fca7b280000000 0x3cff94f650000000 0xc7ffff0000000000 0x18ffffe000000000

def z243 : W := mkw 0x452704c1160ada31 0x08a4e09822c15b46 0x190700c01e0ffe3f 0xa320e01803c1ffc7

def z244 : W := mkw 0x12c0023409502580 0x82580046812a04b0 0x00c0003c01f001c0 0x40180007803e0038

def z245 : W := mkw 0x97f5eeb01fef0000 0x52febdd603fde000 0xf7fffffc1fff8004 0x1effffff83fff000

def z246 : W := mkw 0x17c004801d404800 0x02f8009003a80900 0xbfc007c01ff07e03 0x97f800f803fe0fc0

def z247 : W := mkw 0xa7f4b238c0000000 0x34fe964718000000 0xc7fff83ce0000000 0x18ffff079c000000

def z248 : W := mkw 0x2a90da2ce9b525ca 0x05521b459d36a4b9 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z249 : W := mkw 0xeffeffffe0b404c8 0x3dffdffffc168099 0xe7ffffffe1f001c0 0x5cfffffffc3e0038

def z250 : W := mkw 0x97f5ec941fff4c80 0xd2febd9283ffe990 0xd7fff8dc1fff8e04 0x9affff1b83fff1c0

def z251 : W := mkw 0xe7fca7b280000000 0x3cff94f650000000 0x0638070000000000 0x00c700e000000000

def z252 : W := mkw 0x47ee07f300000000 0x08fdc0fe60000000 0xe7ff07ff00000000 0x1cffe0ffe0000000

def z253 : W := mkw 0x87f4a6b000000000 0x10fe94d600000000 0xe7fffffc00000000 0x1cffffff80000000

def z254 : W := mkw 0x400b05c3160ada31 0x080160b862c15b46 0x380007c31e0ffe3f 0xa70000f863c1ffc7

def z255 : W := mkw 0x0000000000000000 0x0000000000000000 0xb90000c006000e02 0x9720001800c001c0

def z256 : W := mkw 0x2018c102a085906a 0x040318205410b20d 0xfe38c703f80ff03f 0x3fc718e07f01fe07

def z257 : W := mkw 0x97d0e8001de50000 0x52fa1d0003bca000 0x97c0f8001ff00000 0x12f81f0003fe0000

def z258 : W := mkw 0x17c004941d504c80 0x82f8009283aa0990 0x97c000dc1ff00e00 0x92f8001b83fe01c0

def z259 : W := mkw 0x452e05c30000da31 0x08a5c0b860001b46 0xef3f07c300007e3b 0xbde7e0f860000fc7

def z260 : W := mkw 0xbffffb6fffffb7fa 0x57ffff6dfffff6ff 0xffffffffffffffff 0xffffffffffffffff

def z261 : W := mkw 0x280b5b6fe2bcb7fa 0x05016b6dfc5796ff 0xf9c7ffffe7fc7ffb 0xff38fffffcff8fff

def z262 : W := mkw 0x0000000009002100 0x0000000001200420 0x18000000198071c3 0x4300000003300e38

def z263 : W := mkw 0x0003004502180690 0x00006008a04300d2 0xf9c700ff07fc0ffa 0xff38e01fe0ff81ff

def z264 : W := mkw 0x2018c102a985b16a 0x040318205530b62d 0x5838c003f98ff1ff 0x6b0718007f31fe3f

def z265 : W := mkw 0x080148042bbdb7fa 0x010029008577b6ff 0x180000001fffffff 0xe300000003ffffff

def z266 : W := mkw 0x0003484102ac0210 0x0000690820558042 0xf9c7f8c307fc0e3a 0xbf38ff1860ff81c7

def z267 : W := mkw 0x3fdbdffffffdfffa 0x87fb7bffffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z268 : W := mkw 0x0500048014004800 0x00a0009002800900 0x0600070018007001 0x00c000e003000e00

def z269 : W := mkw 0x0801080402380690 0x01002100804700d2 0x0000000006700e00 0x8000000000ce01c0

def z270 : W := mkw 0x0290c00029850048 0x005218000530a009 0xfeb8c023f98f81fe 0x7fd718047f31f03f

def z271 : W := mkw 0xe83ff94be2ac0258 0x3d07ff297c55804b 0x403ff803e00c0038 0x2807ff007c018007

def z272 : W := mkw 0x0008010200000000 0x0001002040000000 0xe638070300000000 0x1cc700e060000000

def z273 : W := mkw 0x8034a00000030000 0x5006940000006000 0x0038000000038004 0x0007000000007000

def z274 : W := mkw 0xe7feb14bc0000000 0x3cffd62978000000 0xc7fff803e0000000 0x18ffff007c000000

def z275 : W := mkw 0x4d2f5dcf62bc06d8 0x09a5ebb9ec5780db 0xffffffffe7fc0ffa 0xfffffffffcff81ff

def z276 : W := mkw 0x4d271ccd563a4e91 0x09a4e399aac749d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z277 : W := mkw 0x40270041020a0211 0x0804e00820414042 0x0007000000000000 0x0000e00000000000

def z278 : W := mkw 0xe7fffffbc2af0000 0x7cffffff7855e000 0xe7ffffffe00f8004 0x1cfffffffc01f000

def z279 : W := mkw 0x67be87e380000000 0x0cf7d0fc70000000 0xe7bfc7e3e0000000 0x1cf7f8fc7c000000

def z280 : W := mkw 0xb2d0ea20a9e5214a 0x565a1d44153ca429 0x00c0f820e1f001c0 0x40181f041c3e0038

def z281 : W := mkw 0x2298832280000000 0x0453106450000000 0xe6b8c723e0000000 0x1cd718e47c000000

def z282 : W := mkw 0xb2d8eb22a9e5b16a 0x565b1d64553cb62d 0xfef8ff23f9fff1ff 0x7fdf1fe47f3ffe3f

def z283 : W := mkw 0x57ee07f71d506d80 0x8afdc0fee3aa0db0 0xffff07ff1ff07fc3 0xdfffe0ffe3fe0ff8

def z284 : W := mkw 0x080216fd60106fd8 0x810042dfac020dfb 0x280007ffe0007ffb 0xe50000fffc000fff

def z285 : W := mkw 0x229ad36be985b16a 0x04535a6d7d30b62d 0xfffffffff98ff1ff 0x7fffffffff31fe3f

def z286 : W := mkw 0x0010c00000850000 0x000218000010a000 0x4038c000000f8004 0x080718000001f000

def z287 : W := mkw 0x000040002085906a 0x000008000410b20d 0x00000000000f803c 0x200000000001f007

def z288 : W := mkw 0x57ef05c31f4ada31 0x0afde0b863e95b46 0xffff07c31ffffe3f 0xbfffe0f863ffffc7

def z289 : W := mkw 0x2298c7b6a995fdea 0x845318f6d532bfbd 0xfeb8c7fff98fffff 0xffd718ffff31ffff

def z290 : W := mkw 0x0801580c62bc04c8 0x01002b018c578099 0xd1c7f83ce7fc01c0 0x5a38ff079cff8038

def z291 : W := mkw 0x9ff5e8043fff06d8 0x53febd0087ffe0db 0xdffff8001fff8ffe 0xfbffff0003fff1ff

def z292 : W := mkw 0x603fc143a28f927b 0x0c07f8287451f24f 0x403fc003e00f803c 0x2807f8007c01f007

def z293 : W := mkw 0x229a936bc0000000 0x0453526d78000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z294 : W := mkw 0x452f4dc316aeda31 0x08a5e9b862d5db46 0xffffffc31ffffe3f 0xbffffff863ffffc7

def z295 : W := mkw 0x2018c322a085b16a 0x040318645410b62d 0x6838c723e00ff1ff 0x6d0718e47c01fe3f

def z296 : W := mkw 0x2a93da6debbd27da 0x05527b4dbd77a4fb 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z297 : W := mkw 0xb7fdeb229fef0000 0x56ffbd6453fde000 0xf7ffff23ffff8004 0x1effffe47ffff000

def z298 : W := mkw 0x20080322a000b16a 0x040100645400162d 0xfe380723f80ff1ff 0x7fc700e47f01fe3f

def z299 : W := mkw 0x280a136fe010b7fa 0x0501426dfc0216ff 0x280007ffe0007ffb 0xe50000fffc000fff

def z300 : W := mkw 0x17c14eb41ffc6d80 0x82f829d683ff8db0 0xffc7fffc1ffc7fc3 0xdff8ffff83ff8ff8

def z301 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0x2880c723e18071fb 0x651018e47c300e3f

def z302 : W := mkw 0xb2d0fa38c9e50000 0x765a1f47193ca000 0x00c0f83ce1f00000 0x00181f079c3e0000

def z303 : W := mkw 0x07c006b400106d80 0x80f800d680020db0 0xafc007fc00007fc3 0xd5f800ff80000ff8

def z304 : W := mkw 0x050006b414106d80 0x80a000d682820db0 0xbf0007fc1e007fc3 0xd7e000ff83c00ff8

def z305 : W := mkw 0x0003004102080210 0x0000600820410042 0x40070003000c0038 0x2800e00060018007

def z306 : W := mkw 0xe7feb7fbc9002100 0x3cffd6ff79200420 0xfffffffff98071c3 0x5fffffffff300e38

def z307 : W := mkw 0x402f05c3020ada31 0x0805e0b860415b46 0x683f07c3000ffe3f 0xad07e0f86001ffc7

def z308 : W := mkw 0x8837f84d62bf06d8 0x5106ff09ac57e0db 0xf9fff8ffe7ff8ffe 0xff3fff1ffcfff1ff

def z309 : W := mkw 0x0803584962ac0258 0x01006b092c55804b 0xe1c7f8ffe00c0038 0x3c38ff1ffc018007

def z310 : W := mkw 0x0000000400100480 0x0000000080020090 0x00c0003c01f001c0 0x40180007803e0038

def z311 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0x1e0007001ff07fc3 0xc3c000e003fe0ff8

def z312 : W := mkw 0x0001480002ac0000 0x0000290000558000 0x1000000007fc0000 0x0200000000ff8000

def z313 : W := mkw 0xe56e37fbc0000000 0x3cadc6ff78000000 0x21473fffe0000000 0x0428e7fffc000000

def z314 : W := mkw 0x1fc31efd5f786f90 0x83f863dfabef0df2 0xbfc73ffc1ff07fc3 0xd7f8e7ff83fe0ff8

def z315 : W := mkw 0x0000480000a40000 0x0000090000148000 0x00c0f80001f00000 0x00181f00003e0000

def z316 : W := mkw 0x20001238c0000000 0x2400024718000000 0x0000003ce0000000 0x000000079c000000

def z317 : W := mkw 0x402f0143020a9231 0x0805e02860415246 0xf93f00c3060f8e3e 0xbf27e01860c1f1c7

def z318 : W := mkw 0x12c002341d506d80 0x8258004683aa0db0 0x18c0003c1ff07fc3 0xc318000783fe0ff8

def z319 : W := mkw 0x452d0582160ada31 0x08a5a0b042c15b46 0x1e3807001e0ffe3f 0xa3c700e003c1ffc7

def z320 : W := mkw 0x9ad3f84d6bfd06d8 0x535a7f09ad7fa0db 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z321 : W := mkw 0x95652c94167a4c80 0xd2aca59282cf4990 0x014738dc06700e00 0x8028e71b80ce01c0

def z322 : W := mkw 0xe7fef7fbe085906a 0x3cffdeff7c10b20d 0xe7ffffffe00f803c 0x3cfffffffc01f007

def z323 : W := mkw 0x400a05c30000da31 0x080140b860001b46 0xfe3807c3180ffe3f 0xbfc700f86301ffc7

def z324 : W := mkw 0xa2d0f238e985214a 0x345a1e471d30a429 0x00c0f83ce18001c0 0x40181f079c300038

def z325 : W := mkw 0x652f17fbd60ada31 0x2ca5e2ff7ac15b46 0xff3f07fffe0ffe3f 0xbfe7e0ffffc1ffc7

def z326 : W := mkw 0x0000000000000000 0x0000000000000000 0xf8000003000c003a 0x3f00000060018007

def z327 : W := mkw 0x0001080002280000 0x0000210000450000 0x0147380006700000 0x0028e70000ce0000

def z328 : W := mkw 0x3298c326bdd5fdea 0x86531864d7babfbd 0xfeb8c723ffffffff 0xffd718e47fffffff

def z329 : W := mkw 0x078006a01d006900 0x00f000d403a00d20 0xbf8007e01f807fc3 0xd7f000fc03f00ff8

def z330 : W := mkw 0x0298c10209859020 0x005318204130b204 0xfeb8c703198ff03f 0x3fd718e06331fe07

def z331 : W := mkw 0x0000000400100480 0x0000000080020090 0x280000fc00000fc2 0xc500001f800001f8

def z332 : W := mkw 0x452e05c31402da31 0x08a5c0b862805b46 0x2e3807c31803fe3f 0xa5c700f863007fc7

def z333 : W := mkw 0x402c010200029021 0x0805802040005204 0x0038000000038004 0x0007000000007000

def z334 : W := mkw 0x17c006b01d406900 0x82f800d603a80d20 0xbf0007c01e007e03 0x97e000f803c00fc0

def z335 : W := mkw 0x95652800166a0000 0x52aca50002cd4000 0xd77f38001e7f8004 0x1aefe70003cff000

def z336 : W := mkw 0x100148001fef0000 0x4200290003fde000 0xd1c7f8001fff8004 0x1a38ff0003fff000

def z337 : W := mkw 0x82d0a00000000000 0x105a140000000000 0x00c0f80000000000 0x00181f0000000000

def z338 : W := mkw 0x0280422029842148 0x0050084405308429 0xfe80c723f98c71fb 0x7fd018e47f318e3f

def z339 : W := mkw 0x87f5e80002af0000 0x50febd000055e000 0xc7fff800000f8004 0x18ffff000001f000

def z340 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0x263807ffe0000000 0x04c700fffc000000

def z341 : W := mkw 0x600807b280000000 0x2c0100f650000000 0x0000070000000000 0x000000e000000000

def z342 : W := mkw 0x97f5e8041fff0480 0x52febd0083ffe090 0xfffff8fc1fff8fc6 0xdfffff1f83fff1f8

def z343 : W := mkw 0xfffffffffffc6fd8 0xbfffffffffff8dfb 0xfffffffffffc7ffb 0xffffffffffff8fff

def z344 : W := mkw 0x100000001d430000 0x4200000003a86000 0x0000000018038004 0x0000000003007000

def z345 : W := mkw 0x97fde9021fef9020 0x52ffbd2043fdf204 0xffffff031ffff03f 0x3fffffe063fffe07

def z346 : W := mkw 0x0802104960000258 0x010042092c00004b 0x00000003e0000038 0x200000007c000007

def z347 : W := mkw 0x200803228000b122 0x0401006450001624 0x0000070000007001 0x000000e000000e00

def z348 : W := mkw 0x128002241d506d80 0x8250004483aa0db0 0xbe8007201ff07fc3 0xd7d000e403fe0ff8

def z349 : W := mkw 0x4d2f1dcf563adeb1 0x09a5e3b9eac75bd6 0xff7f3fdf1e7ffe3f 0xbfefe7fbe3cfffc7

def z350 : W := mkw 0x2299cb22abadb16a 0x045339645575b62d 0xffffff23fffff1ff 0x7fffffe47ffffe3f

def z351 : W := mkw 0xe7feb7ffc0106d80 0xbcffd6fff8020db0 0xefffffffe0007fc3 0xddfffffffc000ff8

def z352 : W := mkw 0x9565680016ee0000 0x52acad0002ddc000 0xd1c7f80007fc0000 0x1a38ff0000ff8000

def z353 : W := mkw 0xe7feb7fbd4004800 0x3cffd6ff7a800900 0xfffffffffe007e03 0x9fffffffffc00fc0

def z354 : W := mkw 0x452e05c300009020 0x08a5c0b860001204 0xff3f07c3180ff03f 0x3fe7e0f86301fe07

def z355 : W := mkw 0x97f5a800166a0000 0x52feb50002cd4000 0xc7fff80006700000 0x18ffff0000ce0000

def z356 : W := mkw 0x0000023400102580 0x80000046800204b0 0x0000003c000001c0 0x4000000780000038

def z357 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0x290707c306007e3b 0xa520e0f860c00fc7

def z358 : W := mkw 0x052d0102160a9020 0x00a5a02042c15204 0xff3f07031e0ff03f 0x3fe7e0e063c1fe07

def z359 : W := mkw 0x17c046b43dd46dc8 0x82f808d687ba8db9 0xffc0c7fffffc7ffb 0xfff818ffffff8fff

def z360 : W := mkw 0x07c0000000000000 0x00f8000000000000 0x87c0000000000000 0x10f8000000000000

def z361 : W := mkw 0x0524000000000000 0x00a4800000000000 0xc73f000000000000 0x18e7e00000000000

def z362 : W := mkw 0x17c002341d502580 0x82f8004683aa04b0 0x97c0003c1ff001c0 0x52f8000783fe0038

def z363 : W := mkw 0x9ff7f84d5fff0690 0x53feff09abffe0d2 0xd7fff8dc1fff8e04 0x9affff1b83fff1c0

def z364 : W := mkw 0x0500000014000000 0x00a0000002800000 0x970000001e000000 0x12e0000003c00000

def z365 : W := mkw 0xa2d8f33ae985b16a 0x345b1e675d30b62d 0xfef8ff3ff98ff1ff 0x7fdf1fe7ff31fe3f

def z366 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0x5807f803e7fc0ffa 0xeb00ff007cff81ff

def z367 : W := mkw 0x452f45c33f8ffb7b 0x08a5e8b867f1ff6f 0xff3f07c31f8fffff 0xffe7e0f863f1ffff

def z368 : W := mkw 0x1803584d7fff06d8 0x43006b09afffe0db 0xf9c7f8ffffff8ffe 0xff38ff1ffffff1ff

def z369 : W := mkw 0x680b5fffe2bc06d8 0x2d016bfffc5780db 0xf9c7ffffe7fc0ffa 0xff38fffffcff81ff

def z370 : W := mkw 0x0002104940000000 0x0000420928000000 0x4007f803e0000000 0x0800ff007c000000

def z371 : W := mkw 0x20080102a000906a 0x040100205400120d 0x00000003e0000038 0x200000007c000007

def z372 : W := mkw 0x0002104d40100480 0x00004209a8020090 0xf9c7f8ffe7f00fc2 0xdf38ff1ffcfe01f8

def z373 : W := mkw 0x9ff5f80c7fff04c8 0x53febf018fffe099 0xd7fff83cffff81c4 0x5affff079ffff038

def z374 : W := mkw 0x100000001d400000 0x0200000003a80000 0x100000001ff00000 0x0200000003fe0000

def z375 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0x463fff03e0000000 0x08c7ffe07c000000

def z376 : W := mkw 0x97f4a0001d430000 0x52fe940003a86000 0x97f800001ff38004 0x12ff000003fe7000

def z377 : W := mkw 0x0280022009002100 0x0050004401200420 0x00800020018001c0 0x4010000400300038

def z378 : W := mkw 0xe7fca7b29402d821 0x3cff94f652805b04 0x063807001803f005 0x00c700e003007e00

def z379 : W := mkw 0x17e500001f4a0000 0x02fca00003e94000 0xd7ff00001fff8004 0x1affe00003fff000

def z380 : W := mkw 0x400214d940000000 0x2800429b28000000 0x000000dc00000000 0x0000001b80000000

def z381 : W := mkw 0x8034a00000000000 0x1006940000000000 0x403ff80000000000 0x0807ff0000000000

def z382 : W := mkw 0x0802584d60b406d8 0x01004b09ac1680db 0x28c0f8ffe1f00ffa 0xe5181f1ffc3e01ff

def z383 : W := mkw 0x100006b41d506d80 0x820000d683aa0db0 0x380007fc1ff07fc3 0xc70000ff83fe0ff8

def z384 : W := mkw 0x22988322a000b16a 0x045310645400162d 0xeeb8c723e00071fb 0x7dd718e47c000e3f

def z385 : W := mkw 0x2018c102a085906a 0x040318205410b20d 0x4038c003e00f803c 0x280718007c01f007

def z386 : W := mkw 0x452f07f7161affb1 0x88a5e0fee2c35ff6 0xff3f07ff1e0fffff 0xffe7e0ffe3c1ffff

def z387 : W := mkw 0x400204c100004a11 0x0800409820000942 0x000000c000000e00 0x80000018000001c0

def z388 : W := mkw 0xd5673cd9566a0000 0x7aace79b2acd4000 0x014738dc06700000 0x0028e71b80ce0000

def z389 : W := mkw 0x67bc87a29d03f923 0x0cf790f453a07f24 0x063807001803f005 0x00c700e003007e00

def z390 : W := mkw 0x452e05c31402d821 0x08a5c0b862805b04 0xe73f07c31803f005 0x1ce7e0f863007e00

def z391 : W := mkw 0x27d8c7b2a985b16a 0x04fb18f65530b62d 0xfff8c7fff98ff1ff 0x7fff18ffff31fe3f

def z392 : W := mkw 0xf7fefffbc9e50000 0x7effdfff793ca000 0xe7ffffffe1f00000 0x1cfffffffc3e0000

def z393 : W := mkw 0x0003004102080210 0x0000600820410042 0x010700c006000e00 0x8020e01800c001c0

def z394 : W := mkw 0x92d1e8001fef0000 0x525a3d0003fde000 0x10c0f8001fff8004 0x02181f0003fff000

def z395 : W := mkw 0x2018c102a085906a 0x040318205410b20d 0xf8b8c023e18f81fe 0x7f1718047c31f03f

def z396 : W := mkw 0x0803184d623806d8 0x01006309ac4700db 0x294738ffe6700ffa 0xe528e71ffcce01ff

def z397 : W := mkw 0x97f4e0001dc70000 0x52fe9c0003b8e000 0xd6b8c000198f8004 0x1ad718000331f000

def z398 : W := mkw 0x0000049400104c80 0x8000009280020990 0x000000dc00000e00 0x8000001b800001c0

def z399 : W := mkw 0x2018810280019022 0x0403102050003204 0x0038000000038004 0x0007000000007000

def z400 : W := mkw 0x47ef07f3160ada31 0x08fde0fe62c15b46 0xffff07ff1e0ffe3f 0xbfffe0ffe3c1ffc7

def z401 : W := mkw 0xe83ff94fe2bc06d8 0x3d07ff29fc5780db 0xf9fff8ffe7fc0ffa 0xff3fff1ffcff81ff

def z402 : W := mkw 0x0000000000000000 0x0000000000000000 0xd6380000180f8004 0x1ac700000301f000

def z403 : W := mkw 0x20000220a000214a 0x0400004414000429 0x00000020e00001c0 0x400000041c000038

def z404 : W := mkw 0x10010800166a0000 0x4200210002cd4000 0x0000000006700000 0x0000000000ce0000

def z405 : W := mkw 0x0500048000000000 0x00a0009000000000 0xa70007c000000000 0x14e000f800000000

def z406 : W := mkw 0xf7fca7b29d430000 0x7eff94f653a86000 0x0638070018038004 0x00c700e003007000

def z407 : W := mkw 0x6fbfdfefffbffffb 0x0df7fbfdfff7ffff 0xffffffffffffffff 0xffffffffffffffff

def z408 : W := mkw 0xf7ffffffdfff6d80 0xfefffffffbffedb0 0xffffffffffffffc7 0xdffffffffffffff8

def z409 : W := mkw 0x07b5c0001f8f0000 0x00f6b80003f1e000 0xd7bfc0001f8f8004 0x1af7f80003f1f000

def z410 : W := mkw 0x050805821400d820 0x00a100b042801b04 0xff3807c31e0ffe3f 0xbfe700f863c1ffc7

def z411 : W := mkw 0x552f05c71f5affb1 0x8aa5e0b8e3eb5ff6 0xff3f07c31fffffff 0xffe7e0f863ffffff

def z412 : W := mkw 0x154006b414506d80 0x82a800d6828a0db0 0x294007fc06707fc3 0xc52800ff80ce0ff8

def z413 : W := mkw 0x2290822080000000 0x0452104410000000 0x0080c020e0000000 0x001018041c000000

def z414 : W := mkw 0x92d0e80009e50000 0x525a1d00013ca000 0xd6f8f80019ff8004 0x1adf1f00033ff000

def z415 : W := mkw 0x37c807b6bd50fdea 0x86f900f6d7aa1fbd 0xbfc007fffff07ffb 0xf7f800fffffe0fff

def z416 : W := mkw 0x452d0582160ad821 0x08a5a0b042c15b04 0xd73f07001e0ff005 0x1ae7e0e003c1fe00

def z417 : W := mkw 0x4d2f5dcb76aeda79 0x09a5ebb96ed5db4f 0xff3fffc3fe0ffe3f 0xbfe7fff87fc1ffc7

def z418 : W := mkw 0x000000000901b122 0x0000000001203624 0x000000001803f005 0x0000000003007e00

def z419 : W := mkw 0x37d8c322bdc5b16a 0x06fb186457b8b62d 0xfff8c723fffff1ff 0x7fff18e47ffffe3f

def z420 : W := mkw 0xa2bdeb22abafb16a 0x5457bd645575f62d 0xfebfff23f98ff1ff 0x7fd7ffe47f31fe3f

def z421 : W := mkw 0x05250000160ada31 0x00a4a00002c15b46 0xdf3f00001e0ffe3f 0xbbe7e00003c1ffc7

def z422 : W := mkw 0x100040043dd5fdea 0x8200080087babfbd 0x180000001fffffff 0xe300000003ffffff

def z423 : W := mkw 0x67bf87e3960ada31 0x0cf7f0fc72c15b46 0xffbfc7e3fe0ffe3f 0xbff7f8fc7fc1ffc7

def z424 : W := mkw 0xc03fe94302af9231 0x5807fd286055f246 0x403ff803000f803c 0x2807ff006001f007

def z425 : W := mkw 0xe03ca10280000000 0x3c07942050000000 0x0038000000000000 0x0007000000000000

def z426 : W := mkw 0x1fc05ebc7df46dc8 0x83f80bd78fbe8db9 0xbfc0fffcfff07fc3 0xd7f81fff9ffe0ff8

def z427 : W := mkw 0x67bec7e3a985b16a 0x0cf7d8fc7530b62d 0xffbfc7e3f98ff1ff 0x7ff7f8fc7f31fe3f

def z428 : W := mkw 0xd7ffedc31fef0000 0x5afffdb863fde000 0xf7ffffc31fff8004 0x1efffff863fff000

def z429 : W := mkw 0x0000400000840000 0x0000080000108000 0xd080c000018c0000 0x1a10180000318000

def z430 : W := mkw 0x0803584d42bc0690 0x01006b09a85780d2 0xd1c7f8dc07fc0e00 0x9a38ff1b80ff81c0

def z431 : W := mkw 0x27bdc322bf8fb16a 0x04f7b86457f1f62d 0xffbfc723ff8ff1ff 0x7ff7f8e47ff1fe3f

def z432 : W := mkw 0x2298832289002100 0x0453106451200420 0xfeb8c723f98071c3 0x5fd718e47f300e38

def z433 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0x06c0073c19f071c1 0x40d800e7833e0e38

def z434 : W := mkw 0x97f5a0001f4b0000 0x52feb40003e96000 0xd73f00001e0f8004 0x1ae7e00003c1f000

def z435 : W := mkw 0x0000400009850000 0x000008000130a000 0x10000000198f8004 0x020000000331f000

def z436 : W := mkw 0x2008032280000000 0x0401006450000000 0x20000723e0000000 0x040000e47c000000

def z437 : W := mkw 0x0008010200009020 0x0001002040001204 0x280007030000703b 0x250000e060000e07

def z438 : W := mkw 0xb7f5ea20bfef214a 0x56febd4417fde429 0xd7fff820ffff81c4 0x5affff041ffff038

def z439 : W := mkw 0x0800480420b404c8 0x0100090084168099 0x0000000001f001c0 0x40000000003e0038

def z440 : W := mkw 0xf7fdefb29fef0000 0x7effbdf653fde000 0xd7ffff001fff8004 0x1affffe003fff000

def z441 : W := mkw 0x17d0c0001dc50000 0x02fa180003b8a000 0xd7f8c0001fff8004 0x1aff180003fff000

def z442 : W := mkw 0xe53eb5cbc0000000 0x3ca7d6b978000000 0xe73fffc3e0000000 0x1ce7fff87c000000

def z443 : W := mkw 0xe2dab7fbc0000000 0x3c5b56ff78000000 0x20c0ffffe0000000 0x04181ffffc000000

def z444 : W := mkw 0x229883228901b122 0x0453106451203624 0xfe380703180ff03f 0x3fc700e06301fe07

def z445 : W := mkw 0xf7fef7fffdd5fdea 0xbeffdeffffbabfbd 0xffffffffffffffff 0xffffffffffffffff

def z446 : W := mkw 0xf7feb7ffc9502580 0xbeffd6fff92a04b0 0xe7ffffffe1f001c0 0x5cfffffffc3e0038

def z447 : W := mkw 0x9035e8001fef0000 0x5206bd0003fde000 0x503ff8001fff8004 0x0a07ff0003fff000

def z448 : W := mkw 0x229bc363ab8db37a 0x0453786c7571b66f 0xffbfc7e3ff8fffff 0xfff7f8fc7ff1ffff

def z449 : W := mkw 0x97f5ec801fef4800 0x52febd9003fde900 0xffffffc01ffffe07 0x9ffffff803ffffc0

def z450 : W := mkw 0x000b014302089230 0x0001602860411246 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z451 : W := mkw 0xc026304940000000 0x3804c60928000000 0x0007380000000000 0x0000e70000000000

def z452 : W := mkw 0x62bfc363ab8fb37b 0x0c57f86c7571f66f 0xfebfc723f98ff1ff 0x7fd7f8e47f31fe3f

def z453 : W := mkw 0x1540049014404800 0x82a8009202880900 0x0000000000000000 0x0000000000000000

def z454 : W := mkw 0x0801580c62bc06d8 0x01002b018c5780db 0x18c0f83ce7fc0ffa 0xe3181f079cff81ff

def z455 : W := mkw 0xb7f5fa38dfef0000 0x76febf471bfde000 0xd7fff83cffff8004 0x1affff079ffff000

def z456 : W := mkw 0x0000100840000000 0x0000020108000000 0x00c0f83ce0000000 0x00181f079c000000

def z457 : W := mkw 0xc53fedc316afda31 0x58a7fdb862d5fb46 0xff3fffc31e0ffe3f 0xbfe7fff863c1ffc7

def z458 : W := mkw 0x0003104942080210 0x0000620928410042 0xf9c7f8ffe60c0e3a 0xbf38ff1ffcc181c7

def z459 : W := mkw 0x9564200014420000 0x52ac840002884000 0x0000000000000000 0x0000000000000000

def z460 : W := mkw 0x400a014300009231 0x0801402860001246 0x0000000300000038 0x2000000060000007

def z461 : W := mkw 0xa03de902a2af906a 0x5407bd205455f20d 0x403ff803e00f803c 0x2807ff007c01f007

def z462 : W := mkw 0x452e15cb40000000 0x08a5c2b968000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z463 : W := mkw 0x2290c220a985214a 0x045218441530a429 0xbe80c720f98071c3 0x57d018e41f300e38

def z464 : W := mkw 0xd5672cc1166a4a11 0x5aace59822cd4942 0x014738c006700e00 0x8028e71800ce01c0

def z465 : W := mkw 0x97f4a6b01d436900 0xd2fe94d603a86d20 0x063807001803f005 0x00c700e003007e00

def z466 : W := mkw 0x87f4e00009850000 0x10fe9c000130a000 0xd7fff800198f8004 0x1affff000331f000

def z467 : W := mkw 0x0000000000000000 0x0000000000000000 0xa1c000fc00000000 0x1438001f80000000

def z468 : W := mkw 0x452e05c314004800 0x08a5c0b862800900 0xff3f07c31e007e03 0x9fe7e0f863c00fc0

def z469 : W := mkw 0x0290800000000000 0x0052100000000000 0xc6b8c00000000000 0x18d7180000000000

def z470 : W := mkw 0xd7fca5821d43d821 0x5aff94b043a87b04 0x063807001803f005 0x00c700e003007e00

def z471 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0x380000ffe7fc0ffa 0xe700001ffcff81ff

def z472 : W := mkw 0x0002104940000000 0x0000420928000000 0x200000ffe0000000 0x0400001ffc000000

def z473 : W := mkw 0x400a07f70010ffb1 0x880140fee0021ff6 0x280007ff00007ffb 0xe50000ffe0000fff

def z474 : W := mkw 0x0290800009010000 0x0052100001202000 0x0638000018038004 0x00c7000003007000

def z475 : W := mkw 0x200807b6a010fdea 0x840100f6d4021fbd 0x280007ffe0007ffb 0xe50000fffc000fff

def z476 : W := mkw 0x1291c8001fef0000 0x4252390003fde000 0xd6b8c0001fff8004 0x1ad7180003fff000

def z477 : W := mkw 0x600a17fbc000da31 0x2c0142ff78001b46 0x280007ffe0007e3b 0xa50000fffc000fc7

def z478 : W := mkw 0xefffffffebbdb7fa 0x3dfffffffd77b6ff 0xffffffffffffffff 0xffffffffffffffff

def z479 : W := mkw 0x680a17ffe01006d8 0x2d0142fffc0200db 0x280007ffe0000ffa 0xe50000fffc0001ff

def z480 : W := mkw 0x0a835a6d6bbc27d8 0x01506b4dad7784fb 0xffc7fffffffc7ffb 0xfff8ffffffff8fff

def z481 : W := mkw 0x0008010200009020 0x0001002040001204 0x40380003000f803c 0x280700006001f007

def z482 : W := mkw 0xa2d8b33ac0000000 0x345b166758000000 0xe6f8ff3fe0000000 0x1cdf1fe7fc000000

def z483 : W := mkw 0x17c006b01d400000 0x02f800d603a80000 0xb7c007fc1ff00000 0x16f800ff83fe0000

def z484 : W := mkw 0xc56e35db40000000 0x38adc6bb68000000 0xe77f3fdf00000000 0x1cefe7fbe0000000

def z485 : W := mkw 0x97e52eb41f7a6d80 0xd2fca5d683ef4db0 0xbfc73ffc1ff07fc3 0xd7f8e7ff83fe0ff8

def z486 : W := mkw 0x000000001402d821 0x0000000002805b04 0x000000001803f005 0x0000000003007e00

def z487 : W := mkw 0xb2d0b23cc9502580 0xb65a1647992a04b0 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z488 : W := mkw 0x0280022000000000 0x0050004400000000 0xa680072000000000 0x14d000e400000000

def z489 : W := mkw 0x05010480160ada31 0x00a0209002c15b46 0xbf0007c01e0ffe3f 0xb7e000f803c1ffc7

def z490 : W := mkw 0x0803584d76bedef9 0x01006b09aed7dbdf 0xf9c7f8ffffffffff 0xff38ff1fffffffff

def z491 : W := mkw 0x9040280000600000 0x52080500000c0000 0x0040380000700000 0x00080700000e0000

def z492 : W := mkw 0x17e506b41f5a6d80 0x82fca0d683eb4db0 0xffff07fc1fffffc7 0xdfffe0ff83fffff8

def z493 : W := mkw 0xe03fb14bc20a9231 0x3c07f62978415246 0x403ff803e00f803c 0x2807ff007c01f007

def z494 : W := mkw 0x92d1e8000bed0000 0x525a3d00017da000 0xd1c7f80007fc0000 0x1a38ff0000ff8000

def z495 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0xd9c7f80007fc0ffa 0xfb38ff0000ff81ff

def z496 : W := mkw 0x0000000000000000 0x0000000000000000 0xc1c7f80000000000 0x1838ff0000000000

def z497 : W := mkw 0x07c006b400100480 0x00f800d680020090 0xbfc007fc07f00fc2 0xd7f800ff80fe01f8

def z498 : W := mkw 0x000140003f8ffb7b 0x0000280007f1ff6f 0x180000001f8fffff 0xe300000003f1ffff

def z499 : W := mkw 0x2a9ad36fe995b7fa 0x05535a6dfd32b6ff 0xfeb8c7fff98fffff 0xffd718ffff31ffff

def z500 : W := mkw 0x4d2f4dc736bedef9 0x09a5e9b8e6d7dbdf 0xff3f07c31fffffff 0xffe7e0f863ffffff

def z501 : W := mkw 0x629ac7e3a985fb7b 0x0c5358fc7530bf6f 0xfeb8c7e3f98fffff 0xffd718fc7f31ffff

def z502 : W := mkw 0x0524000014020000 0x00a4800002804000 0x0638000018038004 0x00c7000003007000

def z503 : W := mkw 0x0000000400106d80 0x8000000080020db0 0x0800000000007fc3 0xc100000000000ff8

def z504 : W := mkw 0xe7ffb7fbc2080210 0x3cfff6ff78410042 0xffffffffe60c0e3a 0xbffffffffcc181c7

def z505 : W := mkw 0x1ac35a7d6bfc27d8 0x83586b4fad7f84fb 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z506 : W := mkw 0x97f5e8003fefb16a 0x52febd0007fdf62d 0xdffff8001ffff1ff 0x7bffff0003fffe3f

def z507 : W := mkw 0xc56734d9560a4a11 0x38ace69b2ac14942 0x014738dc06000e00 0x8028e71b80c001c0

def z508 : W := mkw 0x0803484522bc06d8 0x01006908a45780db 0xf90700c307fc0ffa 0xff20e01860ff81ff

def z509 : W := mkw 0x0002004100000000 0x0000400820000000 0xe10700c300000000 0x1c20e01860000000

def z510 : W := mkw 0xf7feb7ffd4504c80 0xbeffd6fffa8a0990 0xe7ffffffe6700e00 0x9cfffffffcce01c0

def z511 : W := mkw 0x57ec07b21d42f921 0x8afd80f643a85f24 0x063807001803f005 0x00c700e003007e00

def z512 : W := mkw 0x0290c00009850000 0x005218000130a000 0x0080c00001800000 0x0010180000300000

def z513 : W := mkw 0x3299cb22bfefb16a 0x4653396457fdf62d 0xfeb8c723fffff1ff 0x7fd718e47ffffe3f

def z514 : W := mkw 0x0540049000000000 0x00a8009200000000 0x014000dc00000000 0x0028001b80000000

def z515 : W := mkw 0xb7d0b6bcdd506d80 0xb6fa16d79baa0db0 0xbfc0fffcfff07fc3 0xd7f81fff9ffe0ff8

def z516 : W := mkw 0x2298c326a995b5ea 0x04531864d532b6bd 0xfff8c7ffffffffff 0xffff18ffffffffff

def z517 : W := mkw 0xdffffdcf7fffdef9 0x5bffffb9effffbdf 0xffffffffffffffff 0xffffffffffffffff

def z518 : W := mkw 0x0803584962ac0258 0x01006b092c55804b 0xd1c7f803e7fc0038 0x3a38ff007cff8007

def z519 : W := mkw 0x1803584d7ffc6fd8 0x83006b09afff8dfb 0xf9c7f8fffffc7ffb 0xff38ff1fffff8fff

def z520 : W := mkw 0xe53fb5cbd60ada31 0x3ca7f6b97ac15b46 0xff3fffc3fe0ffe3f 0xbfe7fff87fc1ffc7

def z521 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0x4638c703f80ff03d 0x28c718e07f01fe07

def z522 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0x463f0703180ff03d 0x28c7e0e06301fe07

def z523 : W := mkw 0x0802504d609406d8 0x01004a09ac1280db 0xf880c0ffe18c0ffa 0xff10181ffc3181ff

def z524 : W := mkw 0x000000000000da31 0x0000000000001b46 0x0800000000007e3b 0xa100000000000fc7

def z525 : W := mkw 0x07c006b014004800 0x00f800d602800900 0xbfc007fc1e007e03 0x97f800ff83c00fc0

def z526 : W := mkw 0x07c006b000000000 0x00f800d600000000 0x0600070000000000 0x00c000e000000000

def z527 : W := mkw 0x82b5e8000baf0000 0x5056bd000175e000 0xd6bff800198f8004 0x1ad7ff000331f000

def z528 : W := mkw 0x452f0143160a9231 0x08a5e02862c15246 0xd73f00031e0f803c 0x3ae7e00063c1f007

def z529 : W := mkw 0x5fef5fff7ffefff9 0x8bfdebffefffdfff 0xffffffffffffffff 0xffffffffffffffff

def z530 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0x077f3fdc00000000 0x00efe7fb80000000

def z531 : W := mkw 0xe2beb36bc0000000 0x3c57d66d78000000 0xe6bfff23e0000000 0x1cd7ffe47c000000

def z532 : W := mkw 0x100148041fff6d80 0xc200290083ffedb0 0x180000001fffffc7 0xc300000003fffff8

def z533 : W := mkw 0xa7fca32280000000 0x14ff946450000000 0xe7ffff23e0000000 0x1cffffe47c000000

def z534 : W := mkw 0x1fc216fd7d506fd8 0x83f842dfafaa0dfb 0xbfc007fffff07ffb 0xf7f800fffffe0fff

def z535 : W := mkw 0x00010000160a4a11 0x0000200002c14942 0x0000000006000e00 0x8000000000c001c0

def z536 : W := mkw 0x8564200000000000 0x10ac840000000000 0x0147380000000000 0x0028e70000000000

def z537 : W := mkw 0xefffbfffc2380690 0x3dfff7fff84700d2 0xe7ffffffe6700e00 0x9cfffffffcce01c0

def z538 : W := mkw 0x17c006b01d406900 0x82f800d603a80d20 0x97c007001ff07001 0x12f800e003fe0e00

def z539 : W := mkw 0x0000000000000000 0x0000000000000000 0xbe00070018007003 0x17c000e003000e00

def z540 : W := mkw 0x0000000400100480 0x0000000080020090 0x1800000007f00fc2 0xc300000000fe01f8

def z541 : W := mkw 0x0801480022ac0258 0x010029000455804b 0x00000000000c0038 0x2000000000018007

def z542 : W := mkw 0x0800580c60b404c8 0x01000b018c168099 0xb9c0f8fce7f00fc2 0xd7381f1f9cfe01f8

def z543 : W := mkw 0x0280022009002100 0x0050004401200420 0x0600070018007001 0x00c000e003000e00

def z544 : W := mkw 0x97f5eeb01fef6900 0xd2febdd603fded20 0xd7ffff001ffff005 0x1affffe003fffe00

def z545 : W := mkw 0x229883228901b122 0x0453106451203624 0xe6b8c723f803f005 0x1cd718e47f007e00

def z546 : W := mkw 0x100000041d506d80 0x8200000083aa0db0 0xb9c000fc1ff07fc3 0xd738001f83fe0ff8

def z547 : W := mkw 0xe7feb7ffc0100480 0x3cffd6fff8020090 0xffffffffe7f00fc2 0xdffffffffcfe01f8

def z548 : W := mkw 0x00010000020a9231 0x0000200000415246 0x00000000000f803c 0x200000000001f007

def z549 : W := mkw 0x12c0023409502580 0x82580046812a04b0 0xb9c000fc07f00fc2 0xd738001f80fe01f8

def z550 : W := mkw 0x2798c7a2bd85f96a 0x04f318f457b0bf2d 0xffb8c7e3ff8fffff 0xfff718fc7ff1ffff

def z551 : W := mkw 0xe2feb37bc0000000 0x3c5fd66f78000000 0x40fff83fe0000000 0x081fff07fc000000

def z552 : W := mkw 0x08035efd62bc6fd8 0x81006bdfac578dfb 0xf9c7ffffe7fc7ffb 0xff38fffffcff8fff

def z553 : W := mkw 0x17d0c6b41dd56d80 0x82fa18d683baadb0 0xfff8c7fc1fffffc7 0xdfff18ff83fffff8

def z554 : W := mkw 0x97f4e8001de70000 0x52fe9d0003bce000 0x06f8f80019f38004 0x00df1f00033e7000

def z555 : W := mkw 0x600a07e3a000fb7b 0x0c0140fc74001f6f 0x280007e3e0007ffb 0xe50000fc7c000fff

def z556 : W := mkw 0x2290c220a985b16a 0x045218441530b62d 0x1880c020f98ff1ff 0x631018041f31fe3f

def z557 : W := mkw 0x552f4dc31fefda31 0x4aa5e9b863fdfb46 0xff3f07c31ffffe3f 0xbfe7e0f863ffffc7

def z558 : W := mkw 0x0000000020000048 0x0000000004000009 0x28000023e00001fa 0x650000047c00003f

def z559 : W := mkw 0x27d887b280000000 0x04fb10f650000000 0xe7f8c7ffe0000000 0x1cff18fffc000000

def z560 : W := mkw 0x2a99cb26abbdb7fa 0x05533964d577b6ff 0xfeb8c723ffffffff 0xffd718e47fffffff

def z561 : W := mkw 0x47bfc5c31f8fda31 0x08f7f8b863f1fb46 0xffbfc7c31f8ffe3f 0xbff7f8f863f1ffc7

def z562 : W := mkw 0x402e014300000000 0x0805c02860000000 0x403f000300000000 0x0807e00060000000

def z563 : W := mkw 0x0002504960840048 0x00004a092c108009 0xf9c7f8ffe18c01fa 0x7f38ff1ffc31803f

def z564 : W := mkw 0x152548001fef0000 0x42a4a90003fde000 0xd73f00001fff8004 0x1ae7e00003fff000

def z565 : W := mkw 0x0800100c601004c8 0x010002018c020099 0x0000003ce00001c0 0x400000079c000038

def z566 : W := mkw 0x028006b409106d80 0x805000d681220db0 0xbe8007fc19807fc3 0xd7d000ff83300ff8

def z567 : W := mkw 0xe7fea7f380000000 0x3cffd4fe70000000 0xe73f07c300000000 0x1ce7e0f860000000

def z568 : W := mkw 0x1540000014400000 0x02a8000002880000 0x0140000006700000 0x0028000000ce0000

def z569 : W := mkw 0x2298c322a985214a 0x045318645530a429 0xe6b8c723e18001c0 0x5cd718e47c300038

def z570 : W := mkw 0xe7ffa7f3960ada31 0x3cfff4fe72c15b46 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z571 : W := mkw 0xe2bef36be985b16a 0x3c57de6d7d30b62d 0xfebfff23f98ff1ff 0x7fd7ffe47f31fe3f

def z572 : W := mkw 0xa7fce322a985b16a 0x14ff9c645530b62d 0xffffff23f98ff1ff 0x7fffffe47f31fe3f

def z573 : W := mkw 0x20084322a985b16a 0x040108645530b62d 0x38000723f98ff1ff 0x670000e47f31fe3f

def z574 : W := mkw 0x629a97fbc0000000 0x2c5352ff78000000 0xe6b8c7ffe0000000 0x1cd718fffc000000

def z575 : W := mkw 0x1000000409502580 0x82000000812a04b0 0x0000000001f001c0 0x40000000003e0038

def z576 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0x40c7f83fe1fc01f8 0x6818ff07fc3f803f

def z577 : W := mkw 0x02c0023000000000 0x0058004600000000 0x00c0003c00000000 0x0018000780000000

def z578 : W := mkw 0x000040002985214a 0x000008000530a429 0x00000000018001c0 0x4000000000300038

def z579 : W := mkw 0x17c000041d506d80 0x82f8000083aa0db0 0x9fc000001ff07fc3 0xd3f8000003fe0ff8

def z580 : W := mkw 0x80252800022a0000 0x5004a50000454000 0x0007380000000000 0x0000e70000000000

def z581 : W := mkw 0xb7fdeb229fefb122 0x56ffbd6453fdf624 0xd7ffff001ffff005 0x1affffe003fffe00

def z582 : W := mkw 0x452604c100000000 0x08a4c09820000000 0x010700c000000000 0x0020e01800000000

def z583 : W := mkw 0x17c148001fef0000 0x42f8290003fde000 0x97c000001fff8004 0x12f8000003fff000

def z584 : W := mkw 0x97f5ea341fff2580 0xd2febd4683ffe4b0 0xd7fff83c1fff81c4 0x5affff0783fff038

def z585 : W := mkw 0x0290c0002985b16a 0x005218000530b62d 0xdeb8c000198ff1ff 0x7bd718000331fe3f

def z586 : W := mkw 0x37d887b29d41f922 0x86fb10f653a83f24 0x063807001803f005 0x00c700e003007e00

def z587 : W := mkw 0x281bd94fe2bd96fa 0x05037b29fc57b2df 0xf9fff8ffe7ff8ffe 0xff3fff1ffcfff1ff

def z588 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0xb9c000fc07fc0ffa 0xf738001f80ff81ff

def z589 : W := mkw 0xe7feb7fbe000b16a 0x3cffd6ff7c00162d 0xefffffffe00071fb 0x7dfffffffc000e3f

def z590 : W := mkw 0x956568001fef0000 0x52acad0003fde000 0x114738001fff8004 0x0228e70003fff000

def z591 : W := mkw 0xc564249000000000 0x38ac849200000000 0x0000000000000000 0x0000000000000000

def z592 : W := mkw 0x8837f84962af0258 0x5106ff092c55e04b 0x403ff803e00f803c 0x2807ff007c01f007

def z593 : W := mkw 0x1000480009e50000 0x42000900013ca000 0x0000000001f00000 0x00000000003e0000

def z594 : W := mkw 0x100100041f5affb1 0x8200200083eb5ff6 0x180000001fffffff 0xe300000003ffffff

def z595 : W := mkw 0xa7d0b6b8c0000000 0x34fa16d718000000 0xa7c0fffce0000000 0x14f81fff9c000000

def z596 : W := mkw 0x17c807b61d50fda0 0x82f900f6c3aa1fb4 0xfff807ff1fffffff 0xffff00ffe3ffffff

def z597 : W := mkw 0x0800580c60b404c8 0x01000b018c168099 0xf8c0f83fe1fc01fa 0x7f181f07fc3f803f

def z598 : W := mkw 0x92d0a00009410000 0x525a140001282000 0x0000000000000000 0x0000000000000000

def z599 : W := mkw 0x1040001400500480 0x82080002800a0090 0x0040001c00700000 0x00080003800e0000

def z600 : W := mkw 0x452f05c3020a9231 0x08a5e0b860415246 0xe73f07c3000f803c 0x3ce7e0f86001f007

def z601 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0x1e380700198ff1ff 0x63c700e00331fe3f

def z602 : W := mkw 0x0500048014004800 0x00a0009002800900 0x010000c006000e00 0x8020001800c001c0

def z603 : W := mkw 0xe7ffb7fbd60a0000 0x3cfff6ff7ac14000 0xf7fffffffe0f8004 0x1effffffffc1f000

def z604 : W := mkw 0x1d435cdd76fc4ed8 0x83a86b9baedf89db 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z605 : W := mkw 0x8535e80016af0000 0x50a6bd0002d5e000 0xd73ff8001e0f8004 0x1ae7ff0003c1f000

def z606 : W := mkw 0x0290c22009852100 0x005218440130a420 0xfeb8c720198ff1c7 0x5fd718e40331fe38

def z607 : W := mkw 0x028042202985b16a 0x005008440530b62d 0xbe800720198ff1ff 0x77d000e40331fe3f

def z608 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0x01c000fc07f00fc0 0xc038001f80fe01f8

def z609 : W := mkw 0xe03ef14be085906a 0x3c07de297c10b20d 0x403ff803e00f803c 0x2807ff007c01f007

def z610 : W := mkw 0xd7f7fcd95fef0000 0x7afeff9b2bfde000 0xd7fff8dc1fff8004 0x1affff1b83fff000

def z611 : W := mkw 0x0802104d601006d8 0x01004209ac0200db 0xe9c7f8ffe0000ffa 0xfd38ff1ffc0001ff

def z612 : W := mkw 0x2298c3228985b122 0x045318645130b624 0xd6b8c700198ff005 0x1ad718e00331fe00

def z613 : W := mkw 0x00030041160ada31 0x0000600822c15b46 0xf90700c31e0ffe3f 0xbf20e01863c1ffc7

def z614 : W := mkw 0x0001480002af0000 0x400029000055e000 0x00000000000f8004 0x000000000001f000

def z615 : W := mkw 0x452704c1160a4a11 0x08a4e09822c14942 0xd73f00c01e0f8e04 0x9ae7e01803c1f1c0

def z616 : W := mkw 0x1d431cdd56784e90 0x83a8639baacf09d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z617 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0x073f07c01e03fe05 0x80e7e0f803c07fc0

def z618 : W := mkw 0x0001000002080000 0x0000200000410000 0xd1070000060c0000 0x1a20e00000c18000

def z619 : W := mkw 0x17c106b41f5affb1 0x82f820d683eb5ff6 0xbfc007fc1fffffff 0xf7f800ff83ffffff

def z620 : W := mkw 0x1ac05a3c69f425c8 0x83580b478d3e84b9 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z621 : W := mkw 0x1fc14eb43ffc6fd8 0x83f829d687ff8dfb 0xbfc007fc1ffc7ffb 0xf7f800ff83ff8fff

def z622 : W := mkw 0xf7fff94bdfef0000 0x7effff297bfde000 0xd7fff803ffff8004 0x1affff007ffff000

def z623 : W := mkw 0x154004941d506d80 0x82a8009283aa0db0 0x194000dc1ff07fc3 0xc328001b83fe0ff8

def z624 : W := mkw 0x100148001fefda31 0x4200290003fdfb46 0x180000001ffffe3f 0xa300000003ffffc7

def z625 : W := mkw 0x4d2f15cf761adef9 0x09a5e2b9eec35bdf 0xff3f07fffe0fffff 0xffe7e0ffffc1ffff

def z626 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0x01c7f80007f00000 0x0038ff0000fe0000

def z627 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0x463ff800180f8004 0x08c7ff000301f000

def z628 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0x4147f8dfe67c0e38 0xa828ff1bfccf81c7

def z629 : W := mkw 0x05270041160a0210 0x00a4e00822c14042 0xff3f00c31e0f8e3e 0xbfe7e01863c1f1c7

def z630 : W := mkw 0x17c046b43dd5fdea 0x82f808d687babfbd 0xbfc007fc1fffffff 0xf7f800ff83ffffff

def z631 : W := mkw 0xd56634dd54504c80 0xbaacc69baa8a0990 0x014738dc06700e00 0x8028e71b80ce01c0

def z632 : W := mkw 0x0280000009000000 0x0050000001200000 0x9680000019800000 0x12d0000003300000

def z633 : W := mkw 0x2298c102a985906a 0x045318205530b20d 0xd6b8c003f98f803c 0x3ad718007f31f007

def z634 : W := mkw 0x12c006b409506d80 0x825800d6812a0db0 0x28c007fc01f07fc3 0xc51800ff803e0ff8

def z635 : W := mkw 0x000006b000000000 0x000000d600000000 0x200007fc00000000 0x040000ff80000000

def z636 : W := mkw 0x97f5e8041fff6d80 0xd2febd0083ffedb0 0xdffff8001fffffc7 0xdbffff0003fffff8

def z637 : W := mkw 0x452f05c7161adeb1 0x08a5e0b8e2c35bd6 0xffff07ff1fffffff 0xffffe0ffe3ffffff

def z638 : W := mkw 0xcd677cdd62bc06d8 0x39acef9bac5780db 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z639 : W := mkw 0x87f5e80002ac0000 0x10febd0000558000 0xd7fff80007fc0000 0x1affff0000ff8000

def z640 : W := mkw 0x028803220900b120 0x0051006441201624 0xfeb80723198ff1ff 0x7fd700e46331fe3f

def z641 : W := mkw 0xf7ffefe3bfeffb7b 0x5efffdfc77fdff6f 0xffffffe3ffffffff 0xfffffffc7fffffff

def z642 : W := mkw 0x97f4a0001d400000 0x12fe940003a80000 0xd7fff8001ff00000 0x1affff0003fe0000

def z643 : W := mkw 0x600a17ffc0106d80 0xac0142fff8020db0 0x280007ffe0007fc3 0xc50000fffc000ff8

def z644 : W := mkw 0x0001480402bc0480 0x0000290080578090 0xf9c7f8fc07fc0fc2 0xdf38ff1f80ff81f8

def z645 : W := mkw 0xf7fca7b29d406900 0xbeff94f653a80d20 0x0638070018007001 0x00c700e003000e00

def z646 : W := mkw 0x2298c322a085906a 0x045318645410b20d 0xe6b8c723e00f803c 0x3cd718e47c01f007

def z647 : W := mkw 0x9d67784d76fe06d8 0x53acef09aedfc0db 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z648 : W := mkw 0x97f4e80009e50000 0x52fe9d00013ca000 0xc7fff80001f00000 0x18ffff00003e0000

def z649 : W := mkw 0xeffeb7ffe01006d8 0x3dffd6fffc0200db 0xefffffffe0000ffa 0xfdfffffffc0001ff

def z650 : W := mkw 0x0803584962ac0258 0x01006b092c55804b 0xf887f823e18c01fa 0x7f10ff047c31803f

def z651 : W := mkw 0x402f0143020a9231 0x0805e02860415246 0xfe3f0703180ff03f 0x3fc7e0e06301fe07

def z652 : W := mkw 0x57ec07b61d52fda1 0x8afd80f6c3aa5fb4 0xbff807fc1ff3ffc7 0xd7ff00ff83fe7ff8

def z653 : W := mkw 0x150004841d506d80 0x82a0009083aa0db0 0xbf0007c01ff07fc3 0xd7e000f803fe0ff8

def z654 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0x40b8c023e18f81fc 0x681718047c31f03f

def z655 : W := mkw 0xf7fffffbffefb16a 0x7effffff7ffdf62d 0xfffffffffffff1ff 0x7ffffffffffffe3f

def z656 : W := mkw 0x97d0eeb41df56d80 0xd2fa1dd683beadb0 0xbfc0fffc1ff07fc3 0xd7f81fff83fe0ff8

def z657 : W := mkw 0x480b5dcf62bcdef9 0x09016bb9ec579bdf 0xf9c7ffffe7fc7ffb 0xff38fffffcff8fff

def z658 : W := mkw 0xe7fca7b280000000 0x3cff94f650000000 0xe6b8c723e0000000 0x1cd718e47c000000

def z659 : W := mkw 0x556704d5165a4e91 0x8aace09aa2cb49d2 0x014700dc06700e00 0x8028e01b80ce01c0

def z660 : W := mkw 0x22880322a900b16a 0x045100645520162d 0xbe800723f98071fb 0x77d000e47f300e3f

def z661 : W := mkw 0x17c006b414504c80 0x82f800d6828a0990 0xa7c007fc06700e00 0x94f800ff80ce01c0

def z662 : W := mkw 0x2290c220a985214a 0x045218441530a429 0xd6b8c020f98f81c4 0x5ad718041f31f038

def z663 : W := mkw 0x0003584942ac0000 0x00006b0928558000 0xf1c7f8ffe7fc0000 0x1e38ff1ffcff8000

def z664 : W := mkw 0xc7fea5c300000000 0x18ffd4b860000000 0xe7ffffc300000000 0x1cfffff860000000

def z665 : W := mkw 0x452f05c302080210 0x08a5e0b860410042 0xff3f07c3060c0e3a 0xbfe7e0f860c181c7

def z666 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0x01c7f8fce7f00fc0 0xc038ff1f9cfe01f8

def z667 : W := mkw 0xe7fff7fbff8ffb7b 0x3cfffeff7ff1ff6f 0xffffffffff8fffff 0xfffffffffff1ffff

def z668 : W := mkw 0x2298832280009020 0x0453106450001204 0xfeb8c723f80ff03f 0x3fd718e47f01fe07

def z669 : W := mkw 0x0001480002ac0000 0x0000290000558000 0x4007f800000c0000 0x0800ff0000018000

def z670 : W := mkw 0x17c000041d500480 0x02f8000083aa0090 0xbfc000fc1ff00fc2 0xd7f8001f83fe01f8

def z671 : W := mkw 0x1540049414504c80 0x82a80092828a0990 0xbf4007dc1e707e03 0x97e800fb83ce0fc0

def z672 : W := mkw 0xd7f7ecc11fef4a11 0x5afefd9823fde942 0xd7fff8c01fff8e04 0x9affff1803fff1c0

def z673 : W := mkw 0x17c006b409502580 0x82f800d6812a04b0 0xa7c007fc01f001c0 0x54f800ff803e0038

def z674 : W := mkw 0x97e528001f6a0000 0x52fca50003ed4000 0x97c738001ff00000 0x12f8e70003fe0000

def z675 : W := mkw 0x100000001d406900 0x8200000003a80d20 0x0000000018007001 0x0000000003000e00

def z676 : W := mkw 0x17c006b01d406900 0x82f800d603a80d20 0xbe800720198071c3 0x57d000e403300e38

def z677 : W := mkw 0x37d887b69d51fda2 0x86fb10f6d3aa3fb4 0xbff807fc1ff3ffc7 0xd7ff00ff83fe7ff8

def z678 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0x074007dc1e707e01 0x80e800fb83ce0fc0

def z679 : W := mkw 0x67bf87e39f0bfb33 0x0cf7f0fc73e17f66 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z680 : W := mkw 0x0d035ccd76bc4ed8 0x01a06b99aed789db 0xffc7fffffffc7ffb 0xfff8ffffffff8fff

def z681 : W := mkw 0x05250480160a4800 0x00a4a09002c14900 0xff3f07c01e0ffe07 0x9fe7e0f803c1ffc0

def z682 : W := mkw 0x080b594f62bc96f8 0x01016b29ec5792df 0xffffffffffffffff 0xffffffffffffffff

def z683 : W := mkw 0x0803104d621806d8 0x01006209ac4300db 0xf90700ffe60c0ffa 0xff20e01ffcc181ff

def z684 : W := mkw 0x12c0023009402100 0x8258004601280420 0x0000000000000000 0x0000000000000000

def z685 : W := mkw 0x0008010200009020 0x0001002040001204 0x063807001803f005 0x00c700e003007e00

def z686 : W := mkw 0x0803584962ac0258 0x01006b092c55804b 0xf907f8c3e60c0e3a 0xbf20ff187cc181c7

def z687 : W := mkw 0x452c058200000000 0x08a580b040000000 0x0638070000000000 0x00c700e000000000

def z688 : W := mkw 0x0fc35efd62bc06d8 0x01f86bdfac5780db 0xffc7ffffe7fc0ffa 0xfff8fffffcff81ff

def z689 : W := mkw 0x17c14eb41fff6d80 0xc2f829d683ffedb0 0xbfc007fc1fffffc7 0xd7f800ff83fffff8

def z690 : W := mkw 0x05250000160a0000 0x00a4a00002c14000 0x0107000006000000 0x0020e00000c00000

def z691 : W := mkw 0x92d0ea3409f52580 0xd25a1d46813ea4b0 0x00c0f83c01f001c0 0x40181f07803e0038

def z692 : W := mkw 0x2298c32289850000 0x045318645130a000 0xf6b8c723f98f8004 0x1ed718e47f31f000

def z693 : W := mkw 0x229883228901b122 0x0453106451203624 0xbeb807201983f1c7 0x57d700e403307e38

def z694 : W := mkw 0x4d275ccd76be4ed9 0x09a4eb99aed7c9db 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z695 : W := mkw 0x2298c322a0840048 0x0453186454108009 0xfeb8c723e18c01fa 0x7fd718e47c31803f

def z696 : W := mkw 0xe7fffffbc2ac0000 0x3cffffff78558000 0xf7ffffffe7fc0000 0x1efffffffcff8000

def z697 : W := mkw 0x2298832280000000 0x0453106450000000 0x0638070000000000 0x00c700e000000000

def z698 : W := mkw 0x0002004100000210 0x0000400820000042 0x280000c300000e3a 0xa5000018600001c7

def z699 : W := mkw 0xe7fce7b2a985b16a 0x3cff9cf65530b62d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z700 : W := mkw 0x47af07e31f0afb31 0x08f5e0fc63e15f66 0xffbf07e31f8fffff 0xfff7e0fc63f1ffff

def z701 : W := mkw 0xf7ffbffbd66a0000 0x7efff7ff7acd4000 0xe7ffffffe6700000 0x1cfffffffcce0000

def z702 : W := mkw 0x0803184d42380690 0x01006309a84700d2 0xe1c7f8ffe6700e00 0x9c38ff1ffcce01c0

def z703 : W := mkw 0x452f45c3368eda79 0x08a5e8b866d1db4f 0xffbfc7e3ff8fffff 0xfff7f8fc7ff1ffff

def z704 : W := mkw 0xffffffffffff06d8 0x7fffffffffffe0db 0xffffffffffff8ffe 0xfffffffffffff1ff

def z705 : W := mkw 0x000000002000b16a 0x000000000400162d 0x08000000000071fb 0x6100000000000e3f

def z706 : W := mkw 0x452f05c3160a4a11 0x08a5e0b862c14942 0xe73f07c306000e00 0x9ce7e0f860c001c0

def z707 : W := mkw 0x3ad0da3ce9f525ca 0x875a1b479d3ea4b9 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z708 : W := mkw 0x97f5ec901fef4800 0xd2febd9203fde900 0xd7fff8001fff8004 0x1affff0003fff000

def z709 : W := mkw 0x052d0582160ad820 0x00a5a0b042c15b04 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z710 : W := mkw 0x97f5e8003fef0048 0x52febd0007fde009 0xdffff8001fff81fe 0x7bffff0003fff03f

def z711 : W := mkw 0xe7feb7fbc0002100 0x3cffd6ff78000420 0xefffffffe00071c3 0x5dfffffffc000e38

def z712 : W := mkw 0x3558c596b4d5dcea 0x86ab18b2d69abb9d 0x4178c0dfe67f8e3c 0xa82f181bfccff1c7

def z713 : W := mkw 0xe2feb7fbc0000000 0x3c5fd6ff78000000 0x60ffffffe0000000 0x0c1ffffffc000000

def z714 : W := mkw 0x0002104940000000 0x0000420928000000 0xf9c7f8ffe6000e02 0x9f38ff1ffcc001c0

def z715 : W := mkw 0x600a17ffc010ffb1 0xac0142fff8021ff6 0x280007ffe0007ffb 0xe50000fffc000fff

def z716 : W := mkw 0x97e426b41d506d80 0x92fc84d683aa0db0 0xbfc73ffc1ff07fc3 0xd7f8e7ff83fe0ff8

def z717 : W := mkw 0xd2daedc309e5da31 0x5a5b5db8613cbb46 0x28c0ffc301f07e3b 0xa5181ff8603e0fc7

def z718 : W := mkw 0x20084322a084b16a 0x040108645410962d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z719 : W := mkw 0x12c006b409506d80 0x825800d6812a0db0 0xb9c007fc07f07fc3 0xd73800ff80fe0ff8

def z720 : W := mkw 0x0008010220009068 0x000100204400120d 0xfe380723f80ff1ff 0x7fc700e47f01fe3f

def z721 : W := mkw 0x0002104940000000 0x0000420928000000 0x4147f8dfe0000000 0x0828ff1bfc000000

def z722 : W := mkw 0xb56d2b22b66ab16a 0x56ada56456cd562d 0x29473f23e67071fb 0x6528e7e47cce0e3f

def z723 : W := mkw 0x180148043fff04c8 0x4300290087ffe099 0x100000001fff81c4 0x4200000003fff038

def z724 : W := mkw 0xa7f6b279c0000000 0x34fed64f38000000 0xe7fff8ffe0000000 0x1cffff1ffc000000

def z725 : W := mkw 0x8042305940000000 0x3008460b28000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z726 : W := mkw 0x452c05821402d821 0x08a580b042805b04 0xff3807c31e0ffe3f 0xbfe700f863c1ffc7

def z727 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0xffffffffe00c003a 0x3ffffffffc018007

def z728 : W := mkw 0x0002504d609404c8 0x00004a09ac128099 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z729 : W := mkw 0xe2feb37bc0000000 0x3c5fd66f78000000 0xe6ffff3fe0000000 0x1cdfffe7fc000000

def z730 : W := mkw 0x8035eeb402bf6d80 0xd006bdd68057edb0 0x683ffffc000fffc7 0xcd07ffff8001fff8

def z731 : W := mkw 0xe7feb7fbd4004800 0x3cffd6ff7a800900 0xe7ffffffe6000e00 0x9cfffffffcc001c0

def z732 : W := mkw 0x154006b414506d80 0x82a800d6828a0db0 0xb9c007fc07f07fc3 0xd73800ff80fe0ff8

def z733 : W := mkw 0x1801480436fe06d8 0x4300290086dfc0db 0x1800000007fc0ffa 0xe300000000ff81ff

def z734 : W := mkw 0xc56674d96985b16a 0x38acce9b2d30b62d 0x194738dc198ff1ff 0x6328e71b8331fe3f

def z735 : W := mkw 0x92f5e8001fef0000 0x525ebd0003fde000 0x50fff8001fff8004 0x0a1fff0003fff000

def z736 : W := mkw 0x17c216f95d406900 0x82f842df2ba80d20 0xe7c7fffff8007001 0x1cf8ffffff000e00

def z737 : W := mkw 0x92d1e8000bed0000 0x525a3d00017da000 0xd7fff8001fff8004 0x1affff0003fff000

def z738 : W := mkw 0x0298c10229859068 0x005318204530b20d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z739 : W := mkw 0xf7feb7fbdd43d821 0x7effd6ff7ba87b04 0xe7fffffff803f005 0x1cffffffff007e00

def z740 : W := mkw 0x97f5ec901fef0000 0x52febd9203fde000 0xd7fff8dc1fff8004 0x1affff1b83fff000

def z741 : W := mkw 0xe7feb7fbc900b120 0x3cffd6ff79201624 0xfffffffff98ff1ff 0x7fffffffff31fe3f

def z742 : W := mkw 0x95652800166a0000 0x52aca50002cd4000 0x417f3800067f8004 0x082fe70000cff000

def z743 : W := mkw 0x052d0102160ada31 0x00a5a02042c15b46 0xff3f07031e0ffe3f 0xbfe7e0e063c1ffc7

def z744 : W := mkw 0xc56e35db40000000 0x38adc6bb68000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z745 : W := mkw 0xe2beb7fbc0000000 0x3c57d6ff78000000 0xe6bfffffe0000000 0x1cd7fffffc000000

def z746 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0x99c0000007fc0ffa 0xf338000000ff81ff

def z747 : W := mkw 0x17e406b41d506d80 0x82fc80d683aa0db0 0xffff07fc1ff07fc3 0xdfffe0ff83fe0ff8

def z748 : W := mkw 0x700b5ffbdfef0000 0x6e016bff7bfde000 0x300007ffffff8004 0x060000fffffff000

def z749 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0x07c007fc1ff07fc1 0xc0f800ff83fe0ff8

def z750 : W := mkw 0x2a9b9b6fcb39b7b2 0x0553736df96736f6 0x077f3fdc1e73fe05 0x80efe7fb83ce7fc0

def z751 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0xfff8c7fff98ff1ff 0x7fff18ffff31fe3f

def z752 : W := mkw 0xeffdefb6a2bc06d8 0x3dffbdf6d45780db 0x1e38070007fc0ffa 0xe3c700e000ff81ff

def z753 : W := mkw 0xc026304940000000 0x3804c60928000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z754 : W := mkw 0x100148043ffffdea 0xc200290087ffffbd 0x180000001fffffff 0xe300000003ffffff

def z755 : W := mkw 0xa83ff94be2af927a 0x5507ff297c55f24f 0x403ff803e00f803c 0x2807ff007c01f007

def z756 : W := mkw 0x400b05c30208da31 0x080160b860411b46 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z757 : W := mkw 0x07c006b414104c80 0x00f800d682820990 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z758 : W := mkw 0x0801480422be96f9 0x010029008457d2df 0x1800000007ff8ffe 0xe300000000fff1ff

def z759 : W := mkw 0xe7feb7fbc901b122 0x3cffd6ff79203624 0xfffffffff80ff03f 0x3fffffffff01fe07

def z760 : W := mkw 0x2018c322a085b16a 0x040318645410b62d 0xfe38c723f80ff1ff 0x7fc718e47f01fe3f

def z761 : W := mkw 0xe576b4d9c0000000 0x3caed69b38000000 0x0147f8dce0000000 0x0028ff1b9c000000

def z762 : W := mkw 0x1fc35ef97fec6b58 0x83f86bdf2ffd8d6b 0x4607ff03f80c7039 0x28c0ffe07f018e07

def z763 : W := mkw 0xd7f5ec901fef0000 0x7afebd9203fde000 0xd7fff8001fff8004 0x1affff0003fff000

def z764 : W := mkw 0x000b0143160ada31 0x0001602862c15b46 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z765 : W := mkw 0xa2d8e332a985b16a 0x345b1c665530b62d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z766 : W := mkw 0x97f6b0495d430000 0x52fed6092ba86000 0xe7fff8fff8038004 0x1cffff1fff007000

def z767 : W := mkw 0x452f15db560ada31 0x28a5e2bb6ac15b46 0xff3f07df1e0ffe3f 0xbfe7e0fbe3c1ffc7

def z768 : W := mkw 0xe03eb37bc0000000 0x3c07d66f78000000 0x403ff83fe0000000 0x0807ff07fc000000

def z769 : W := mkw 0x8535e80016af0000 0x50a6bd0002d5e000 0xd7fff8001fff8004 0x1affff0003fff000

def z770 : W := mkw 0x629a97fbc0000000 0x2c5352ff78000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z771 : W := mkw 0x97f5eeb01fef6900 0xd2febdd603fded20 0xf7fffffc1ffff005 0x1effffff83fffe00

def z772 : W := mkw 0x97f5ea203fef2148 0x52febd4407fde429 0xffffff23fffff1ff 0x7fffffe47ffffe3f

def z773 : W := mkw 0x8035e80002af0000 0x5006bd000055e000 0x417ff800067f8004 0x082fff0000cff000

def z774 : W := mkw 0x97d0a6b41d506d80 0x92fa14d683aa0db0 0xbfc0fffc1ff07fc3 0xd7f81fff83fe0ff8

def z775 : W := mkw 0x82b5e8000baf0000 0x5056bd000175e000 0xd7fff8001fff8004 0x1affff0003fff000

def z776 : W := mkw 0x97f5a8001f6b0000 0x52feb50003ed6000 0xc7fff8001e738004 0x18ffff0003ce7000

def z777 : W := mkw 0x2a90d22ce99525ca 0x05521a459d32a4b9 0x0080c03ce18001c0 0x401018079c300038

def z778 : W := mkw 0x8035e80002af0000 0x5006bd000055e000 0x503ff80007ff8004 0x0a07ff0000fff000

def z779 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0x41fff8ffe0000000 0x083fff1ffc000000

def z780 : W := mkw 0x652f15cbd60ada31 0x2ca5e2b97ac15b46 0xff3f07c3fe0ffe3f 0xbfe7e0f87fc1ffc7

def z781 : W := mkw 0xc7e636f940000000 0x38fcc6df28000000 0xe7c7ffffe0000000 0x1cf8fffffc000000

def z782 : W := mkw 0x97f5ec801fef4800 0x52febd9003fde900 0xd7ffff001ffff005 0x1affffe003fffe00

def z783 : W := mkw 0x97f5e8001fef4a11 0x52febd0003fde942 0xd7fff8001fff8e04 0x9affff0003fff1c0

def z784 : W := mkw 0x0002104940000000 0x0000420928000000 0xf1c7f8ffe7f00000 0x1e38ff1ffcfe0000

def z785 : W := mkw 0xe53eb5cbc0000000 0x3ca7d6b978000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z786 : W := mkw 0xf03eb14fdd506d80 0xbe07d629fbaa0db0 0x583ff803fff07fc3 0xcb07ff007ffe0ff8

def z787 : W := mkw 0x97f5ea201fef2100 0x52febd4403fde420 0xd7ffff001ffff005 0x1affffe003fffe00

def z788 : W := mkw 0xa2d2b279c0000000 0x345a564f38000000 0x01c7f8fce0000000 0x0038ff1f9c000000

def z789 : W := mkw 0x200a136bc0000000 0x0401426d78000000 0xe1c7ffffe0000000 0x1c38fffffc000000

def z790 : W := mkw 0xe57eb5dbc0000000 0x3cafd6bb78000000 0xe77fffdfe0000000 0x1ceffffbfc000000

def z791 : W := mkw 0x054214d940000000 0x00a8429b28000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z792 : W := mkw 0xa7feb36bc0000000 0x14ffd66d78000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z793 : W := mkw 0xc52f35cb560ada31 0x38a5e6b96ac15b46 0xff3f3fc31e0ffe3f 0xbfe7e7f863c1ffc7

def z794 : W := mkw 0x229883228900b120 0x0453106451201624 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z795 : W := mkw 0x9035e80016ef0000 0x5206bd0002dde000 0x403ff800067f8004 0x0807ff0000cff000

def z796 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0xffc0c7fffff07fc3 0xdff818fffffe0ff8

def z797 : W := mkw 0x0011c80002ad0000 0x000239000055a000 0xd1fff80007ff8004 0x1a3fff0000fff000

def z798 : W := mkw 0xe7feb7fbc0009020 0x3cffd6ff78001204 0xe7ffffffe00f803c 0x3cfffffffc01f007

def z799 : W := mkw 0xf7feb7fbdd430000 0x7effd6ff7ba86000 0xf7fffffffff38004 0x1efffffffffe7000

def z800 : W := mkw 0x0001480422bc04c8 0x0000290084578099 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z801 : W := mkw 0xa2d1b238d60ada31 0x345a36471ac15b46 0x18c0f83cfe0ffe3f 0xa3181f079fc1ffc7

def z802 : W := mkw 0x97f4a0001d430000 0x52fe940003a86000 0xd7fff8001ff38004 0x1affff0003fe7000

def z803 : W := mkw 0x92f5e8000bef0000 0x525ebd00017de000 0xd6fff80019ff8004 0x1adfff00033ff000

def z804 : W := mkw 0x17c002241d502580 0x02f8004483aa04b0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z805 : W := mkw 0xe03eb14bc0000000 0x3c07d62978000000 0x417ff8dfe0000000 0x082fff1bfc000000

def z806 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0xffc7fffc1ff07fc3 0xdff8ffff83fe0ff8

def z807 : W := mkw 0x480a114f601096f9 0x09014229ec0212df 0x280000ffe0000ffa 0xe500001ffc0001ff

def z808 : W := mkw 0x052704c1160a4a10 0x00a4e09822c14942 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z809 : W := mkw 0xc56f25d3160ada31 0x38ade4ba62c15b46 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z810 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0x5e38c703f98ff1ff 0x6bc718e07f31fe3f

def z811 : W := mkw 0x9ff6b04d7d5306d8 0x53fed609afaa60db 0x2e3800fff8038ffe 0xe5c7001fff0071ff

def z812 : W := mkw 0x87f5e80002af0000 0x50febd000055e000 0xd7fff80007ff8004 0x1affff0000fff000

def z813 : W := mkw 0xe7f6b6f9c0000000 0x3cfed6df38000000 0xa7c7fffce0000000 0x14f8ffff9c000000

def z814 : W := mkw 0x000801020000da31 0x0001002040001b46 0xfe380703180ffe3f 0xbfc700e06301ffc7

def z815 : W := mkw 0x97f4a6b41d506d80 0x92fe94d683aa0db0 0xbff807fc1ff07fc3 0xd7ff00ff83fe0ff8

def z816 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0xffff07ff1e0ffe3f 0xbfffe0ffe3c1ffc7

def z817 : W := mkw 0x000801021400d820 0x0001002042801b04 0xfe3807031e0ffe3f 0xbfc700e063c1ffc7

def z818 : W := mkw 0xe7feb7fbdd006900 0x3cffd6ff7ba00d20 0xffffffffff807fc3 0xdffffffffff00ff8

def z819 : W := mkw 0x12c0023409502580 0x82580046812a04b0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z820 : W := mkw 0x452f15cb560ada31 0x08a5e2b96ac15b46 0xff7f3fdf1e0ffe3f 0xbfefe7fbe3c1ffc7

def z821 : W := mkw 0x97f5ea201fef2100 0x52febd4403fde420 0xd7fff8201fff81c4 0x5affff0403fff038

def z822 : W := mkw 0x000841022985b16a 0x000108204530b62d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z823 : W := mkw 0x07c006b400106d80 0x80f800d680020db0 0xbfc007fc07f07fc3 0xd7f800ff80fe0ff8

def z824 : W := mkw 0x128002241d506d80 0x8250004483aa0db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z825 : W := mkw 0xe7feb7fbc0004800 0x3cffd6ff78000900 0xefffffffe0007e03 0x9dfffffffc000fc0

def z826 : W := mkw 0x680a17ffe010def9 0x2d0142fffc021bdf 0x280007ffe0007ffb 0xe50000fffc000fff

def z827 : W := mkw 0x452d0582160ada31 0x08a5a0b042c15b46 0xbf3807c01e0ffe3f 0xb7e700f803c1ffc7

def z828 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0x477fffdfe0000000 0x08effffbfc000000

def z829 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0x07fff8001ff38004 0x00ffff0003fe7000

def z830 : W := mkw 0x402f05c3020ada31 0x0805e0b860415b46 0xfe3f07c3180ffe3f 0xbfc7e0f86301ffc7

def z831 : W := mkw 0xe7feb7fbd400da31 0x3cffd6ff7a801b46 0xfffffffffe007e3b 0xbfffffffffc00fc7

def z832 : W := mkw 0x480b594b62ac9279 0x09016b296c55924f 0x4007f803e00c0038 0x2800ff007c018007

def z833 : W := mkw 0x00090102160ada31 0x0001202042c15b46 0x1e3807001e0ffe3f 0xa3c700e003c1ffc7

def z834 : W := mkw 0x050214c940000000 0x00a0429928000000 0xe7c7ffffe0000000 0x1cf8fffffc000000

def z835 : W := mkw 0x0803484522bc06d8 0x01006908a45780db 0x380000c307fc0ffa 0xe700001860ff81ff

def z836 : W := mkw 0x97f5eeb01fef0000 0x52febdd603fde000 0xd7ffff001fff8004 0x1affffe003fff000

def z837 : W := mkw 0x17e406b41d526d80 0x82fc80d683aa4db0 0xbff807fc1ff3ffc7 0xd7ff00ff83fe7ff8

def z838 : W := mkw 0xd7e426b41d506d80 0xbafc84d683aa0db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z839 : W := mkw 0x9535e8001fef0000 0x52a6bd0003fde000 0xd73ff8001fff8004 0x1ae7ff0003fff000

def z840 : W := mkw 0x180148043fff6fd8 0xc300290087ffedfb 0x180000001fffffff 0xe300000003ffffff

def z841 : W := mkw 0x1801480436fc4ed8 0x8300290086df89db 0x1800000007fc0ffa 0xe300000000ff81ff

def z842 : W := mkw 0x57e406b41d526d81 0x8afc80d683aa4db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z843 : W := mkw 0x652e17fbc0000000 0x2ca5c2ff78000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z844 : W := mkw 0xf7feb7fbd4400000 0x3effd6ff7a880000 0xe7ffffffe6700000 0x1cfffffffcce0000

def z845 : W := mkw 0xaad0fa3ce9b525ca 0x355a1f479d36a4b9 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z846 : W := mkw 0xb7f5ea20bfef214a 0x56febd4417fde429 0xfffff823ffff81fe 0x7fffff047ffff03f

def z847 : W := mkw 0xe57eb7fbc0000000 0x3cafd6ff78000000 0x617fffffe0000000 0x0c2ffffffc000000

def z848 : W := mkw 0xe2f6b279c0000000 0x3c5ed64f38000000 0x00c7f83ce0000000 0x0018ff079c000000

def z849 : W := mkw 0xb7f5ea209fef0000 0x56febd4413fde000 0xd7fff820ffff8004 0x1affff041ffff000

def z850 : W := mkw 0x5d671cdd567a4e91 0x8bace39baacf49d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z851 : W := mkw 0x180148043ffc06d8 0x0300290087ff80db 0x180000001ffc0ffa 0xe300000003ff81ff

def z852 : W := mkw 0x552f0dc3166ada31 0x4aa5e1b862cd5b46 0xff3f07c31e7ffe3f 0xbfe7e0f863cfffc7

def z853 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0x46b8c723f98ff1fd 0x68d718e47f31fe3f

def z854 : W := mkw 0x180148043ffdfffa 0x8300290087ffbfff 0x180000001fffffff 0xe300000003ffffff

def z855 : W := mkw 0x97f5ea301fef2100 0xd2febd4603fde420 0xd7fff8001fff8004 0x1affff0003fff000

def z856 : W := mkw 0x600a17ffe010fdea 0xac0142fffc021fbd 0x280007ffe0007ffb 0xe50000fffc000fff

def z857 : W := mkw 0x97f5ea301fef0000 0x52febd4603fde000 0xd7fff83c1fff8004 0x1affff0783fff000

def z858 : W := mkw 0x05090582160ada31 0x00a120b042c15b46 0xff3807c31e0ffe3f 0xbfe700f863c1ffc7

def z859 : W := mkw 0xe57eb5dbc0000000 0x3cafd6bb78000000 0xe1fff8ffe0000000 0x1c3fff1ffc000000

def z860 : W := mkw 0xe7feb7fbc000da31 0x3cffd6ff78001b46 0xfffffffff80ffe3f 0xbfffffffff01ffc7

def z861 : W := mkw 0xb7f5ea209fef2102 0x56febd4413fde420 0xd7fff8001fff8004 0x1affff0003fff000

def z862 : W := mkw 0x67b7c6e1bf8f6b5b 0x0cf6f8dc37f1ed6b 0x0187c0e0e7800fc0 0xc030f81c1cf001f8

def z863 : W := mkw 0x956568001fef0000 0x52acad0003fde000 0xd77f38001fff8004 0x1aefe70003fff000

def z864 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0x5e3f07031e0ffe3f 0xabc7e0e063c1ffc7

def z865 : W := mkw 0x050b05c31608da30 0x00a160b862c11b46 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z866 : W := mkw 0x67ca17fbc0000000 0x2cf942ff78000000 0xe7c7ffffe0000000 0x1cf8fffffc000000

def z867 : W := mkw 0x452d0582160ada31 0x08a5a0b042c15b46 0xdf3f07001e0ffe3f 0xbbe7e0e003c1ffc7

def z868 : W := mkw 0x280a114fe01096fa 0x05014229fc0212df 0x280000ffe0000ffa 0xe500001ffc0001ff

def z869 : W := mkw 0x87f6b6f940000000 0x10fed6df28000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z870 : W := mkw 0x4d2f1dcb562ada31 0x09a5e3b96ac55b46 0xff3f3fc31e0ffe3f 0xbfe7e7f863c1ffc7

def z871 : W := mkw 0x20094b22a2acb16a 0x040129645455962d 0xf9c7ff23e7fc71fb 0x7f38ffe47cff8e3f

def z872 : W := mkw 0x97e528001f6a0000 0x52fca50003ed4000 0xd7ff38001fff8004 0x1affe70003fff000

def z873 : W := mkw 0xa7f4b6b8c0000000 0x34fe96d718000000 0xe7fffffce0000000 0x1cffffff9c000000

def z874 : W := mkw 0x97f5e8001fef0210 0x52febd0003fde042 0xdffff8001fff8e3e 0xbbffff0003fff1c7

def z875 : W := mkw 0x2018c102a985b16a 0x040318205530b62d 0xfe38c703f98ff1ff 0x7fc718e07f31fe3f

def z876 : W := mkw 0x4d2c5d8e74b6dce9 0x09a58bb1ce96db9d 0x06f8ff3cf9f3f1c5 0x40df1fe79f3e7e38

def z877 : W := mkw 0x0000048400104c80 0x0000009080020990 0xb9c007fc07f07fc3 0xd73800ff80fe0ff8

def z878 : W := mkw 0x9ff5e8003fef0258 0x53febd0007fde04b 0xd7fff8001fff803c 0x3affff0003fff007

def z879 : W := mkw 0xf7feb7fbdd400000 0x3effd6ff7ba80000 0xe7fffffff8000000 0x1cffffffff000000

def z880 : W := mkw 0x0003104d42180690 0x00006209a84300d2 0xf9c7f8ffe7fc0ffa 0xff38ff1ffcff81ff

def z881 : W := mkw 0x050006b414106d80 0x80a000d682820db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z882 : W := mkw 0x2a90ca24a9b525ca 0x055219449536a4b9 0x0080c020e1f001c0 0x401018041c3e0038

def z883 : W := mkw 0x180148043ffefff9 0x8300290087ffdfff 0x180000001fffffff 0xe300000003ffffff

def z884 : W := mkw 0xa012b049c0000000 0x3402560938000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z885 : W := mkw 0x480a15cf4010deb1 0x090142b9e8021bd6 0x280007df00007e3b 0xa50000fbe0000fc7

def z886 : W := mkw 0x2298c322a0849068 0x045318645410920d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z887 : W := mkw 0xf7feb7fbc9402100 0xbeffd6ff79280420 0xe7ffffffe0000000 0x1cfffffffc000000

def z888 : W := mkw 0x9565680016ee0000 0x52acad0002ddc000 0xd7fff8001fff8004 0x1affff0003fff000

def z889 : W := mkw 0x32d8c322a9c5b16a 0x065b18645538b62d 0xfef8c723f9fff1ff 0x7fdf18e47f3ffe3f

def z890 : W := mkw 0x229a936bc901b122 0x0453526d79203624 0xe7fffffff803f005 0x1cffffffff007e00

def z891 : W := mkw 0x07c006b409102580 0x00f800d6812204b0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z892 : W := mkw 0x680a17ffe010b7fa 0x2d0142fffc0216ff 0x280007ffe0007ffb 0xe50000fffc000fff

def z893 : W := mkw 0xe7feb7fbd402da31 0x3cffd6ff7a805b46 0xeffffffff803fe3f 0xbdffffffff007fc7

def z894 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0x3e0007fc1ff07fc3 0xc7c000ff83fe0ff8

def z895 : W := mkw 0x080148042bbd27da 0x010029008577a4fb 0x1800000007fc0ffa 0xe300000000ff81ff

def z896 : W := mkw 0xa2d8e322a985b16a 0x145b1c645530b62d 0xfef8ff23f98ff1ff 0x7fdf1fe47f31fe3f

def z897 : W := mkw 0x05250800162a0000 0x00a4a10002c54000 0xd77f38001e7f8004 0x1aefe70003cff000

def z898 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0x473f07c31e0ffe3d 0xa8e7e0f863c1ffc7

def z899 : W := mkw 0x97f5e8001fef4800 0x52febd0003fde900 0xdffff8001ffffe07 0x9bffff0003ffffc0

def z900 : W := mkw 0x128006b41d506d80 0x825000d683aa0db0 0xbe8007fc1ff07fc3 0xd7d000ff83fe0ff8

def z901 : W := mkw 0x0801480422bd96fa 0x010029008457b2df 0x1800000007ff8ffe 0xe300000000fff1ff

def z902 : W := mkw 0xe7f6b6f9c0000000 0x3cfed6df38000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z903 : W := mkw 0xb2d8e322a9c5b16a 0x565b1c645538b62d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z904 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0xffffff001ffff007 0x1fffffe003fffe00

def z905 : W := mkw 0x0526104940000000 0x00a4c20928000000 0xe7fff8ffe0000000 0x1cffff1ffc000000

def z906 : W := mkw 0xf7feb7fbdd404800 0x3effd6ff7ba80900 0xfffffffffff07e03 0x9ffffffffffe0fc0

def z907 : W := mkw 0xe7feb7fbd4004800 0x3cffd6ff7a800900 0xe7fffffff8007001 0x1cffffffff000e00

def z908 : W := mkw 0x9d673cdd567a4e90 0xd3ace79baacf49d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z909 : W := mkw 0x07b5c8001faf0000 0x00f6b90003f5e000 0xd7fff8001fff8004 0x1affff0003fff000

def z910 : W := mkw 0xb7d0a6b49d506d80 0xb6fa14d693aa0db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z911 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0x46fff80019ff8004 0x08dfff00033ff000

def z912 : W := mkw 0xf7feb7fbc9400000 0x3effd6ff79280000 0xe7ffffffe1f00000 0x1cfffffffc3e0000

def z913 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0xf7fffffff80f8004 0x1effffffff01f000

def z914 : W := mkw 0xe7feb7fbc0006900 0xbcffd6ff78000d20 0xe7ffffffe0007001 0x1cfffffffc000e00

def z915 : W := mkw 0x4d2714cd561a4e91 0x09a4e299aac349d2 0x010700dc06000e00 0x8020e01b80c001c0

def z916 : W := mkw 0xe7feb37bc0000000 0x3cffd66f78000000 0xc7fff83fe0000000 0x18ffff07fc000000

def z917 : W := mkw 0xa7d2b6f9c0000000 0x34fa56df38000000 0xe7c7ffffe0000000 0x1cf8fffffc000000

def z918 : W := mkw 0x97f4e8001de70000 0x52fe9d0003bce000 0xc7fff80019f38004 0x18ffff00033e7000

def z919 : W := mkw 0xb2d0ea34a9f525ca 0xd65a1d46953ea4b9 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z920 : W := mkw 0x0282126949002100 0x0050424d29200420 0xffc7fffff98071c3 0x5ff8ffffff300e38

def z921 : W := mkw 0xe7feb7fbd400d820 0x3cffd6ff7a801b04 0xfffffffffe0ffe3f 0xbfffffffffc1ffc7

def z922 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0x1f4007dc1ff07fc3 0xc3e800fb83fe0ff8

def z923 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0x21c7ffffe0000000 0x0438fffffc000000

def z924 : W := mkw 0x20021279c0000000 0x2400424f38000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z925 : W := mkw 0xe7feb7fbd4024801 0x3cffd6ff7a804900 0xe7ffffffe0000000 0x1cfffffffc000000

def z926 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0xffbfc7e3fe0ffe3f 0xbff7f8fc7fc1ffc7

def z927 : W := mkw 0x000805820000d820 0x000100b040001b04 0xfe3807c3180ffe3f 0xbfc700f86301ffc7

def z928 : W := mkw 0x452f15cb560ada31 0x08a5e2b96ac15b46 0xff3fffc3fe0ffe3f 0xbfe7fff87fc1ffc7

def z929 : W := mkw 0x92b5e8001fef0000 0x5256bd0003fde000 0xd6bff8001fff8004 0x1ad7ff0003fff000

def z930 : W := mkw 0xe7fcb7bac0000000 0x3cff96f758000000 0xc7ffff3ce0000000 0x18ffffe79c000000

def z931 : W := mkw 0x152548001fef0000 0x42a4a90003fde000 0xd7fff8001fff8004 0x1affff0003fff000

def z932 : W := mkw 0x22880322a900b16a 0x045100645520162d 0xfeb80723f98ff1ff 0x7fd700e47f31fe3f

def z933 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0xfffff8201fff81c6 0x5fffff0403fff038

def z934 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0xf7fff8fc1fff8004 0x1effff1f83fff000

def z935 : W := mkw 0x0801480436bc4ed8 0x0100290086d789db 0x180000001ffc7ffb 0xe300000003ff8fff

def z936 : W := mkw 0x280b594be2ac927a 0x05016b297c55924f 0x4007f803e00c0038 0x2800ff007c018007

def z937 : W := mkw 0xc56f25c3160ada31 0x18ade4b862c15b46 0xff7f3fc31e0ffe3f 0xbfefe7f863c1ffc7

def z938 : W := mkw 0xf7feb7fbdd402100 0x3effd6ff7ba80420 0xfffffffffff071c3 0x5ffffffffffe0e38

def z939 : W := mkw 0x97f5e8003fef0048 0x52febd0007fde009 0xd7fff803ffff803c 0x3affff007ffff007

def z940 : W := mkw 0x2298cb22a9a5b16a 0x045319645534b62d 0xfef8ff23f9fff1ff 0x7fdf1fe47f3ffe3f

def z941 : W := mkw 0x87f4b00840000000 0x10fe960108000000 0xc7fff83ce0000000 0x18ffff079c000000

def z942 : W := mkw 0x080148042bbc27d8 0x01002900857784fb 0x180000001ffc7ffb 0xe300000003ff8fff

def z943 : W := mkw 0x201a914bc0000000 0x0403522978000000 0xe1fff8ffe0000000 0x1c3fff1ffc000000

def z944 : W := mkw 0xd56f25c3164ada31 0x5aade4b862c95b46 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z945 : W := mkw 0x8035e80002af0000 0x5006bd000055e000 0x40fff80001ff8004 0x081fff00003ff000

def z946 : W := mkw 0x0000100840000000 0x0000020108000000 0xc1c7f83ce0000000 0x1838ff079c000000

def z947 : W := mkw 0x0809490622bc96f8 0x01012920c45792df 0xfe3807031fffffff 0xffc700e063ffffff

def z948 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0xffc7fffffffc7ffb 0xfff8ffffffff8fff

def z949 : W := mkw 0x0801480422bc96f8 0x01002900845792df 0x180000001fffffff 0xe300000003ffffff

def z950 : W := mkw 0x452d0582160ada31 0x08a5a0b042c15b46 0xfe3807031e0ffe3f 0xbfc700e063c1ffc7

def z951 : W := mkw 0x402f0143020a9231 0x0805e02860415246 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z952 : W := mkw 0xa2dab37bc0000000 0x345b566f78000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z953 : W := mkw 0xe7feb7fbdd03f923 0x3cffd6ff7ba07f24 0xe7fffffff803f005 0x1cffffffff007e00

def z954 : W := mkw 0x1fc148043ffc06d8 0x03f8290087ff80db 0x9fc000001ffc0ffa 0xf3f8000003ff81ff

def z955 : W := mkw 0x97f5e80016ef0000 0x52febd0002dde000 0xc7fff800067f8004 0x18ffff0000cff000

def z956 : W := mkw 0x052f0143160a9230 0x00a5e02862c15246 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z957 : W := mkw 0x97d0a6b41d516d80 0xd2fa14d683aa2db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z958 : W := mkw 0x17c006b41d536d80 0xc2f800d683aa6db0 0xbfc007fc1ff3ffc7 0xd7f800ff83fe7ff8

def z959 : W := mkw 0x0a814a242bbc27d8 0x01502944857784fb 0xbe8007201ffc7ffb 0xf7d000e403ff8fff

def z960 : W := mkw 0xb7fca7b29d43f922 0xd6ff94f653a87f24 0x063807001803f005 0x00c700e003007e00

def z961 : W := mkw 0x000a114b40009020 0x0001422968001204 0xfffffffff80ff03f 0x3fffffffff01fe07

def z962 : W := mkw 0x0d014c8436bc4ed8 0x01a0299086d789db 0xbf0007c01ffc7ffb 0xf7e000f803ff8fff

def z963 : W := mkw 0x080a114f601096f8 0x01014229ec0212df 0x280007ffe0007ffb 0xe50000fffc000fff

def z964 : W := mkw 0xa7f4b238c0000000 0x34fe964718000000 0x01c7f83ce0000000 0x0038ff079c000000

def z965 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0xffffffffe6000e02 0x9ffffffffcc001c0

def z966 : W := mkw 0x9035e8001fef0000 0x5206bd0003fde000 0xd1fff8001fff8004 0x1a3fff0003fff000

def z967 : W := mkw 0x2290c234a99525ca 0x845218469532a4b9 0x0080c03ce18001c0 0x401018079c300038

def z968 : W := mkw 0xe7feb7fbc9000000 0x3cffd6ff79200000 0xf7fffffff9800000 0x1effffffff300000

def z969 : W := mkw 0x0000022400102580 0x00000044800204b0 0xb9c007fc07f07fc3 0xd73800ff80fe0ff8

def z970 : W := mkw 0x0801480436be06d8 0x0100290086d7c0db 0x180000001fff8ffe 0xe300000003fff1ff

def z971 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0x1f3f07c01e0ffe3f 0xa3e7e0f803c1ffc7

def z972 : W := mkw 0x0002104940000000 0x0000420928000000 0xf9c7f8ffe00c003a 0x3f38ff1ffc018007

def z973 : W := mkw 0xe7feb7fbd402d821 0x3cffd6ff7a805b04 0xfffffffff80ff03f 0x3fffffffff01fe07

def z974 : W := mkw 0x87f5e8000bad0000 0x10febd000175a000 0xd7fff8001fff8004 0x1affff0003fff000

def z975 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0x6e38c723f80ff1ff 0x6dc718e47f01fe3f

def z976 : W := mkw 0xe83ff94be2ad927a 0x3d07ff297c55b24f 0x403ff803e00f803c 0x2807ff007c01f007

def z977 : W := mkw 0xe2beb36bc0000000 0x3c57d66d78000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z978 : W := mkw 0x180148043fffdef9 0x4300290087fffbdf 0x180000001fffffff 0xe300000003ffffff

def z979 : W := mkw 0x02c2127940000000 0x0058424f28000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z980 : W := mkw 0x12c006b41d506d80 0x825800d683aa0db0 0x38c007fc1ff07fc3 0xc71800ff83fe0ff8

def z981 : W := mkw 0x9ad0fa3c69f525c8 0xd35a1f478d3ea4b9 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z982 : W := mkw 0x97f5a8001f6b0000 0x52feb50003ed6000 0xd77f38001e7f8004 0x1aefe70003cff000

def z983 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0x3e3807c31e0ffe3f 0xa7c700f863c1ffc7

def z984 : W := mkw 0x17c210495d400000 0x02f842092ba80000 0xf7c7f8fffff00000 0x1ef8ff1ffffe0000

def z985 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0xffb8c7e3ff8fffff 0xfff718fc7ff1ffff

def z986 : W := mkw 0x9ff5e8043fff06d8 0x53febd0087ffe0db 0x1e3800001fff8ffe 0xe3c7000003fff1ff

def z987 : W := mkw 0x480b4dc722bcdef9 0x090169b8e4579bdf 0x380007c307fc7ffb 0xe70000f860ff8fff

def z988 : W := mkw 0x22988322a000b16a 0x045310645400162d 0xfeb8c723f80ff1ff 0x7fd718e47f01fe3f

def z989 : W := mkw 0xf7feb7fbdd406900 0xbeffd6ff7ba80d20 0xf7fffffffff07001 0x1efffffffffe0e00

def z990 : W := mkw 0x52ef03770b5ab7b1 0x8a5de06ee16b56f6 0x40ff003f01ff81fc 0x681fe007e03ff03f

def z991 : W := mkw 0x17e548001fee0000 0x02fca90003fdc000 0xd7fff8001fff8004 0x1affff0003fff000

def z992 : W := mkw 0xbad0fa2ce9f525ca 0x575a1f459d3ea4b9 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z993 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0xf7fff823ffff8004 0x1effff047ffff000

def z994 : W := mkw 0xcd673cdd563a4e91 0x39ace79baac749d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z995 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0xffffffc31e0ffe3f 0xbffffff863c1ffc7

def z996 : W := mkw 0xa7fcb33ac0000000 0x34ff966758000000 0xe7ffff3fe0000000 0x1cffffe7fc000000

def z997 : W := mkw 0xb7f5ea309fef0000 0x76febd4613fde000 0xd7fff8001fff8004 0x1affff0003fff000

def z998 : W := mkw 0x0801480422bc6fd8 0x8100290084578dfb 0x1800000007fc7ffb 0xe300000000ff8fff

def z999 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0x08000000000c0ffa 0xe1000000000181ff

def z1000 : W := mkw 0xf7feb7fbc9410000 0x7effd6ff79282000 0xe7ffffffe0000000 0x1cfffffffc000000

def z1001 : W := mkw 0x9575e80016ef0000 0x52aebd0002dde000 0xd77ff8001e7f8004 0x1aefff0003cff000

def z1002 : W := mkw 0x600a114bc0000000 0x2c01422978000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z1003 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0x6e3f07c3180ffe3f 0xadc7e0f86301ffc7

def z1004 : W := mkw 0x9575e80016ef0000 0x52aebd0002dde000 0xd1fff80007ff8004 0x1a3fff0000fff000

def z1005 : W := mkw 0xe83ff94be2ae9279 0x3d07ff297c55d24f 0x403ff803e00f803c 0x2807ff007c01f007

def z1006 : W := mkw 0x8036b04940000000 0x1006d60928000000 0xe1fff8ffe0000000 0x1c3fff1ffc000000

def z1007 : W := mkw 0x078006a41d106d80 0x00f000d483a20db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z1008 : W := mkw 0xb2d0f23ce9d525ca 0xb65a1e479d3aa4b9 0x00c0f83ce1f001c0 0x40181f079c3e0038

def z1009 : W := mkw 0xe53eb7fbc0000000 0x3ca7d6ff78000000 0xe73fffffe0000000 0x1ce7fffffc000000

def z1010 : W := mkw 0x97f5a800166a0000 0x52feb50002cd4000 0xd7fff8001e7f8004 0x1affff0003cff000

def z1011 : W := mkw 0x154006b41d506d80 0x82a800d683aa0db0 0x394007fc1ff07fc3 0xc72800ff83fe0ff8

def z1012 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0xfffffffff8007003 0x1fffffffff000e00

def z1013 : W := mkw 0x97f5eea01fef6900 0x52febdd403fded20 0xffffffe01fffffc7 0xdffffffc03fffff8

def z1014 : W := mkw 0x452f0dc3162ada31 0x08a5e1b862c55b46 0xff7f3fc31e7ffe3f 0xbfefe7f863cfffc7

def z1015 : W := mkw 0x17c004841d504c80 0x02f8009083aa0990 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z1016 : W := mkw 0xe03eb14bc0000000 0x3c07d62978000000 0x603ff8ffe0000000 0x0c07ff1ffc000000

def z1017 : W := mkw 0x05250480160ada31 0x00a4a09002c15b46 0xff3f07c01e0ffe3f 0xbfe7e0f803c1ffc7

def z1018 : W := mkw 0x17d1c8001fed0000 0x02fa390003fda000 0xd7fff8001fff8004 0x1affff0003fff000

def z1019 : W := mkw 0xf7feb7fbd4420000 0x7effd6ff7a884000 0xe7ffffffe0000000 0x1cfffffffc000000

def z1020 : W := mkw 0xf7feb7fbdd406900 0xbeffd6ff7ba80d20 0xfffffffffe007e03 0x9fffffffffc00fc0

def z1021 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0x563ff8001fff8004 0x0ac7ff0003fff000

def z1022 : W := mkw 0xe7feb7fbc0004a11 0x3cffd6ff78000942 0xe7ffffffe0000e00 0x9cfffffffc0001c0

def z1023 : W := mkw 0x9035e8000bef0000 0x5206bd00017de000 0x403ff80001ff8004 0x0807ff00003ff000

def z1024 : W := mkw 0xe56e37fbc0000000 0x3cadc6ff78000000 0xe1c7ffffe0000000 0x1c38fffffc000000

def z1025 : W := mkw 0xe7feb7fbc0000210 0x3cffd6ff78000042 0xefffffffe0000e3a 0xbdfffffffc0001c7

def z1026 : W := mkw 0xe7feb7fbc000d821 0x3cffd6ff78001b04 0xe7ffffffe0007001 0x1cfffffffc000e00

def z1027 : W := mkw 0x27da97fbc0000000 0x04fb52ff78000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z1028 : W := mkw 0x0001480002ac0000 0x0000290000558000 0xd7fff8001fff8004 0x1affff0003fff000

def z1029 : W := mkw 0x17d086b41d516d80 0x82fa10d683aa2db0 0xbff807fc1ff3ffc7 0xd7ff00ff83fe7ff8

def z1030 : W := mkw 0x180148042bfc27d8 0x83002900857f84fb 0x1800000007fc0ffa 0xe300000000ff81ff

def z1031 : W := mkw 0xe7feb7fbc0009020 0x3cffd6ff78001204 0xefffffffe000703b 0x3dfffffffc000e07

def z1032 : W := mkw 0x82d2b04940000000 0x105a560928000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z1033 : W := mkw 0x000a014300009230 0x0001402860001246 0xfe3807c3180ffe3f 0xbfc700f86301ffc7

def z1034 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0xfff807fc1fffffc7 0xdfff00ff83fffff8

def z1035 : W := mkw 0xe7feb14bc0000000 0x3cffd62978000000 0xe7fff8ffe0000000 0x1cffff1ffc000000

def z1036 : W := mkw 0x22929269c0000000 0x0452524d38000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z1037 : W := mkw 0x100006b41d506d80 0x820000d683aa0db0 0xb9c007fc1ff07fc3 0xd73800ff83fe0ff8

def z1038 : W := mkw 0x0282126940000000 0x0050424d28000000 0xe7c7ffffe0000000 0x1cf8fffffc000000

def z1039 : W := mkw 0x456f05d3160ada31 0x08ade0ba62c15b46 0xff7f07df1e0ffe3f 0xbfefe0fbe3c1ffc7

def z1040 : W := mkw 0x000006b400106d80 0x800000d680020db0 0x380007fc07f07fc3 0xc70000ff80fe0ff8

def z1041 : W := mkw 0xf7feb7fbdd406900 0xbeffd6ff7ba80d20 0xfffffffff98071c3 0x5fffffffff300e38

def z1042 : W := mkw 0x1540049414504c80 0x82a80092828a0990 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z1043 : W := mkw 0x0002104940000000 0x0000420928000000 0x6007f8ffe0000000 0x0c00ff1ffc000000

def z1044 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0xffff07c31ffffe3f 0xbfffe0f863ffffc7

def z1045 : W := mkw 0x97f5ec801fef4800 0x52febd9003fde900 0xd7fff8c01fff8e04 0x9affff1803fff1c0

def z1046 : W := mkw 0xf7feb7fbdd43b122 0x7effd6ff7ba87624 0xe7fffffff803f005 0x1cffffffff007e00

def z1047 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0x663fffffe0000000 0x0cc7fffffc000000

def z1048 : W := mkw 0x97f4e0001dc50000 0x12fe9c0003b8a000 0xd7fff8001fff8004 0x1affff0003fff000

def z1049 : W := mkw 0x97f5ec801fef0000 0x52febd9003fde000 0xf7ffffc01fff8004 0x1efffff803fff000

def z1050 : W := mkw 0x4d2d4d8636bedef9 0x09a5a9b0c6d7dbdf 0x1e3807001fffffff 0xe3c700e003ffffff

def z1051 : W := mkw 0x87f5e80016ae0000 0x10febd0002d5c000 0xd7fff8001fff8004 0x1affff0003fff000

def z1052 : W := mkw 0xe7feb7fbd4000000 0x3cffd6ff7a800000 0xf7fffffffe000000 0x1effffffffc00000

def z1053 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0xffc007ff1ffc7ffb 0xfff800ffe3ff8fff

def z1054 : W := mkw 0xe03eb14bc0000000 0x3c07d62978000000 0x40fff83fe0000000 0x081fff07fc000000

def z1055 : W := mkw 0x400214d940000000 0x2800429b28000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z1056 : W := mkw 0x150004841d506d80 0x82a0009083aa0db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z1057 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0xb880002007fc0ffa 0xf710000400ff81ff

def z1058 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0x0000000001fc01f8 0x60000000003f803f

def z1059 : W := mkw 0x150006b41d506d80 0x82a000d683aa0db0 0xbf0007fc1ff07fc3 0xd7e000ff83fe0ff8

def z1060 : W := mkw 0x97f5eeb01fef6900 0xd2febdd603fded20 0xffffffc01ffffe07 0x9ffffff803ffffc0

def z1061 : W := mkw 0x452f15cb560ada31 0x08a5e2b96ac15b46 0xff3f07fffe0ffe3f 0xbfe7e0ffffc1ffc7

def z1062 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0x29c7f8ffe7f00ffa 0xe538ff1ffcfe01ff

def z1063 : W := mkw 0x0002104940000210 0x0000420928000042 0xe9c7f8ffe0000e3a 0xbd38ff1ffc0001c7

def z1064 : W := mkw 0x97f5eeb01fef4800 0x52febdd603fde900 0xfffffffc1ffffe07 0x9fffffff83ffffc0

def z1065 : W := mkw 0x97f4a6b41d536d80 0xd2fe94d683aa6db0 0xfffffffc1ff3ffc7 0xdfffffff83fe7ff8

def z1066 : W := mkw 0x97f5e8001fef2100 0x52febd0003fde420 0xdffff8001ffff1c7 0x5bffff0003fffe38

def z1067 : W := mkw 0x97f4e80009e50000 0x52fe9d00013ca000 0xd7fff80019ff8004 0x1affff00033ff000

def z1068 : W := mkw 0xe7feb7fbc0019022 0x3cffd6ff78003204 0xe7ffffffe0038004 0x1cfffffffc007000

def z1069 : W := mkw 0xe2feb37bc0000000 0x3c5fd66f78000000 0xe1fff8ffe0000000 0x1c3fff1ffc000000

def z1070 : W := mkw 0x3290c224a9d525ca 0x86521844953aa4b9 0x0080c020e1f001c0 0x401018041c3e0038

def z1071 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0xf7ffffffe7f00000 0x1efffffffcfe0000

def z1072 : W := mkw 0x9575a800166b0000 0x52aeb50002cd6000 0x017f380006738004 0x002fe70000ce7000

def z1073 : W := mkw 0x680a17efe010fffb 0x0d0142fdfc021fff 0x280007ffe0007ffb 0xe50000fffc000fff

def z1074 : W := mkw 0xd7f5ec801fef4801 0x5afebd9003fde900 0xd7fff8001fff8004 0x1affff0003fff000

def z1075 : W := mkw 0xe7feb7fbc9012102 0x3cffd6ff79202420 0xe7ffffffe0000000 0x1cfffffffc000000

def z1076 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0x46ffff3fe0000000 0x08dfffe7fc000000

def z1077 : W := mkw 0x97f5a0001f4a0000 0x12feb40003e94000 0xd7fff8001fff8004 0x1affff0003fff000

def z1078 : W := mkw 0x450a05c31400da31 0x08a140b862801b46 0xff3807c31e0ffe3f 0xbfe700f863c1ffc7

def z1079 : W := mkw 0x0801480422bf06d8 0x410029008457e0db 0x1800000007ff8ffe 0xe300000000fff1ff

def z1080 : W := mkw 0xf7feb7fbd4404800 0xbeffd6ff7a880900 0xe7ffffffe0000000 0x1cfffffffc000000

def z1081 : W := mkw 0xc56634d940000000 0x38acc69b28000000 0x01c7f8fce0000000 0x0038ff1f9c000000

def z1082 : W := mkw 0x556f05c3164ada31 0x0aade0b862c95b46 0xff7f07c31e7ffe3f 0xbfefe0f863cfffc7

def z1083 : W := mkw 0xe7feb7fbc9010000 0x3cffd6ff79202000 0xe7fffffff8038004 0x1cffffffff007000

def z1084 : W := mkw 0x22d8c332a985b16a 0x045b18665530b62d 0xfef8c73ff98ff1ff 0x7fdf18e7ff31fe3f

def z1085 : W := mkw 0xb7f5ea20bfef214a 0x56febd4417fde429 0xffffff20fffff1c7 0x5fffffe41ffffe38

def z1086 : W := mkw 0x22988322a901b16a 0x045310645520362d 0xfe380723f80ff1ff 0x7fc700e47f01fe3f

def z1087 : W := mkw 0xd56f3ddb566ada31 0x7aade7bb6acd5b46 0xff7f3fdf1e7ffe3f 0xbfefe7fbe3cfffc7

def z1088 : W := mkw 0x95652800166a0000 0x52aca50002cd4000 0x077f38001e738004 0x00efe70003ce7000

def z1089 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0xffffff23f98ff1ff 0x7fffffe47f31fe3f

def z1090 : W := mkw 0x0801480422bc04c8 0x0100290084578099 0x1000000007fc01c0 0x4200000000ff8038

def z1091 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0xfffff8ffffff8ffe 0xffffff1ffffff1ff

def z1092 : W := mkw 0xc83ff94b62af9279 0x5907ff296c55f24f 0x403ff803e00f803c 0x2807ff007c01f007

def z1093 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0x177f38001fff8004 0x02efe70003fff000

def z1094 : W := mkw 0xc56634d940000000 0x38acc69b28000000 0x4147f8dfe0000000 0x0828ff1bfc000000

def z1095 : W := mkw 0x17d086b41d506d80 0x82fa10d683aa0db0 0xfff8c7fc1ff07fc3 0xdfff18ff83fe0ff8

def z1096 : W := mkw 0x0008010200009020 0x0001002040001204 0xff3807c31e0ffe3f 0xbfe700f863c1ffc7

def z1097 : W := mkw 0xe7feb7fbd4020000 0x3cffd6ff7a804000 0xe7fffffff8038004 0x1cffffffff007000

def z1098 : W := mkw 0x0002104940000000 0x0000420928000000 0xf9c7f8ffe18001c2 0x5f38ff1ffc300038

def z1099 : W := mkw 0x402e114b40000000 0x0805c22968000000 0xe1fff8ffe0000000 0x1c3fff1ffc000000

def z1100 : W := mkw 0x8566304940000000 0x10acc60928000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z1101 : W := mkw 0x37d086b49d506d80 0x86fa10d693aa0db0 0xbfc0c7fcfff07fc3 0xd7f818ff9ffe0ff8

def z1102 : W := mkw 0xc56f35db560ada31 0x38ade6bb6ac15b46 0xfffffffffe0ffe3f 0xbfffffffffc1ffc7

def z1103 : W := mkw 0xa7fca7b280000000 0x14ff94f650000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z1104 : W := mkw 0x028843222984b168 0x005108644530962d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z1105 : W := mkw 0xf7feb7fbdd41f922 0xbeffd6ff7ba83f24 0xe7fffffff803f005 0x1cffffffff007e00

def z1106 : W := mkw 0x452f05c3160ada31 0x08a5e0b862c15b46 0xffbf07e31f8fffff 0xfff7e0fc63f1ffff

def z1107 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0x477ff8001e7f8004 0x08efff0003cff000

def z1108 : W := mkw 0x1291c8001fef0000 0x4252390003fde000 0xd7fff8001fff8004 0x1affff0003fff000

def z1109 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0x41fff80007ff8004 0x083fff0000fff000

def z1110 : W := mkw 0xb7f5e800bfef004a 0x56febd0017fde009 0xd7fff800ffff8004 0x1affff001ffff000

def z1111 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0xf800000307fc0ffa 0xff00000060ff81ff

def z1112 : W := mkw 0x0801480436be4ed9 0x0100290086d7c9db 0x1800000007fc0ffa 0xe300000000ff81ff

def z1113 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0xffffffffe18001c2 0x5ffffffffc300038

def z1114 : W := mkw 0x280a17ffe010fffa 0x850142fffc021fff 0x280007ffe0007ffb 0xe50000fffc000fff

def z1115 : W := mkw 0x028006b409106d80 0x805000d681220db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z1116 : W := mkw 0xe2dab7fbc0000000 0x3c5b56ff78000000 0xe1c7ffffe0000000 0x1c38fffffc000000

def z1117 : W := mkw 0x180148042bfd06d8 0x43002900857fa0db 0x1800000007fc0ffa 0xe300000000ff81ff

def z1118 : W := mkw 0x180148043fffb7fa 0x4300290087fff6ff 0x180000001fffffff 0xe300000003ffffff

def z1119 : W := mkw 0x0009010202089230 0x0001202040411246 0xfe3807031e0ffe3f 0xbfc700e063c1ffc7

def z1120 : W := mkw 0x0801480422bcb7fa 0x01002900845796ff 0x1800000007fc7ffb 0xe300000000ff8fff

def z1121 : W := mkw 0x1fc14eb43ffc6fd8 0x83f829d687ff8dfb 0x1e0007001ffc7ffb 0xe3c000e003ff8fff

def z1122 : W := mkw 0xc7f6b4d940000000 0x38fed69b28000000 0xe7fff8ffe0000000 0x1cffff1ffc000000

def z1123 : W := mkw 0xdd673ccd567a4e91 0x5bace799aacf49d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z1124 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0xb90000c007fc0ffa 0xf720001800ff81ff

def z1125 : W := mkw 0x0803584d62bc06d8 0x01006b09ac5780db 0x41c7f8ffe7fc0ff8 0xe838ff1ffcff81ff

def z1126 : W := mkw 0xf7feb7fbdd42f921 0xbeffd6ff7ba85f24 0xe7fffffff803f005 0x1cffffffff007e00

def z1127 : W := mkw 0x2018c102a085906a 0x040318205410b20d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z1128 : W := mkw 0x2a99cb26abbdb7fa 0x05533964d577b6ff 0x1e3807001fffffff 0xe3c700e003ffffff

def z1129 : W := mkw 0x452e15cb5402d821 0x08a5c2b96a805b04 0xe7fffffff803f005 0x1cffffffff007e00

def z1130 : W := mkw 0xf7feb7fbdd436900 0xfeffd6ff7ba86d20 0xe7fffffff803f005 0x1cffffffff007e00

def z1131 : W := mkw 0x92f5e8000bef0000 0x525ebd00017de000 0xd1fff80007ff8004 0x1a3fff0000fff000

def z1132 : W := mkw 0x37d086b49d516d82 0x86fa10d693aa2db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z1133 : W := mkw 0xa2f4b238c0000000 0x345e964718000000 0x40fff83ce0000000 0x081fff079c000000

def z1134 : W := mkw 0xd56734dd565a4e91 0xbaace69baacb49d2 0x014738dc06700e00 0x8028e71b80ce01c0

def z1135 : W := mkw 0xe7feb7fbc901b122 0x3cffd6ff79203624 0xfffffffff983f1c7 0x5fffffffff307e38

def z1136 : W := mkw 0x67be97ebc0000000 0x0cf7d2fd78000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z1137 : W := mkw 0x452f05c302089230 0x08a5e0b860411246 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z1138 : W := mkw 0x47ee17fb40000000 0x08fdc2ff68000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z1139 : W := mkw 0x0002104940000000 0x0000420928000000 0x40c7f83fe0000000 0x0818ff07fc000000

def z1140 : W := mkw 0xf7fca7b29d41f922 0xbeff94f653a83f24 0x063807001803f005 0x00c700e003007e00

def z1141 : W := mkw 0x3298cb22a9e5b16a 0x46531964553cb62d 0xfeb8c723f9fff1ff 0x7fd718e47f3ffe3f

def z1142 : W := mkw 0x0025480002ae0000 0x0004a9000055c000 0xd1fff80007ff8004 0x1a3fff0000fff000

def z1143 : W := mkw 0x2290c224a99525ca 0x045218449532a4b9 0x00c0c03ce1f001c0 0x401818079c3e0038

def z1144 : W := mkw 0x0803584d62bf06d8 0x41006b09ac57e0db 0xf9c7f8ffe7ff8ffe 0xff38ff1ffcfff1ff

def z1145 : W := mkw 0x07c2104940000000 0x00f8420928000000 0xe7c7f8ffe0000000 0x1cf8ff1ffc000000

def z1146 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0xfffff8c01fff8e06 0x9fffff1803fff1c0

def z1147 : W := mkw 0x452614c940000000 0x08a4c29928000000 0xe1c7f8ffe0000000 0x1c38ff1ffc000000

def z1148 : W := mkw 0x452e05c31402da31 0x08a5c0b862805b46 0xfe3807c3180ffe3f 0xbfc700f86301ffc7

def z1149 : W := mkw 0xa2d0b238c0000000 0x345a164718000000 0xc1c7f83ce0000000 0x1838ff079c000000

def z1150 : W := mkw 0x97f5ea201fef0000 0x52febd4403fde000 0xf7ffff201fff8004 0x1effffe403fff000

def z1151 : W := mkw 0x9575e8001fef0000 0x52aebd0003fde000 0x517ff8001fff8004 0x0a2fff0003fff000

def z1152 : W := mkw 0x0002104940000000 0x0000420928000000 0x01c7f8fce0000000 0x0038ff1f9c000000

def z1153 : W := mkw 0x000216f940000000 0x000042df28000000 0xe1c7ffffe0000000 0x1c38fffffc000000

def z1154 : W := mkw 0x154004941d506d80 0x82a8009283aa0db0 0xbf4007dc1ff07fc3 0xd7e800fb83fe0ff8

def z1155 : W := mkw 0x97e426b41d526d80 0xd2fc84d683aa4db0 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z1156 : W := mkw 0xa298eb22a9a5b16a 0x54531d645534b62d 0xfeb8ff23f98ff1ff 0x7fd71fe47f31fe3f

def z1157 : W := mkw 0xe7f6b6f9c0000000 0x3cfed6df38000000 0xc7fff8fce0000000 0x18ffff1f9c000000

def z1158 : W := mkw 0x9075e80002ef0000 0x520ebd00005de000 0x407ff800007f8004 0x080fff00000ff000

def z1159 : W := mkw 0x97f5e8001fef6900 0xd2febd0003fded20 0xd7fff8001ffff005 0x1affff0003fffe00

def z1160 : W := mkw 0x0292904940000000 0x0052520928000000 0xe7fff8ffe0000000 0x1cffff1ffc000000

def z1161 : W := mkw 0x97f5e8001fef0000 0x52febd0003fde000 0xfffff8031fff803e 0x3fffff0063fff007

def z1162 : W := mkw 0x683fd94be2af927b 0x0d07fb297c55f24f 0x403ff803e00f803c 0x2807ff007c01f007

def z1163 : W := mkw 0xf7fca7b29d42f921 0xbeff94f653a85f24 0x063807001803f005 0x00c700e003007e00

def z1164 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0x0000000007f00fc0 0xc000000000fe01f8

def z1165 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0xfff8c723fffff1ff 0x7fff18e47ffffe3f

def z1166 : W := mkw 0x0801480422bc06d8 0x01002900845780db 0x00000000067c0e38 0xa000000000cf81c7

def z1167 : W := mkw 0x97f5e8000bef0000 0x52febd00017de000 0xc7fff80001ff8004 0x18ffff00003ff000

def z1168 : W := mkw 0x0290c22029852148 0x005218440530a429 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z1169 : W := mkw 0xa2d2b279c0000000 0x345a564f38000000 0x40c7f83fe0000000 0x0818ff07fc000000

def z1170 : W := mkw 0x400a15cb4000da31 0x080142b968001b46 0xe9c7ffffe0007e3b 0xbd38fffffc000fc7

def z1171 : W := mkw 0x556f05d3164ada31 0x8aade0ba62c95b46 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z1172 : W := mkw 0x2298c322a985b16a 0x045318645530b62d 0x3e380723f98ff1ff 0x67c700e47f31fe3f

def z1173 : W := mkw 0xe07eb15bc0000000 0x3c0fd62b78000000 0x407ff81fe0000000 0x080fff03fc000000

def z1174 : W := mkw 0xe7feb7fbc0000000 0x3cffd6ff78000000 0x07fffffce0000000 0x00ffffff9c000000

def z1175 : W := mkw 0xe7feb7fbc000b122 0x3cffd6ff78001624 0xe7ffffffe0007001 0x1cfffffffc000e00

def z1176 : W := mkw 0xc7feb5cb40000000 0x18ffd6b968000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z1177 : W := mkw 0xe03eb7fbc0000000 0x3c07d6ff78000000 0xe1ffffffe0000000 0x1c3ffffffc000000

def z1178 : W := mkw 0xe7feb7fbc9002100 0x3cffd6ff79200420 0xe7ffffffe18001c0 0x5cfffffffc300038

def z1179 : W := mkw 0x97f5e8003fef0048 0x52febd0007fde009 0xd7fff820ffff81c4 0x5affff041ffff038

def z1180 : W := mkw 0x97f5eeb01fef6900 0xd2febdd603fded20 0xffffff201ffff1c7 0x5fffffe403fffe38

def z1181 : W := mkw 0x480a17ff6010fff9 0x890142ffec021fff 0x280007ffe0007ffb 0xe50000fffc000fff

def z1182 : W := mkw 0xe03eb5dbc0000000 0x3c07d6bb78000000 0x403ff8dfe0000000 0x0807ff1bfc000000

def z1183 : W := mkw 0x452e05c30000da31 0x08a5c0b860001b46 0xff3f07c3180ffe3f 0xbfe7e0f86301ffc7

def z1184 : W := mkw 0xe7feb7fbc0009020 0x3cffd6ff78001204 0xe7fffffff803f005 0x1cffffffff007e00

def z1185 : W := mkw 0x0000000400100480 0x0000000080020090 0xbfc007fc1ff07fc3 0xd7f800ff83fe0ff8

def z1186 : W := mkw 0x080b594b62ac9278 0x01016b296c55924f 0x403ff803e00f803c 0x2807ff007c01f007

def z1187 : W := mkw 0x000a114b40000000 0x0001422968000000 0xe7ffffffe0000000 0x1cfffffffc000000

def z1188 : W := mkw 0x17c006b41d506d80 0x82f800d683aa0db0 0x29c007fc07f07fc3 0xc53800ff80fe0ff8

def z1189 : W := mkw 0x20084322a985b16a 0x040108645530b62d 0xfe380723f98ff1ff 0x7fc700e47f31fe3f

def z1190 : W := mkw 0x32d8c332a9c5b16a 0x865b18665538b62d 0xfeb8c723f98ff1ff 0x7fd718e47f31fe3f

def z1191 : W := mkw 0x400a15cb40000000 0x080142b968000000 0xe1c7ffffe0000000 0x1c38fffffc000000

def z1192 : W := mkw 0xc52f2dc3162ada31 0x58a5e5b862c55b46 0xff3f3fc31e0ffe3f 0xbfe7e7f863c1ffc7

def z1193 : W := mkw 0x97f5a8001f6b0000 0x52feb50003ed6000 0x97ff38001ff38004 0x12ffe70003fe7000

def z1194 : W := mkw 0x0a92d04d699506d8 0x01525a09ad32a0db 0xfeb8c0fff98f8ffe 0xffd7181fff31f1ff

def z1195 : W := mkw 0x452e05c31400d820 0x08a5c0b862801b04 0xff3f07c31e0ffe3f 0xbfe7e0f863c1ffc7

def z1196 : W := mkw 0x0802104d601006d8 0x01004209ac0200db 0xf9c7f8ffe7f00ffa 0xff38ff1ffcfe01ff

def z1197 : W := mkw 0x97f5e8003fef214a 0x52febd0007fde429 0xd7fff8001fff81c4 0x5affff0003fff038

def z1198 : W := mkw 0xe7feb7fbd402d821 0x3cffd6ff7a805b04 0xfffffffffe03fe07 0x9fffffffffc07fc0

def z1199 : W := mkw 0xe7feb7fbc9002100 0x3cffd6ff79200420 0xe7fffffff8007001 0x1cffffffff000e00

def z1200 : W := mkw 0xe7feb7fbc0009231 0x3cffd6ff78001246 0xe7ffffffe0000038 0x3cfffffffc000007

def z1201 : W := mkw 0x600a17fbc0000000 0x2c0142ff78000000 0x6007ffffe0000000 0x0c00fffffc000000

def z1202 : W := mkw 0xe7feb5dbc0000000 0x3cffd6bb78000000 0xc7fff8dfe0000000 0x18ffff1bfc000000

def z1203 : W := mkw 0x080148042bbd06d8 0x010029008577a0db 0x180000001fff8ffe 0xe300000003fff1ff

def z1204 : W := mkw 0x97f5eeb01fef2100 0x52febdd603fde420 0xfffffffc1ffff1c7 0x5fffffff83fffe38

def z1205 : W := mkw 0xe7feb7fbc0029021 0x3cffd6ff78005204 0xe7ffffffe0038004 0x1cfffffffc007000

def z1206 : W := mkw 0x080148043fbffffb 0x0100290087f7ffff 0x180000001fffffff 0xe300000003ffffff

def z1207 : W := mkw 0x0801480422bcdef9 0x0100290084579bdf 0x1800000007fc7ffb 0xe300000000ff8fff

def z1208 : W := mkw 0x050214c954004800 0x00a042992a800900 0xffc7fffffe007e03 0x9ff8ffffffc00fc0

def z1209 : W := mkw 0xe7feb7fbc0030000 0x7cffd6ff78006000 0xe7ffffffe0038004 0x1cfffffffc007000

def z1210 : W := mkw 0x402f0143160ada31 0x0805e02862c15b46 0xfe3f07031e0ffe3f 0xbfc7e0e063c1ffc7

def z1211 : W := mkw 0x400b05c3160ada31 0x080160b862c15b46 0xfe3807c31e0ffe3f 0xbfc700f863c1ffc7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z8]),(0,[z1,z9,z3,z4,z5,z10,z6]),(0,[z1,z2,z3,z4,z11,z5,z6])],[(0,[z12,z2,z3,z13,z4,z5,z6]),(0,[z1,z2,z3,z4,z14,z5,z6]),(0,[z1,z2,z15,z3,z5,z6,z16]),(0,[z1,z2,z3,z4,z5,z17,z16])],[(0,[z1,z2,z18,z3,z4,z5,z19]),(0,[z20,z2,z3,z4,z21,z5,z6]),(0,[z1,z2,z3,z4,z5,z22,z6]),(0,[z23,z1,z2,z3,z24,z4,z5]),(0,[z23,z7,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z25,z6]),(0,[z1,z26,z2,z3,z4,z5,z6]),(0,[z27,z1,z2,z3,z4,z5,z6]),(1,[z1,z9,z3,z4,z5,z28]),(0,[z29,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z30])],[(0,[z31,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z13,z4,z5]),(0,[z23,z1,z2,z3,z4,z32,z5]),(0,[z33,z7,z1,z2,z3,z4,z5]),(0,[z1,z34,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z35,z6]),(0,[z1,z2,z3,z4,z36,z5,z6]),(0,[z1,z2,z3,z4,z5,z37,z6]),(0,[z38,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z39,z5,z6])],[(0,[z40,z1,z2,z3,z4,z5,z6]),(0,[z41,z23,z1,z2,z3,z4,z5]),(0,[z42,z1,z2,z3,z4,z5,z6]),(0,[z43,z1,z2,z15,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z44,z6]),(0,[z45,z1,z46,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z47]),(0,[z1,z2,z3,z4,z5,z6,z48])],[(0,[z23,z1,z2,z3,z49,z4,z5]),(0,[z1,z2,z3,z4,z5,z50,z6]),(0,[z1,z2,z15,z3,z5,z51,z6])],[(0,[z52,z45,z1,z3,z4,z5,z6]),(0,[z53,z1,z3,z54,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z55]),(0,[z1,z2,z3,z4,z56,z5,z6])]],
   [[(0,[z1,z57,z2,z3,z4,z5,z58]),(0,[z59,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z60]),(0,[z7,z1,z2,z61,z3,z4,z5]),(0,[z1,z2,z62,z4,z5,z37,z6])],[(0,[z63,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z54,z4,z5]),(0,[z1,z2,z3,z4,z5,z64,z6]),(0,[z1,z2,z3,z62,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z65,z6])],[(0,[z66,z1,z2,z3,z4,z8,z6]),(0,[z1,z2,z67,z3,z4,z5,z6]),(0,[z1,z2,z3,z68,z4,z5,z6]),(0,[z1,z2,z3,z4,z69,z5,z6])],[(0,[z1,z2,z3,z70,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z51]),(0,[z7,z1,z2,z3,z4,z5,z16]),(0,[z71,z1,z2,z3,z4,z5,z6]),(0,[z72,z1,z2,z3,z4,z5,z17]),(0,[z1,z2,z3,z49,z4,z51,z6])],[(0,[z45,z7,z1,z2,z3,z4,z5]),(0,[z7,z1,z2,z3,z4,z5,z17]),(1,[z1,z2,z3,z4,z5,z73]),(0,[z74,z1,z2,z3,z4,z5,z6]),(0,[z75,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z76,z6])],[(0,[z1,z2,z3,z4,z5,z77,z6]),(0,[z1,z2,z3,z4,z78,z5,z6]),(0,[z1,z2,z3,z4,z5,z79,z6]),(0,[z1,z2,z3,z80,z4,z5,z6])],[(0,[z23,z81,z1,z2,z3,z4,z5]),(0,[z43,z7,z1,z2,z3,z4,z5]),(0,[z7,z1,z2,z3,z4,z82,z5]),(0,[z1,z3,z83,z4,z84,z5,z6]),(0,[z1,z2,z3,z85,z4,z5,z6])]],
   [[(0,[z1,z86,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z87,z5,z8,z6]),(0,[z88,z1,z2,z4,z5,z37,z6])],[(0,[z1,z2,z89,z90,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z91]),(0,[z23,z1,z2,z3,z4,z5,z92]),(0,[z93,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z54,z4,z5,z6]),(0,[z7,z1,z94,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z95,z6]),(0,[z1,z2,z3,z83,z4,z5,z6]),(0,[z1,z2,z3,z4,z10,z51,z6]),(0,[z1,z3,z4,z96,z97,z5,z6]),(0,[z1,z2,z3,z4,z96,z5,z6])],[(0,[z41,z1,z2,z3,z4,z5,z6]),(0,[z98,z1,z99,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z100,z6]),(0,[z1,z2,z3,z4,z101,z5,z6]),(0,[z102,z1,z2,z3,z4,z5,z6]),(0,[z103,z1,z3,z4,z5,z6,z104]),(0,[z88,z1,z2,z4,z56,z5,z6]),(0,[z1,z2,z3,z49,z105,z5,z6])],[(1,[z106,z2,z54,z4,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z6])],[(0,[z103,z7,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z108,z5,z6]),(0,[z109,z1,z2,z3,z4,z5,z6]),(0,[z23,z43,z1,z2,z3,z4,z5]),(0,[z1,z2,z110,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z111,z5,z6])],[(0,[z1,z2,z112,z3,z4,z5,z6]),(0,[z1,z2,z113,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z114,z5,z8]),(0,[z1,z2,z115,z3,z4,z5,z8]),(1,[z1,z2,z3,z4,z116,z6]),(0,[z1,z2,z3,z117,z4,z5,z6]),(0,[z1,z46,z2,z3,z4,z5,z118]),(1,[z1,z2,z3,z4,z5,z119])]],
   [[(1,[z1,z3,z120,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z56,z5]),(0,[z121,z1,z2,z3,z4,z5,z6]),(0,[z1,z122,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z10,z6,z123]),(0,[z1,z94,z2,z3,z4,z82,z6]),(0,[z81,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z124,z5,z6])],[(0,[z1,z2,z3,z125,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z126,z6]),(0,[z1,z2,z3,z4,z127,z5,z6]),(0,[z1,z2,z3,z4,z128,z5,z6]),(0,[z129,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z130,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z131]),(0,[z1,z2,z61,z3,z4,z37,z6])],[(0,[z132,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z133,z6]),(0,[z88,z1,z2,z3,z4,z5,z134]),(0,[z1,z2,z3,z4,z135,z5,z6])],[(0,[z52,z7,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z136,z87,z5]),(0,[z1,z2,z3,z4,z5,z6,z137]),(1,[z1,z2,z3,z138,z5,z6]),(0,[z1,z2,z3,z4,z139,z5,z6]),(0,[z88,z1,z2,z3,z56,z5,z6])],[(0,[z140,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z96,z5,z92])],[(0,[z106,z1,z2,z3,z4,z141,z6]),(0,[z1,z2,z3,z4,z5,z142,z6]),(0,[z1,z2,z3,z4,z143,z5,z6]),(0,[z1,z2,z3,z4,z144,z5,z6]),(0,[z1,z2,z3,z4,z145,z5,z6])],[(0,[z23,z1,z57,z2,z3,z4,z5]),(0,[z146,z1,z2,z3,z49,z4,z6]),(0,[z1,z2,z147,z3,z4,z5,z6]),(0,[z7,z1,z1,z2,z3,z4,z5]),(0,[z1,z148,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z24,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z149]),(0,[z88,z1,z2,z15,z4,z5,z6]),(0,[z1,z2,z3,z4,z150,z5,z6]),(0,[z1,z2,z3,z4,z5,z151,z6])],[(0,[z152,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z153,z3,z4,z5,z6]),(0,[z1,z2,z3,z154,z4,z5,z6]),(0,[z155,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z156,z4,z5,z6]),(0,[z23,z103,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z157]),(0,[z1,z2,z3,z4,z5,z6,z16])],[(0,[z1,z2,z3,z4,z5,z158,z6])],[(0,[z1,z2,z3,z4,z159,z5,z6]),(0,[z160,z1,z2,z3,z4,z5,z6]),(0,[z161,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z162,z5,z6]),(0,[z1,z2,z163,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z5,z28]),(0,[z164,z7,z1,z2,z3,z4,z5]),(0,[z1,z165,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z49,z4,z5,z166])],[(0,[z1,z57,z2,z3,z4,z5,z167]),(0,[z1,z2,z3,z168,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z169,z5]),(0,[z1,z2,z3,z4,z5,z6,z170]),(0,[z171,z1,z2,z3,z4,z5,z6])],[(0,[z172,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z173,z3,z4,z5,z6]),(0,[z7,z146,z1,z2,z3,z4,z5]),(0,[z45,z23,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z174,z5,z6])],[(0,[z23,z40,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z175,z4,z5,z6]),(0,[z176,z1,z2,z4,z21,z5,z6]),(1,[z1,z2,z3,z4,z177,z6])],[(0,[z178,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z179,z6]),(0,[z72,z1,z2,z3,z4,z5,z180])],[(0,[z1,z2,z3,z13,z4,z5,z181]),(0,[z7,z1,z2,z3,z4,z5,z180]),(0,[z1,z46,z3,z4,z5,z10,z6]),(1,[z1,z2,z3,z5,z182,z6])]],
   [[(0,[z88,z12,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z183,z4,z5,z6]),(0,[z1,z2,z3,z13,z5,z6,z16]),(0,[z184,z7,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z92,z104]),(1,[z1,z2,z61,z4,z36,z6]),(0,[z33,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z185,z4,z5,z6]),(0,[z1,z2,z3,z4,z32,z6,z123])],[(0,[z1,z2,z3,z4,z5,z6,z186]),(0,[z1,z2,z3,z4,z5,z187,z6]),(0,[z1,z2,z188,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z169,z5,z6]),(0,[z81,z1,z2,z4,z5,z37,z6]),(0,[z1,z189,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z166]),(0,[z190,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z191,z6]),(0,[z1,z2,z3,z192,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z193,z6])],[(0,[z194,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z195,z6]),(0,[z1,z2,z3,z196,z4,z5,z6]),(0,[z197,z1,z2,z3,z4,z5,z6]),(0,[z1,z198,z2,z3,z4,z5,z6]),(0,[z199,z1,z2,z3,z200,z5,z6])],[(0,[z52,z1,z57,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z201,z6]),(0,[z1,z3,z4,z202,z21,z5,z6]),(0,[z203,z1,z2,z3,z4,z5,z6]),(1,[z204,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z10,z6]),(0,[z1,z2,z3,z4,z205,z5,z6]),(0,[z1,z206,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z207,z6])],[(0,[z1,z2,z3,z4,z5,z208,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z3,z4,z5,z119,z6])],[(0,[z1,z209,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z210]),(0,[z1,z46,z2,z3,z4,z82,z6]),(0,[z1,z2,z3,z4,z5,z211,z6])],[(0,[z1,z2,z3,z212,z4,z5,z6]),(0,[z1,z213,z2,z3,z4,z5,z6]),(0,[z214,z1,z2,z3,z4,z5,z6])]],
   [[(1,[z23,z1,z2,z3,z215,z5]),(0,[z103,z1,z2,z3,z4,z5,z104])],[(0,[z216,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z217,z3,z4,z5,z6]),(0,[z204,z1,z2,z3,z4,z21,z5]),(0,[z1,z2,z3,z4,z5,z218,z6]),(0,[z219,z1,z2,z3,z4,z5,z6]),(0,[z45,z1,z2,z3,z4,z10,z6])],[(0,[z52,z23,z1,z2,z3,z4,z5]),(0,[z45,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z220,z5,z6]),(0,[z221,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z92,z6])],[(0,[z1,z57,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z222,z4,z5,z6]),(0,[z1,z2,z3,z223,z4,z5,z6]),(0,[z1,z224,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z87,z37,z6]),(0,[z225,z23,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z226,z6]),(0,[z1,z2,z3,z49,z4,z36,z6]),(0,[z1,z2,z3,z4,z5,z17,z6]),(0,[z1,z2,z3,z4,z5,z180,z16])],[(0,[z227,z1,z2,z3,z4,z5,z6]),(0,[z109,z7,z1,z2,z3,z4,z5]),(0,[z43,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z228,z3,z4,z5,z6]),(0,[z88,z1,z2,z3,z5,z6,z16]),(0,[z229,z1,z2,z3,z4,z5,z6])],[(0,[z23,z1,z2,z3,z4,z84,z5]),(0,[z1,z2,z3,z4,z230,z5,z6]),(0,[z1,z2,z3,z4,z5,z231,z6]),(0,[z1,z2,z3,z232,z4,z5,z6]),(0,[z1,z2,z3,z233,z4,z5,z6])],[(0,[z234,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z235]),(0,[z1,z2,z3,z138,z4,z5,z6]),(0,[z199,z88,z1,z2,z3,z5,z6]),(1,[z1,z2,z3,z5,z236,z6])],[(0,[z237,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z114,z5]),(0,[z7,z1,z148,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z238,z5,z6]),(0,[z1,z2,z3,z4,z239,z5,z6])]],
   [[(0,[z240,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z5,z241])],[(0,[z1,z2,z3,z4,z5,z242,z6]),(0,[z7,z1,z2,z3,z24,z4,z5]),(0,[z1,z2,z3,z243,z4,z5,z6]),(0,[z199,z1,z2,z3,z4,z5,z16])],[(0,[z23,z1,z244,z2,z3,z4,z5]),(0,[z7,z1,z2,z3,z4,z5,z10]),(0,[z1,z2,z3,z4,z5,z245,z6]),(0,[z1,z246,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z247,z6])],[(1,[z1,z2,z3,z248,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z249]),(0,[z1,z2,z3,z4,z5,z250,z6]),(0,[z1,z2,z3,z4,z5,z6,z180])],[(0,[z66,z1,z2,z3,z4,z87,z6]),(0,[z23,z1,z2,z3,z4,z5,z251]),(0,[z7,z1,z46,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z252,z5,z6]),(0,[z1,z2,z3,z4,z253,z5,z6]),(0,[z199,z1,z2,z15,z3,z5,z6]),(1,[z72,z1,z2,z4,z5,z17]),(1,[z1,z2,z3,z4,z5,z247]),(0,[z1,z2,z3,z254,z4,z5,z6])],[(0,[z255,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z8,z37,z6]),(0,[z7,z1,z2,z3,z49,z4,z5]),(0,[z1,z2,z256,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z257,z5,z6]),(0,[z1,z258,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z259,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z58]),(0,[z7,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z82,z51,z6])],[(0,[z20,z1,z2,z3,z4,z5,z6]),(0,[z184,z23,z1,z2,z3,z4,z5])]],
   [[(0,[z52,z1,z2,z3,z4,z5,z6]),(0,[z40,z57,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z260,z6]),(0,[z1,z2,z3,z4,z177,z5,z6])],[(0,[z1,z2,z3,z261,z4,z5,z6])],[(0,[z1,z57,z2,z3,z4,z108,z6]),(0,[z262,z1,z2,z3,z4,z5,z6]),(0,[z263,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z264,z3,z4,z5,z6]),(0,[z88,z1,z2,z3,z49,z5,z6]),(0,[z1,z2,z61,z3,z4,z5,z6])],[(0,[z265,z1,z2,z3,z54,z4,z5]),(0,[z266,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z267,z4,z5,z6]),(0,[z268,z1,z2,z3,z4,z5,z6]),(0,[z269,z1,z2,z3,z4,z5,z6]),(0,[z270,z1,z2,z3,z4,z5,z6]),(1,[z7,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z271]),(0,[z1,z2,z3,z4,z82,z6,z123]),(0,[z272,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z273,z5,z6]),(1,[z23,z7,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z274,z6]),(0,[z1,z2,z3,z4,z275,z5,z6])],[(0,[z1,z2,z4,z276,z21,z5,z6]),(0,[z12,z1,z2,z3,z13,z5,z6]),(0,[z23,z1,z2,z3,z4,z5,z37]),(0,[z1,z2,z3,z4,z5,z241,z6]),(0,[z199,z7,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z277,z4,z5,z6]),(0,[z1,z2,z3,z4,z36,z10,z6])],[(0,[z164,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z278]),(0,[z103,z1,z2,z3,z4,z245,z6]),(0,[z1,z2,z3,z4,z279,z5,z6]),(0,[z1,z2,z3,z4,z5,z280,z6]),(0,[z1,z2,z281,z4,z5,z6,z180]),(0,[z1,z2,z4,z105,z5,z282,z6]),(0,[z1,z2,z3,z4,z283,z5,z6]),(0,[z1,z2,z3,z4,z97,z5,z6])]],
   [[(0,[z284,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z285,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z251,z6]),(0,[z286,z1,z2,z3,z4,z5,z6]),(0,[z287,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z288,z5,z6]),(0,[z1,z2,z3,z289,z4,z5,z6]),(0,[z1,z2,z281,z3,z4,z5,z17]),(0,[z290,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z200,z4,z5,z16])],[(0,[z7,z1,z2,z3,z4,z105,z5]),(0,[z1,z2,z3,z4,z5,z291,z6]),(0,[z1,z2,z3,z4,z292,z5,z6])],[(0,[z1,z2,z90,z3,z4,z5,z6]),(0,[z1,z2,z3,z293,z4,z5,z6]),(0,[z63,z2,z18,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z294,z5,z6]),(0,[z1,z2,z295,z3,z4,z5,z6]),(0,[z1,z2,z3,z296,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z297,z6]),(1,[z1,z2,z298,z4,z5,z6])],[],[(1,[z1,z2,z3,z299,z4,z6]),(0,[z1,z2,z300,z3,z4,z5,z6])],[(0,[z184,z1,z2,z3,z4,z5,z6]),(0,[z20,z88,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z92,z28]),(0,[z1,z2,z301,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z302,z6]),(0,[z303,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z276,z5,z6]),(0,[z45,z1,z3,z4,z5,z6,z104]),(0,[z1,z2,z3,z4,z5,z17,z28]),(0,[z304,z1,z2,z3,z4,z5,z6])],[(0,[z305,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z202,z5,z6]),(0,[z7,z1,z2,z3,z83,z4,z5]),(1,[z1,z2,z3,z4,z5,z306]),(0,[z1,z2,z3,z307,z4,z5,z6]),(0,[z1,z2,z3,z4,z308,z5,z6]),(0,[z309,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z62,z4,z56,z5,z6])]],
   [[(0,[z310,z1,z2,z3,z4,z5,z6]),(0,[z12,z1,z2,z3,z21,z5,z6]),(0,[z23,z1,z311,z2,z3,z4,z5]),(0,[z312,z7,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z313,z6])],[(0,[z1,z2,z89,z3,z4,z5,z6]),(0,[z1,z2,z314,z3,z4,z5,z6]),(0,[z315,z1,z2,z3,z4,z5,z6]),(0,[z66,z1,z2,z61,z3,z4,z6]),(0,[z1,z99,z2,z3,z4,z5,z6]),(0,[z1,z2,z316,z3,z4,z5,z6])],[(0,[z1,z2,z3,z317,z4,z5,z6]),(0,[z106,z1,z2,z62,z4,z5,z6]),(0,[z1,z2,z3,z248,z4,z5,z6]),(0,[z7,z1,z2,z18,z3,z4,z5]),(0,[z88,z43,z1,z2,z3,z5,z6]),(0,[z1,z318,z2,z3,z4,z5,z6])],[(0,[z20,z1,z2,z15,z3,z5,z6]),(0,[z23,z1,z2,z3,z319,z4,z5]),(0,[z1,z2,z3,z4,z5,z320,z6])],[(0,[z106,z88,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z321,z5,z6]),(1,[z1,z2,z281,z4,z5,z180])],[(0,[z7,z1,z57,z2,z3,z4,z5]),(0,[z106,z2,z3,z54,z4,z5,z6]),(0,[z1,z2,z3,z4,z114,z5,z6]),(0,[z1,z2,z115,z3,z4,z5,z6]),(0,[z23,z98,z1,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z251,z6,z235]),(0,[z1,z2,z3,z4,z5,z6,z322]),(0,[z103,z1,z2,z3,z4,z5,z28]),(0,[z1,z2,z3,z323,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z324,z6]),(0,[z1,z2,z3,z4,z325,z5,z6])],[(0,[z326,z1,z2,z3,z4,z5,z6]),(0,[z327,z1,z2,z3,z4,z5,z6]),(0,[z66,z1,z2,z3,z4,z82,z6]),(0,[z1,z2,z3,z328,z4,z5,z6]),(0,[z329,z1,z2,z3,z4,z5,z6]),(0,[z330,z1,z2,z3,z4,z5,z6])]],
   [[],[(0,[z331,z1,z2,z3,z4,z5,z6]),(1,[z172,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z5,z167]),(0,[z1,z2,z3,z293,z54,z4,z5]),(0,[z1,z2,z3,z332,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z28]),(0,[z1,z2,z3,z4,z32,z96,z5])],[(0,[z1,z2,z3,z333,z4,z5,z6]),(0,[z106,z1,z2,z54,z4,z5,z6]),(0,[z1,z334,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z123])],[(1,[z23,z1,z2,z3,z4,z5]),(0,[z72,z7,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z335,z5,z6]),(0,[z1,z2,z3,z4,z5,z282,z6])],[(0,[z1,z2,z3,z4,z87,z5,z6]),(0,[z7,z7,z1,z2,z3,z4,z5]),(0,[z1,z336,z2,z3,z4,z5,z6]),(0,[z88,z1,z2,z61,z4,z5,z6])],[(0,[z20,z7,z1,z2,z3,z4,z5]),(0,[z199,z23,z1,z2,z3,z4,z5]),(0,[z43,z1,z2,z3,z84,z5,z6]),(0,[z1,z2,z3,z4,z337,z5,z6])],[],[(0,[z338,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z339,z5,z6])]],
   [[(0,[z1,z3,z4,z87,z128,z5,z6])],[(0,[z1,z2,z3,z120,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z340,z6]),(0,[z1,z2,z3,z4,z341,z5,z6]),(0,[z1,z244,z2,z15,z3,z5,z6]),(0,[z1,z2,z3,z49,z4,z5,z247])],[(0,[z1,z2,z3,z4,z5,z342,z6]),(0,[z1,z2,z3,z4,z5,z6,z343]),(1,[z1,z2,z3,z4,z179,z6]),(0,[z1,z2,z3,z248,z54,z5,z6]),(1,[z176,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z8,z6]),(0,[z1,z344,z2,z3,z4,z5,z6]),(0,[z269,z7,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z345,z6])],[(0,[z346,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z347,z3,z4,z5,z6]),(0,[z1,z348,z2,z3,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z51,z6])],[(0,[z1,z2,z3,z4,z349,z5,z6]),(0,[z63,z1,z2,z62,z4,z5,z6]),(0,[z1,z2,z3,z350,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z351])],[(0,[z40,z1,z3,z83,z4,z5,z6]),(0,[z1,z2,z3,z4,z352,z5,z6]),(0,[z66,z33,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z136,z5,z6]),(0,[z1,z2,z3,z4,z82,z36,z6]),(0,[z1,z2,z3,z49,z4,z37,z6]),(0,[z1,z2,z298,z4,z105,z5,z6]),(0,[z1,z94,z2,z3,z4,z5,z16])],[(1,[z1,z2,z3,z4,z5,z353]),(0,[z1,z2,z3,z354,z4,z5,z6]),(0,[z1,z2,z3,z4,z355,z5,z6])],[(0,[z52,z43,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z181,z6]),(0,[z1,z2,z3,z319,z4,z5,z6]),(0,[z356,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z357,z4,z5,z6]),(0,[z1,z2,z4,z36,z5,z37,z6]),(0,[z358,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z49,z105,z6])]],
   [[(0,[z45,z40,z1,z3,z4,z5,z6]),(0,[z1,z2,z359,z3,z4,z5,z6]),(0,[z23,z63,z1,z2,z3,z4,z5]),(0,[z23,z1,z2,z3,z4,z21,z5]),(0,[z360,z1,z2,z3,z4,z5,z6]),(0,[z361,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z51,z6]),(0,[z1,z362,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z363,z6]),(0,[z364,z1,z2,z3,z4,z5,z6])],[(0,[z43,z40,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z58]),(0,[z1,z2,z3,z4,z5,z365,z6])],[(0,[z1,z2,z3,z4,z10,z37,z6]),(0,[z366,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z367,z5,z6]),(0,[z33,z1,z2,z3,z49,z5,z6]),(0,[z199,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z368,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z369,z5,z6])],[(0,[z63,z1,z2,z54,z4,z5,z6]),(0,[z370,z23,z1,z2,z3,z4,z5]),(0,[z1,z2,z371,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z17,z104])],[(0,[z1,z2,z3,z4,z127,z21,z6]),(0,[z23,z1,z9,z2,z3,z4,z5]),(0,[z372,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z373,z6]),(0,[z146,z1,z2,z3,z4,z10,z6]),(0,[z1,z374,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z323,z36,z5,z6]),(0,[z1,z2,z4,z5,z17,z6,z180])],[(0,[z1,z2,z3,z4,z5,z375,z6]),(0,[z1,z2,z3,z4,z376,z5,z6]),(0,[z1,z2,z3,z13,z4,z5,z91]),(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z105,z10,z6]),(0,[z199,z1,z2,z3,z5,z92,z6])]],
   [[(0,[z23,z1,z99,z2,z3,z4,z5]),(0,[z377,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z105,z5,z6]),(0,[z1,z2,z3,z4,z5,z378,z6])],[(0,[z1,z2,z379,z3,z4,z5,z6]),(0,[z1,z2,z3,z380,z4,z5,z6])],[(0,[z72,z23,z1,z2,z3,z4,z5]),(1,[z1,z2,z15,z62,z5,z6])],[(1,[z23,z2,z3,z4,z5,z235]),(0,[z1,z2,z3,z4,z381,z5,z6]),(0,[z1,z2,z15,z3,z62,z5,z6]),(0,[z382,z1,z2,z3,z4,z5,z6]),(0,[z1,z383,z2,z3,z4,z5,z6]),(0,[z1,z2,z384,z3,z4,z5,z6])],[(1,[z203,z1,z2,z3,z4,z6]),(0,[z1,z2,z385,z3,z4,z5,z6]),(0,[z43,z1,z2,z3,z4,z5,z353]),(0,[z1,z2,z3,z4,z386,z5,z6]),(0,[z1,z2,z3,z387,z4,z5,z6])],[(0,[z312,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z138,z24,z5,z6]),(0,[z81,z1,z2,z61,z4,z5,z6]),(0,[z199,z1,z2,z3,z4,z5,z92]),(0,[z1,z2,z3,z4,z5,z388,z6])],[(1,[z1,z2,z3,z4,z5,z19]),(1,[z43,z1,z3,z84,z5,z6]),(0,[z1,z244,z2,z3,z84,z5,z6]),(0,[z88,z1,z244,z2,z3,z5,z6]),(1,[z1,z2,z3,z4,z245,z6]),(0,[z1,z2,z3,z4,z389,z5,z6])],[(1,[z160,z1,z2,z3,z4,z6]),(1,[z265,z1,z2,z3,z4,z5]),(0,[z265,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z281,z3,z4,z5]),(0,[z1,z2,z3,z390,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z104]),(0,[z1,z2,z3,z391,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z392])]],
   [[(1,[z1,z2,z3,z4,z108,z6]),(0,[z393,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z21,z5,z6]),(0,[z1,z2,z3,z4,z394,z5,z6])],[(0,[z1,z2,z395,z3,z4,z5,z6]),(0,[z98,z1,z2,z3,z4,z5,z73]),(0,[z396,z1,z2,z3,z4,z5,z6])],[(0,[z370,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z299,z54,z4,z6]),(0,[z1,z2,z3,z4,z397,z5,z6]),(0,[z23,z1,z2,z3,z4,z87,z5]),(0,[z398,z1,z2,z3,z4,z5,z6]),(0,[z81,z1,z2,z3,z4,z36,z6]),(0,[z1,z2,z3,z200,z4,z5,z6])],[(0,[z1,z2,z399,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z306])],[(0,[z1,z2,z3,z4,z36,z8,z6]),(0,[z1,z99,z2,z24,z4,z5,z6]),(0,[z1,z2,z3,z4,z400,z5,z6]),(0,[z88,z1,z2,z3,z5,z51,z6]),(0,[z1,z2,z3,z5,z17,z236,z6])],[(0,[z7,z1,z2,z3,z13,z4,z5]),(1,[z1,z2,z115,z3,z4,z5]),(0,[z7,z1,z2,z3,z4,z32,z5]),(0,[z1,z2,z3,z4,z5,z6,z401]),(0,[z1,z2,z3,z4,z5,z28,z16]),(0,[z402,z1,z2,z3,z4,z5,z6])],[(0,[z2,z18,z3,z54,z4,z5,z6]),(0,[z1,z2,z18,z3,z4,z5,z126]),(0,[z1,z2,z403,z3,z4,z5,z6]),(0,[z1,z404,z2,z3,z4,z5,z6])],[(0,[z40,z1,z3,z4,z5,z10,z6]),(0,[z43,z1,z244,z3,z4,z5,z6]),(0,[z405,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z406])]],
   [[(0,[z1,z2,z3,z4,z407,z5,z6]),(0,[z203,z1,z2,z3,z4,z21,z6]),(0,[z129,z1,z3,z4,z87,z5,z6]),(0,[z23,z1,z2,z3,z285,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z408]),(0,[z409,z1,z2,z3,z4,z5,z6]),(0,[z72,z1,z2,z3,z4,z5,z6])],[(0,[z410,z1,z2,z3,z4,z5,z6])],[(0,[z72,z1,z2,z281,z4,z5,z6])],[(0,[z66,z2,z3,z4,z5,z8,z6]),(0,[z23,z1,z2,z3,z200,z4,z5]),(0,[z98,z1,z2,z3,z4,z116,z6]),(0,[z45,z1,z3,z4,z82,z5,z6]),(0,[z1,z2,z3,z4,z411,z5,z6]),(0,[z1,z412,z2,z3,z4,z5,z6])],[(0,[z23,z1,z2,z90,z3,z4,z5]),(1,[z1,z2,z3,z4,z5,z134]),(0,[z1,z2,z413,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z414,z5,z6]),(0,[z1,z2,z3,z415,z4,z5,z6])],[(0,[z66,z1,z2,z3,z49,z4,z6]),(0,[z1,z2,z3,z416,z4,z5,z6])],[(0,[z1,z2,z3,z4,z417,z5,z6]),(0,[z418,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z419,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z420,z6]),(0,[z1,z9,z2,z3,z4,z5,z6]),(0,[z1,z94,z2,z3,z4,z32,z6]),(0,[z421,z1,z2,z3,z4,z5,z6])],[(0,[z20,z12,z2,z3,z4,z5,z6]),(0,[z1,z422,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z423,z5,z6]),(0,[z1,z2,z3,z4,z5,z424,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z425,z6]),(0,[z1,z2,z426,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z427,z5,z6]),(0,[z1,z2,z3,z4,z5,z428,z6])],[(0,[z429,z1,z2,z3,z4,z5,z6]),(0,[z43,z1,z2,z3,z83,z5,z6]),(0,[z1,z2,z15,z3,z4,z5,z6]),(0,[z430,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z431,z4,z5,z6])],[(0,[z43,z1,z2,z3,z4,z145,z6]),(0,[z1,z2,z432,z3,z4,z5,z6])],[(0,[z1,z433,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z434,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z92]),(0,[z1,z2,z3,z4,z5,z6,z104]),(0,[z435,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z436,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z104,z123]),(0,[z437,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z438,z6]),(0,[z1,z2,z3,z49,z4,z105,z6])],[(0,[z204,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z128,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z235]),(0,[z439,z7,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z440]),(0,[z1,z2,z441,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z442,z6]),(0,[z1,z2,z3,z4,z5,z443,z6])],[(1,[z1,z2,z3,z4,z141,z6]),(0,[z1,z2,z444,z3,z4,z5,z6]),(0,[z23,z88,z1,z2,z3,z4,z5]),(0,[z7,z2,z3,z4,z5,z251,z6]),(0,[z1,z2,z3,z4,z5,z6,z445]),(0,[z1,z2,z3,z4,z5,z6,z446]),(0,[z1,z2,z3,z4,z447,z5,z6]),(0,[z1,z2,z3,z49,z4,z5,z6])],[(1,[z53,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z448,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z449,z6])]],
   [[(1,[z450,z1,z2,z3,z5,z6]),(1,[z63,z2,z18,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z451,z6]),(0,[z1,z244,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z452,z5,z6]),(1,[z1,z2,z3,z4,z5,z118]),(1,[z103,z1,z3,z4,z5,z104])],[(0,[z1,z453,z2,z3,z4,z5,z6]),(0,[z98,z1,z2,z3,z4,z177,z6])],[(0,[z52,z2,z90,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z5,z16]),(0,[z98,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z353]),(0,[z454,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z455,z6])],[(0,[z456,z23,z1,z2,z3,z4,z5]),(0,[z23,z1,z2,z3,z4,z5,z17]),(0,[z1,z2,z3,z4,z5,z457,z6]),(0,[z458,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z459,z5,z6]),(0,[z12,z1,z2,z15,z3,z5,z6]),(0,[z23,z1,z2,z15,z3,z4,z5]),(0,[z1,z2,z3,z460,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z461,z6])],[(0,[z1,z2,z3,z462,z4,z21,z5]),(0,[z23,z1,z2,z3,z4,z82,z5]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z3,z4,z5,z73,z6]),(0,[z1,z2,z463,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z464,z6])],[(0,[z43,z1,z2,z3,z4,z449,z6]),(0,[z43,z1,z3,z4,z84,z5,z6]),(0,[z1,z2,z3,z4,z465,z5,z6]),(0,[z1,z94,z2,z3,z4,z10,z6]),(0,[z1,z2,z61,z4,z36,z5,z6]),(0,[z1,z2,z3,z4,z466,z5,z6]),(0,[z1,z2,z3,z4,z96,z6,z123])],[(0,[z467,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z319,z5,z6]),(0,[z1,z2,z3,z4,z82,z37,z6]),(0,[z1,z2,z3,z468,z4,z5,z6]),(0,[z469,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z470,z6]),(0,[z471,z1,z2,z3,z4,z5,z6]),(0,[z1,z94,z2,z3,z4,z5,z6])]],
   [[(0,[z23,z1,z2,z3,z4,z215,z5]),(0,[z472,z23,z1,z2,z3,z4,z5]),(0,[z23,z1,z94,z2,z3,z4,z5]),(0,[z1,z2,z3,z473,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z28,z180])],[(0,[z474,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z136,z5]),(0,[z1,z2,z475,z3,z4,z5,z6]),(0,[z1,z99,z2,z385,z4,z5,z6]),(0,[z1,z476,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z477,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z478]),(0,[z1,z2,z3,z4,z479,z5,z6]),(0,[z1,z480,z2,z3,z4,z5,z6]),(0,[z481,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z482,z6]),(0,[z1,z483,z2,z3,z4,z5,z6])],[(0,[z23,z1,z2,z3,z215,z5,z6]),(0,[z1,z2,z3,z4,z5,z484,z6]),(0,[z1,z2,z3,z4,z485,z5,z6])],[(0,[z486,z1,z2,z3,z4,z5,z6]),(0,[z23,z2,z3,z4,z5,z6,z235]),(0,[z1,z2,z3,z4,z5,z487,z6]),(0,[z1,z2,z61,z62,z4,z5,z6])],[(0,[z40,z1,z90,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z181]),(0,[z488,z1,z2,z3,z4,z5,z6]),(0,[z489,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z96,z5,z16]),(0,[z1,z490,z2,z3,z4,z5,z6])],[(0,[z106,z1,z2,z18,z4,z5,z6]),(0,[z160,z1,z2,z3,z54,z4,z6]),(0,[z1,z2,z3,z4,z5,z180,z104]),(0,[z1,z2,z3,z4,z491,z5,z6]),(0,[z1,z2,z492,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z493,z6])],[(0,[z7,z40,z1,z2,z3,z4,z5]),(0,[z7,z1,z2,z3,z4,z21,z5]),(0,[z1,z2,z3,z4,z494,z5,z6]),(0,[z495,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z52,z1,z3,z83,z4,z5,z6]),(0,[z176,z1,z2,z3,z4,z5,z6]),(0,[z496,z23,z1,z2,z3,z4,z5]),(0,[z497,z1,z2,z3,z4,z5,z6]),(0,[z498,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z293,z4,z5]),(0,[z456,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z499,z4,z5,z6]),(0,[z1,z2,z3,z4,z500,z5,z6]),(0,[z1,z2,z3,z4,z501,z5,z6]),(0,[z1,z94,z2,z3,z4,z5,z92])],[(0,[z1,z2,z3,z4,z5,z6,z19]),(0,[z1,z244,z2,z3,z83,z5,z6])],[(0,[z502,z1,z2,z3,z4,z5,z6]),(0,[z503,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z504]),(0,[z23,z1,z1,z2,z3,z4,z5]),(0,[z1,z2,z505,z3,z4,z5,z6]),(0,[z103,z1,z2,z3,z4,z447,z6]),(0,[z1,z2,z3,z4,z5,z506,z6]),(0,[z1,z2,z3,z4,z5,z507,z6]),(0,[z508,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z32,z5,z6])],[(0,[z509,z23,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z6,z510]),(0,[z1,z2,z3,z4,z511,z5,z6]),(0,[z1,z46,z2,z3,z4,z5,z149]),(0,[z512,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z281,z3,z4,z5,z180]),(0,[z33,z1,z2,z3,z5,z51,z6]),(0,[z1,z2,z3,z513,z4,z5,z6])],[(0,[z52,z98,z1,z3,z4,z5,z6]),(0,[z472,z1,z2,z3,z4,z5,z6])],[(0,[z53,z1,z2,z3,z4,z5,z6]),(0,[z514,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z16,z104]),(0,[z1,z2,z3,z4,z5,z515,z6])],[(0,[z1,z2,z3,z516,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z517,z6]),(0,[z518,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z182,z6])],[(0,[z23,z146,z1,z2,z3,z4,z5]),(0,[z1,z2,z519,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z520,z6]),(1,[z1,z2,z3,z4,z335,z6]),(0,[z155,z1,z2,z3,z5,z17,z6])],[(0,[z1,z2,z521,z3,z4,z5,z6]),(0,[z1,z2,z3,z522,z4,z5,z6]),(0,[z523,z1,z2,z3,z4,z5,z6]),(0,[z524,z1,z2,z3,z4,z5,z6])],[(0,[z525,z1,z2,z3,z4,z5,z6])],[(0,[z526,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z36,z87,z6]),(0,[z23,z1,z2,z3,z62,z4,z5]),(0,[z23,z1,z2,z3,z4,z5,z180]),(0,[z1,z2,z3,z4,z527,z5,z6]),(0,[z1,z46,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z28,z6,z104]),(0,[z88,z1,z2,z3,z4,z5,z119]),(1,[z199,z1,z2,z3,z5,z92])],[(0,[z496,z1,z2,z3,z4,z5,z6]),(0,[z81,z146,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z528,z4,z5,z6])],[(0,[z1,z2,z3,z4,z529,z5,z6]),(0,[z1,z2,z3,z4,z5,z530,z6]),(1,[z129,z1,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z84,z5]),(0,[z1,z2,z3,z4,z5,z531,z6]),(0,[z1,z532,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z533,z6])]],
   [[(0,[z63,z1,z2,z18,z4,z5,z6]),(0,[z1,z2,z534,z3,z4,z5,z6]),(0,[z23,z1,z2,z188,z3,z4,z5]),(0,[z98,z7,z1,z2,z3,z4,z5]),(0,[z45,z1,z9,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z134]),(0,[z535,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z536,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z537]),(0,[z66,z7,z1,z2,z3,z4,z5]),(1,[z45,z1,z3,z4,z82,z6]),(0,[z1,z2,z3,z4,z5,z6,z123])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z439,z1,z2,z3,z4,z5,z6]),(0,[z1,z538,z2,z3,z4,z5,z6]),(0,[z539,z1,z2,z3,z4,z5,z6])],[(0,[z540,z1,z2,z3,z4,z5,z6]),(0,[z509,z1,z2,z3,z4,z5,z6]),(0,[z541,z7,z1,z2,z3,z4,z5]),(0,[z542,z1,z2,z3,z4,z5,z6]),(0,[z45,z1,z2,z3,z4,z82,z6]),(0,[z1,z94,z2,z3,z4,z5,z123])],[(0,[z543,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z544,z6]),(0,[z7,z1,z244,z2,z3,z4,z5]),(0,[z1,z2,z545,z3,z4,z5,z6]),(0,[z1,z546,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z200,z5,z16])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(1,[z155,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z547]),(0,[z1,z3,z120,z54,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z251]),(0,[z548,z1,z2,z3,z4,z5,z6])],[(0,[z1,z549,z2,z3,z4,z5,z6]),(1,[z410,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z550,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z551,z6])]],
   [[(0,[z103,z1,z9,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z236,z6]),(1,[z1,z383,z3,z4,z5,z6])],[(0,[z23,z1,z2,z3,z4,z36,z5])],[(0,[z52,z1,z3,z4,z5,z10,z6]),(0,[z1,z57,z2,z3,z4,z544,z6]),(0,[z7,z1,z2,z3,z200,z4,z5]),(0,[z1,z552,z2,z3,z4,z5,z6]),(0,[z1,z2,z553,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z166])],[(0,[z7,z1,z2,z90,z3,z4,z5]),(1,[z1,z2,z89,z3,z4,z5]),(0,[z1,z2,z3,z4,z554,z5,z6]),(0,[z98,z1,z2,z3,z4,z5,z306]),(0,[z43,z1,z2,z3,z4,z5,z551]),(0,[z1,z2,z3,z4,z555,z5,z6]),(0,[z1,z2,z556,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z557,z5,z6])],[(0,[z106,z63,z2,z3,z4,z5,z6]),(0,[z558,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z462,z4,z5]),(0,[z23,z1,z2,z3,z4,z5,z235]),(0,[z23,z1,z2,z3,z4,z96,z5]),(0,[z1,z2,z3,z559,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z118]),(0,[z1,z2,z281,z3,z4,z5,z6])],[(0,[z23,z1,z2,z385,z3,z4,z5]),(0,[z1,z2,z3,z560,z4,z5,z6]),(0,[z98,z1,z2,z24,z4,z5,z6]),(0,[z1,z2,z3,z4,z561,z5,z6])],[(0,[z57,z2,z90,z3,z4,z5,z6]),(0,[z2,z3,z13,z4,z21,z5,z6]),(0,[z33,z146,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z562,z4,z5,z6]),(0,[z1,z2,z3,z4,z82,z105,z6]),(0,[z563,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z92,z17]),(0,[z1,z564,z2,z3,z4,z5,z6])],[(0,[z52,z1,z385,z3,z4,z5,z6]),(0,[z565,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z145,z6]),(0,[z1,z3,z4,z5,z10,z6,z104]),(0,[z1,z9,z2,z3,z4,z5,z104]),(0,[z1,z2,z3,z4,z32,z5,z28]),(0,[z566,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z567,z6]),(0,[z23,z1,z2,z3,z4,z5,z10]),(0,[z7,z1,z2,z3,z4,z5,z37]),(0,[z410,z1,z2,z3,z24,z5,z6]),(0,[z1,z2,z3,z4,z82,z5,z6]),(1,[z1,z2,z3,z323,z5,z6]),(0,[z72,z1,z2,z4,z5,z17,z6])],[(0,[z52,z40,z2,z3,z4,z5,z6]),(0,[z1,z568,z2,z3,z4,z5,z6]),(0,[z1,z2,z569,z3,z4,z5,z6])],[(0,[z20,z1,z2,z3,z13,z5,z6]),(0,[z23,z1,z46,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z215,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z570]),(0,[z1,z2,z3,z4,z5,z571,z6]),(0,[z1,z2,z3,z4,z5,z572,z6]),(0,[z1,z2,z573,z3,z4,z5,z6])],[(0,[z12,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z574,z5,z6])],[(1,[z1,z2,z4,z276,z5,z6]),(0,[z23,z1,z2,z3,z4,z5,z6]),(0,[z1,z575,z2,z3,z4,z5,z6])],[(0,[z576,z1,z2,z3,z4,z5,z6]),(0,[z577,z1,z2,z3,z4,z5,z6]),(0,[z578,z1,z2,z3,z4,z5,z6]),(0,[z1,z579,z2,z3,z4,z5,z6])],[(1,[z1,z244,z3,z83,z5,z6]),(0,[z1,z9,z3,z4,z5,z28,z6])],[(0,[z40,z1,z385,z3,z4,z5,z6]),(0,[z1,z311,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z580,z5,z6]),(1,[z33,z1,z2,z3,z51,z6]),(0,[z1,z2,z3,z200,z4,z5,z92])]],
   [[(0,[z98,z40,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z581,z6]),(0,[z66,z23,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z438,z6]),(0,[z1,z2,z3,z582,z4,z5,z6])],[(0,[z23,z1,z2,z3,z4,z5,z8]),(0,[z1,z2,z583,z3,z4,z5,z6])],[(0,[z7,z1,z2,z3,z4,z500,z5]),(0,[z1,z2,z3,z4,z5,z584,z6]),(0,[z1,z2,z15,z3,z4,z335,z6]),(0,[z585,z1,z2,z3,z4,z5,z6])],[(0,[z7,z1,z2,z15,z3,z4,z5]),(0,[z1,z2,z3,z586,z4,z5,z6]),(0,[z1,z2,z3,z587,z4,z5,z6]),(1,[z1,z2,z3,z4,z449,z6]),(0,[z588,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z28,z123]),(0,[z1,z2,z3,z4,z5,z6,z589]),(0,[z1,z2,z3,z4,z590,z5,z6])],[(0,[z1,z2,z3,z4,z141,z5,z6]),(0,[z1,z2,z3,z4,z5,z591,z6]),(0,[z20,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z592,z5,z6]),(0,[z467,z23,z1,z2,z3,z4,z5]),(0,[z1,z2,z15,z3,z49,z5,z6]),(0,[z1,z593,z2,z3,z4,z5,z6])],[(0,[z1,z594,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z595,z6]),(0,[z1,z2,z596,z3,z4,z5,z6]),(0,[z597,z1,z2,z3,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z36,z6]),(1,[z1,z94,z2,z3,z4,z32])],[(0,[z1,z2,z3,z4,z598,z5,z6]),(0,[z1,z2,z3,z4,z87,z5,z55]),(0,[z1,z599,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z600,z4,z5,z6])],[(0,[z23,z1,z2,z601,z3,z4,z5]),(0,[z23,z1,z2,z3,z4,z105,z5]),(0,[z602,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z603])]],
   [[(1,[z52,z90,z3,z4,z5,z6]),(0,[z1,z2,z604,z3,z4,z5,z6]),(0,[z1,z99,z385,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z605,z5,z6]),(0,[z606,z1,z2,z3,z4,z5,z6]),(0,[z607,z1,z2,z3,z4,z5,z6]),(0,[z1,z608,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z609,z6]),(0,[z1,z2,z3,z4,z5,z610,z6]),(0,[z611,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z127,z6]),(0,[z66,z81,z1,z2,z3,z4,z6]),(0,[z1,z2,z612,z3,z4,z5,z6]),(0,[z540,z7,z1,z2,z3,z4,z5]),(0,[z613,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z84,z5,z6]),(0,[z614,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z615,z4,z5,z6]),(1,[z1,z2,z4,z5,z282,z6])],[(0,[z1,z2,z616,z3,z4,z5,z6]),(0,[z1,z2,z3,z617,z4,z5,z6]),(0,[z618,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z61,z3,z4,z5]),(0,[z1,z2,z619,z3,z4,z5,z6])],[(0,[z1,z2,z620,z3,z4,z5,z6]),(0,[z106,z7,z1,z2,z3,z4,z5]),(0,[z23,z1,z2,z3,z54,z4,z5]),(0,[z146,z2,z3,z4,z87,z5,z6]),(0,[z1,z2,z621,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z447,z6]),(0,[z1,z383,z3,z4,z96,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z622])],[(0,[z1,z2,z3,z4,z5,z167,z6]),(0,[z66,z1,z2,z3,z4,z10,z6]),(1,[z146,z2,z3,z4,z87,z6]),(0,[z146,z1,z2,z3,z4,z87,z6]),(0,[z23,z1,z2,z3,z83,z4,z5]),(0,[z23,z1,z2,z3,z4,z5,z51]),(0,[z1,z623,z2,z3,z4,z5,z6]),(0,[z1,z624,z2,z3,z4,z5,z6])],[(1,[z40,z57,z3,z4,z5,z6]),(0,[z66,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z625,z5,z6]),(0,[z1,z2,z3,z4,z626,z5,z6]),(0,[z1,z94,z2,z3,z4,z32,z5])],[(0,[z1,z2,z3,z4,z627,z5,z6]),(0,[z628,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z82,z5,z10,z6])]],
   [[(0,[z52,z1,z90,z3,z4,z5,z6]),(0,[z541,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z18,z3,z4,z5]),(0,[z629,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z92,z180]),(0,[z1,z2,z630,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z92,z6,z16])],[(0,[z1,z2,z3,z4,z5,z631,z6])],[(0,[z88,z7,z1,z2,z3,z4,z5]),(0,[z98,z1,z2,z385,z4,z5,z6]),(0,[z632,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z633,z3,z4,z5,z6]),(1,[z81,z1,z2,z4,z37,z6]),(0,[z1,z634,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z202,z5,z6]),(1,[z1,z2,z3,z4,z5,z55]),(0,[z1,z2,z3,z4,z5,z116,z6])],[(0,[z66,z146,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z5,z291]),(1,[z7,z2,z3,z4,z5,z251]),(0,[z635,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z636,z6])],[(0,[z1,z2,z3,z4,z637,z5,z6]),(0,[z1,z2,z3,z4,z32,z5,z104])],[(0,[z1,z2,z3,z4,z5,z638,z6])],[(0,[z1,z2,z3,z4,z639,z5,z6]),(0,[z640,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z641])]],
   [[(0,[z23,z1,z2,z3,z4,z5,z123]),(0,[z1,z2,z3,z4,z642,z5,z6]),(0,[z1,z2,z3,z36,z5,z182,z6])],[(0,[z12,z7,z1,z2,z3,z4,z5]),(0,[z23,z1,z2,z3,z4,z56,z5]),(0,[z1,z2,z3,z4,z643,z5,z6]),(1,[z88,z1,z2,z56,z5,z6])],[(0,[z7,z63,z1,z2,z3,z4,z5]),(0,[z23,z7,z1,z2,z3,z4,z5]),(0,[z644,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z645]),(0,[z1,z2,z646,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z647,z6]),(0,[z1,z2,z3,z4,z648,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z649]),(1,[z23,z1,z2,z3,z319,z5]),(0,[z650,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z15,z62,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z105,z6])],[(0,[z172,z1,z2,z90,z3,z4,z5]),(0,[z1,z2,z3,z21,z5,z6,z16]),(0,[z7,z1,z2,z3,z62,z4,z5]),(0,[z1,z2,z3,z651,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z28])],[(0,[z1,z2,z3,z4,z652,z5,z6]),(1,[z1,z2,z3,z4,z5,z91]),(0,[z7,z1,z2,z3,z4,z143,z5]),(0,[z1,z2,z3,z105,z5,z51,z6])],[(0,[z23,z33,z1,z2,z3,z4,z5]),(0,[z1,z653,z2,z3,z4,z5,z6])],[(0,[z450,z1,z2,z3,z4,z5,z6]),(0,[z146,z1,z2,z3,z4,z8,z6]),(0,[z7,z1,z9,z2,z3,z4,z5]),(0,[z1,z2,z654,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z655]),(0,[z1,z2,z61,z3,z4,z36,z6]),(0,[z1,z2,z3,z4,z656,z5,z6])]],
   [[(1,[z237,z1,z3,z4,z5,z6]),(1,[z66,z2,z3,z4,z8,z6]),(0,[z1,z2,z15,z3,z56,z5,z6]),(0,[z1,z2,z15,z3,z4,z438,z6]),(0,[z1,z2,z298,z3,z4,z5,z6])],[(0,[z88,z1,z2,z3,z62,z5,z6])],[(0,[z106,z23,z1,z2,z3,z4,z5]),(0,[z146,z1,z2,z61,z3,z4,z6]),(0,[z7,z1,z99,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z657,z5,z6]),(1,[z1,z2,z3,z4,z96,z123])],[(0,[z1,z2,z3,z4,z5,z658,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z2,z3,z4,z659,z5,z6]),(0,[z1,z2,z660,z3,z4,z5,z6]),(0,[z1,z661,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z96,z5,z123])],[(0,[z23,z12,z1,z2,z3,z4,z5]),(0,[z1,z2,z662,z3,z4,z5,z6]),(0,[z663,z1,z2,z3,z4,z5,z6])],[(0,[z7,z1,z2,z3,z390,z4,z5]),(0,[z1,z2,z3,z4,z5,z664,z6])],[(0,[z199,z1,z2,z3,z13,z5,z6]),(0,[z1,z2,z3,z665,z4,z5,z6]),(0,[z666,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z667]),(0,[z1,z2,z668,z3,z4,z5,z6])],[(0,[z669,z1,z2,z3,z4,z5,z6]),(0,[z23,z20,z1,z2,z3,z4,z5]),(0,[z1,z46,z2,z3,z4,z10,z6]),(0,[z81,z1,z2,z3,z4,z37,z6])]],
   [[(1,[z1,z2,z3,z4,z544,z6]),(0,[z1,z670,z2,z3,z4,z5,z6]),(0,[z146,z1,z2,z3,z4,z82,z6]),(0,[z7,z1,z2,z3,z4,z36,z5]),(1,[z1,z2,z3,z4,z5,z551]),(0,[z1,z244,z3,z83,z4,z5,z6]),(0,[z1,z671,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z672,z6]),(0,[z1,z673,z2,z3,z4,z5,z6])],[(0,[z40,z1,z57,z3,z4,z5,z6]),(0,[z106,z1,z2,z3,z4,z179,z6]),(0,[z1,z2,z3,z462,z4,z5,z6]),(0,[z1,z2,z601,z3,z4,z5,z6]),(0,[z7,z1,z2,z281,z3,z4,z5]),(0,[z1,z2,z3,z4,z674,z5,z6])],[(0,[z1,z675,z2,z3,z4,z5,z6]),(0,[z1,z676,z2,z3,z4,z5,z6]),(0,[z88,z63,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z677,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z126]),(0,[z1,z2,z3,z4,z5,z28,z6]),(0,[z1,z2,z3,z200,z5,z6,z16])],[(0,[z1,z678,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z679,z5,z6]),(0,[z1,z2,z3,z13,z4,z5,z6]),(0,[z81,z7,z1,z2,z3,z4,z5]),(0,[z7,z1,z2,z3,z4,z96,z5]),(0,[z1,z680,z2,z3,z4,z5,z6]),(0,[z681,z1,z2,z3,z4,z5,z6]),(0,[z1,z682,z2,z3,z4,z5,z6])],[(0,[z7,z1,z2,z3,z4,z87,z5]),(0,[z7,z1,z2,z385,z3,z4,z5]),(0,[z683,z1,z2,z3,z4,z5,z6])],[(0,[z1,z684,z2,z3,z4,z5,z6]),(0,[z1,z2,z18,z3,z4,z5,z6]),(0,[z685,z1,z2,z3,z4,z5,z6]),(0,[z686,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z687,z4,z5,z6]),(0,[z1,z688,z2,z3,z4,z5,z6]),(0,[z1,z2,z689,z3,z4,z5,z6])],[(0,[z450,z1,z2,z3,z54,z5,z6]),(0,[z140,z7,z1,z2,z3,z4,z5]),(0,[z103,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z106,z1,z2,z3,z4,z5,z6]),(0,[z199,z1,z2,z3,z21,z5,z6]),(0,[z7,z1,z2,z545,z3,z4,z5]),(1,[z1,z46,z3,z4,z10,z6]),(0,[z690,z1,z2,z3,z4,z5,z6])],[(0,[z23,z23,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z319,z5,z6]),(0,[z1,z2,z3,z4,z691,z5,z6]),(0,[z1,z2,z692,z3,z4,z5,z6])],[(0,[z1,z2,z693,z3,z4,z5,z6]),(0,[z7,z1,z2,z621,z3,z4,z5]),(1,[z98,z1,z24,z4,z5,z6]),(0,[z1,z2,z3,z4,z694,z5,z6])],[(0,[z1,z2,z695,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z696]),(0,[z1,z94,z2,z3,z4,z96,z6])],[(0,[z1,z2,z697,z3,z4,z5,z6]),(0,[z698,z1,z2,z3,z4,z5,z6]),(0,[z237,z1,z3,z4,z21,z5,z6]),(1,[z1,z2,z3,z215,z5,z6]),(0,[z23,z1,z2,z3,z4,z5,z104])],[(0,[z225,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z299,z4,z5,z6]),(1,[z20,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z5,z699,z6]),(0,[z1,z2,z3,z4,z700,z5,z6]),(0,[z98,z1,z3,z24,z4,z5,z6]),(0,[z1,z385,z3,z24,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z701]),(0,[z702,z1,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z97,z5,z6])],[(0,[z1,z2,z3,z4,z703,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z704]),(0,[z7,z1,z2,z3,z560,z4,z5]),(0,[z1,z2,z3,z4,z5,z149,z6]),(0,[z88,z1,z2,z3,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z37,z6]),(0,[z705,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z706,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z707,z5,z6]),(0,[z1,z2,z3,z4,z708,z6]),(0,[z312,z1,z2,z3,z4,z291]),(0,[z709,z1,z2,z3,z5,z6])],[(0,[z106,z7,z2,z54,z4,z5]),(0,[z23,z471,z2,z3,z4,z5]),(0,[z7,z1,z2,z3,z4,z710]),(0,[z1,z2,z3,z4,z5,z711]),(0,[z1,z3,z712,z4,z5,z6]),(0,[z1,z3,z4,z10,z6,z118]),(0,[z81,z1,z2,z4,z37,z6])],[(0,[z1,z2,z3,z4,z5,z713]),(0,[z714,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z715,z6]),(0,[z1,z3,z4,z716,z5,z6]),(1,[z1,z2,z3,z717,z6])],[(0,[z1,z2,z718,z4,z5,z6]),(0,[z1,z719,z3,z4,z5,z6]),(0,[z720,z1,z2,z4,z5,z6]),(0,[z721,z1,z2,z3,z4,z5]),(0,[z1,z2,z62,z5,z280,z6]),(0,[z1,z2,z4,z5,z722,z6])],[(0,[z176,z203,z1,z2,z4,z6]),(0,[z1,z2,z723,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z724]),(0,[z1,z2,z3,z4,z725,z5])],[(0,[z1,z2,z3,z726,z5,z6]),(0,[z23,z1,z2,z3,z4,z544]),(0,[z1,z2,z3,z4,z5,z727]),(0,[z7,z1,z2,z3,z4,z245]),(0,[z728,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z729]),(0,[z1,z3,z4,z730,z5,z6])],[(0,[z129,z1,z3,z4,z136,z5]),(0,[z1,z2,z3,z4,z5,z731]),(0,[z1,z2,z62,z4,z438,z6])],[(0,[z1,z2,z3,z4,z544,z167]),(0,[z160,z7,z1,z2,z3,z4]),(0,[z1,z732,z3,z4,z5,z6]),(0,[z20,z682,z2,z3,z5,z6]),(0,[z1,z2,z733,z3,z4,z5]),(0,[z1,z2,z281,z4,z5,z734])]],
   [[(0,[z1,z2,z3,z4,z735,z6]),(0,[z88,z1,z2,z4,z438,z6])],[(0,[z1,z2,z736,z3,z4,z5]),(0,[z1,z3,z4,z376,z10,z6]),(0,[z7,z1,z2,z3,z4,z108]),(0,[z1,z2,z3,z4,z710,z6]),(0,[z1,z2,z3,z4,z737,z6]),(0,[z23,z20,z2,z3,z21,z5]),(0,[z738,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z177,z6]),(0,[z72,z1,z2,z4,z5,z734]),(0,[z1,z2,z3,z4,z5,z739])],[(0,[z23,z1,z2,z3,z319,z5]),(0,[z1,z2,z3,z4,z740,z6]),(0,[z1,z2,z3,z4,z5,z741]),(0,[z1,z2,z3,z4,z742,z6]),(0,[z1,z2,z662,z4,z37,z6]),(0,[z743,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z744]),(0,[z23,z588,z2,z3,z4,z5]),(0,[z1,z2,z281,z285,z4,z5]),(0,[z1,z2,z3,z4,z5,z745]),(0,[z746,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z5,z182,z6]),(0,[z1,z747,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z748,z96])],[(0,[z40,z57,z3,z4,z108,z6])],[(0,[z1,z749,z3,z4,z5,z6]),(0,[z2,z3,z750,z4,z5,z6]),(0,[z458,z2,z3,z21,z5,z6]),(0,[z23,z1,z2,z751,z4,z5]),(0,[z2,z3,z4,z5,z251,z752]),(0,[z1,z2,z3,z4,z5,z753])],[(0,[z106,z450,z2,z54,z5,z6]),(0,[z1,z2,z188,z3,z215,z5]),(0,[z1,z2,z61,z4,z626,z6])],[(0,[z2,z18,z750,z4,z5,z6]),(0,[z203,z1,z2,z4,z276,z6]),(0,[z66,z2,z3,z4,z8,z6]),(0,[z23,z1,z383,z3,z4,z5]),(0,[z1,z754,z2,z3,z4,z5])]],
   [[(0,[z1,z3,z4,z5,z755,z6]),(0,[z204,z1,z2,z3,z4,z5]),(0,[z1,z3,z4,z253,z5,z104])],[(0,[z1,z3,z120,z248,z5,z6]),(0,[z1,z2,z3,z756,z5,z6]),(0,[z757,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z319,z5,z181]),(0,[z758,z1,z2,z3,z4,z5])],[(0,[z1,z2,z750,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z759]),(0,[z7,z611,z2,z3,z4,z5]),(0,[z1,z2,z760,z4,z5,z6])],[(0,[z199,z1,z2,z3,z500,z5]),(0,[z1,z2,z3,z4,z5,z761])],[(0,[z1,z762,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z763,z6])],[(0,[z764,z1,z2,z3,z5,z6]),(0,[z23,z1,z2,z15,z62,z5]),(1,[z2,z3,z4,z5,z752]),(0,[z23,z155,z1,z2,z3,z5])],[(0,[z53,z265,z1,z3,z4,z5]),(0,[z1,z2,z4,z5,z765,z6]),(0,[z472,z1,z2,z3,z4,z169]),(0,[z1,z2,z15,z5,z464,z6])],[(0,[z2,z750,z54,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z766]),(0,[z496,z1,z2,z3,z215,z5]),(0,[z1,z46,z3,z4,z10,z149]),(0,[z1,z2,z3,z767,z5,z6]),(0,[z1,z2,z3,z4,z5,z768])]],
   [[(0,[z1,z2,z3,z4,z769,z6]),(0,[z63,z2,z4,z694,z5,z6]),(0,[z199,z1,z2,z3,z215,z5]),(0,[z7,z1,z2,z3,z5,z236])],[(0,[z1,z2,z3,z4,z5,z126]),(0,[z1,z2,z3,z4,z770,z5]),(0,[z23,z203,z1,z2,z3,z4]),(0,[z1,z4,z202,z276,z5,z6]),(0,[z41,z1,z2,z601,z4,z5]),(0,[z7,z1,z2,z3,z4,z771])],[(0,[z1,z2,z3,z4,z772,z6]),(0,[z1,z2,z3,z4,z773,z6]),(0,[z66,z2,z3,z4,z114,z8]),(0,[z1,z2,z3,z5,z236,z6]),(0,[z1,z3,z4,z774,z5,z6])],[(0,[z1,z2,z3,z4,z775,z6]),(0,[z1,z2,z3,z4,z776,z6]),(0,[z1,z9,z3,z4,z245,z6])],[(0,[z204,z1,z2,z3,z4,z127]),(0,[z1,z2,z3,z777,z5,z6]),(0,[z23,z1,z2,z3,z4,z245]),(0,[z7,z1,z2,z3,z4,z778]),(0,[z1,z2,z3,z4,z5,z779]),(0,[z1,z2,z3,z780,z5,z6]),(0,[z88,z1,z2,z501,z5,z6])],[(0,[z1,z2,z3,z4,z5,z781]),(0,[z1,z2,z3,z4,z782,z6]),(0,[z1,z2,z3,z4,z783,z6]),(0,[z1,z2,z4,z36,z722,z6])],[(0,[z66,z2,z3,z4,z308,z6]),(0,[z784,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z253,z123]),(0,[z1,z3,z4,z82,z730,z6])],[(0,[z1,z2,z3,z4,z5,z785]),(0,[z23,z450,z1,z2,z3,z5]),(0,[z20,z3,z202,z21,z5,z6]),(0,[z1,z46,z3,z4,z10,z6]),(0,[z1,z9,z3,z4,z5,z786]),(0,[z1,z3,z4,z32,z97,z5])]],
   [[(0,[z23,z1,z2,z3,z4,z108]),(0,[z23,z2,z3,z4,z511,z5]),(0,[z7,z1,z2,z3,z4,z447]),(0,[z7,z198,z2,z3,z4,z5]),(0,[z7,z1,z3,z4,z97,z5]),(0,[z72,z1,z2,z4,z5,z17]),(0,[z1,z2,z3,z4,z5,z247])],[(0,[z1,z2,z3,z4,z787,z6]),(0,[z1,z2,z3,z4,z5,z788]),(0,[z1,z2,z147,z4,z36,z6]),(0,[z103,z1,z3,z4,z447,z104]),(0,[z1,z2,z789,z3,z4,z5])],[(0,[z23,z688,z2,z3,z4,z5]),(0,[z164,z1,z2,z560,z4,z5]),(0,[z1,z2,z3,z4,z5,z790]),(0,[z791,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z792]),(0,[z23,z2,z3,z4,z5,z638]),(0,[z7,z1,z2,z3,z49,z105]),(0,[z1,z2,z3,z5,z793,z6]),(0,[z1,z2,z794,z4,z5,z6]),(0,[z88,z1,z2,z56,z5,z134]),(0,[z1,z2,z3,z4,z795,z6])],[(0,[z1,z796,z3,z4,z5,z6]),(0,[z1,z2,z3,z215,z5,z6]),(0,[z1,z2,z3,z4,z116,z306]),(0,[z797,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z798]),(0,[z43,z1,z3,z84,z5,z551])],[(0,[z1,z2,z3,z4,z5,z799]),(0,[z7,z1,z2,z3,z4,z776]),(0,[z800,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z97,z5,z6]),(0,[z1,z2,z15,z5,z507,z6]),(0,[z1,z2,z3,z4,z5,z801])],[(0,[z23,z237,z1,z3,z4,z5]),(0,[z1,z3,z4,z128,z5,z55]),(0,[z74,z23,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z96,z241]),(0,[z98,z1,z712,z4,z5,z6]),(0,[z1,z2,z61,z4,z722,z6])],[(0,[z7,z1,z2,z3,z4,z802]),(0,[z1,z2,z3,z4,z803,z6])]],
   [[(0,[z7,z1,z2,z3,z4,z5]),(0,[z1,z804,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z805]),(0,[z23,z1,z806,z3,z4,z5]),(0,[z1,z2,z3,z4,z32,z169]),(0,[z1,z2,z3,z4,z807,z6])],[(0,[z808,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z809,z6]),(0,[z23,z7,z2,z3,z4,z5]),(0,[z23,z1,z2,z810,z4,z5]),(0,[z467,z1,z188,z3,z4,z5]),(0,[z370,z1,z2,z3,z215,z5])],[(0,[z23,z1,z796,z3,z4,z5]),(0,[z41,z1,z2,z3,z215,z5]),(0,[z1,z2,z3,z319,z5,z92]),(0,[z1,z2,z3,z4,z145,z551]),(0,[z1,z483,z3,z4,z5,z104])],[(0,[z1,z2,z3,z4,z811,z6]),(0,[z140,z1,z2,z3,z500,z5]),(0,[z45,z1,z3,z4,z339,z6]),(0,[z1,z2,z301,z4,z36,z6])],[(0,[z1,z2,z3,z4,z812,z6]),(0,[z509,z1,z2,z3,z215,z5]),(0,[z7,z702,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z813])],[(0,[z176,z237,z1,z4,z5,z6]),(0,[z814,z1,z2,z3,z5,z6])],[(0,[z1,z3,z4,z815,z5,z6]),(0,[z23,z2,z3,z215,z5,z235]),(0,[z98,z7,z1,z24,z4,z5])],[(0,[z23,z1,z2,z3,z816,z5]),(0,[z23,z1,z2,z3,z5,z236]),(0,[z817,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z818]),(0,[z33,z1,z2,z3,z182,z6]),(0,[z33,z1,z2,z4,z282,z6]),(0,[z1,z3,z4,z97,z5,z92])]],
   [[(0,[z7,z40,z57,z3,z4,z5]),(0,[z1,z819,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z820,z5]),(0,[z456,z1,z2,z3,z319,z5]),(0,[z7,z1,z2,z3,z4,z177]),(0,[z1,z2,z3,z4,z821,z6])],[(0,[z146,z2,z3,z4,z811,z6]),(0,[z1,z9,z3,z4,z5,z274])],[(0,[z822,z1,z2,z4,z5,z6]),(0,[z823,z1,z3,z4,z5,z6]),(0,[z229,z1,z2,z4,z5,z17])],[(0,[z52,z1,z3,z4,z449,z6]),(0,[z1,z824,z3,z4,z5,z6]),(0,[z146,z3,z4,z87,z128,z6]),(0,[z7,z1,z2,z4,z5,z282]),(0,[z1,z2,z3,z4,z5,z306]),(0,[z606,z1,z2,z4,z37,z6])],[(0,[z106,z2,z54,z4,z179,z6]),(0,[z20,z176,z2,z21,z5,z6]),(0,[z7,z1,z2,z3,z4,z127]),(0,[z1,z2,z3,z4,z771,z6]),(0,[z1,z2,z15,z117,z5,z6]),(0,[z489,z1,z2,z3,z5,z92])],[(0,[z1,z385,z125,z4,z5,z6]),(0,[z1,z538,z3,z4,z10,z6]),(0,[z23,z2,z3,z4,z124,z5]),(0,[z1,z2,z3,z4,z5,z825]),(0,[z1,z2,z3,z5,z236,z28]),(0,[z199,z1,z2,z3,z5,z119])],[(0,[z1,z2,z3,z4,z826,z6]),(0,[z23,z2,z3,z4,z308,z5]),(0,[z1,z2,z3,z4,z449,z551]),(0,[z525,z1,z3,z4,z5,z104]),(0,[z88,z1,z2,z555,z5,z6])],[(0,[z1,z2,z3,z827,z5,z6]),(0,[z40,z3,z4,z139,z5,z6]),(0,[z23,z1,z2,z3,z4,z447]),(0,[z23,z1,z3,z4,z97,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z828]),(0,[z52,z7,z90,z3,z4,z5]),(0,[z1,z165,z3,z4,z10,z6]),(0,[z681,z1,z2,z3,z51,z6]),(0,[z1,z2,z281,z4,z5,z180]),(0,[z1,z2,z3,z4,z32,z748])],[(0,[z1,z2,z3,z4,z829,z6]),(0,[z160,z1,z2,z3,z293,z4]),(0,[z1,z2,z3,z830,z5,z6]),(0,[z1,z2,z3,z4,z5,z831]),(0,[z1,z2,z3,z335,z182,z6]),(0,[z1,z3,z4,z832,z5,z6])],[(0,[z204,z1,z3,z4,z202,z5]),(0,[z23,z1,z2,z3,z49,z105]),(0,[z7,z1,z2,z3,z4,z335])],[(0,[z106,z2,z54,z4,z5,z6]),(0,[z833,z1,z2,z3,z5,z6]),(0,[z834,z1,z2,z3,z4,z5]),(0,[z214,z1,z3,z4,z5,z104]),(0,[z835,z1,z2,z3,z4,z5])],[(0,[z7,z1,z2,z3,z4,z179]),(0,[z1,z2,z3,z5,z801,z16])],[(0,[z1,z2,z3,z4,z836,z6]),(0,[z1,z837,z3,z4,z5,z6])],[(0,[z146,z1,z3,z4,z128,z6]),(0,[z7,z1,z2,z3,z4,z449]),(0,[z1,z2,z3,z4,z116,z6])],[(0,[z23,z1,z2,z3,z4,z5]),(0,[z1,z3,z120,z4,z5,z6]),(0,[z106,z2,z293,z54,z4,z5]),(0,[z450,z265,z1,z2,z3,z5]),(0,[z1,z3,z4,z5,z838,z6]),(0,[z1,z2,z3,z215,z5,z28]),(0,[z1,z2,z545,z4,z5,z180]),(0,[z1,z2,z3,z4,z839,z6])]],
   [[(0,[z1,z2,z840,z3,z4,z5]),(0,[z63,z2,z18,z4,z5,z126]),(0,[z88,z1,z2,z448,z5,z6]),(0,[z7,z1,z2,z3,z215,z5]),(0,[z1,z2,z3,z215,z169,z5]),(0,[z1,z2,z841,z3,z4,z5])],[],[(0,[z1,z3,z4,z842,z5,z6]),(0,[z1,z2,z3,z4,z843,z5]),(0,[z1,z2,z3,z4,z5,z844])],[(0,[z7,z1,z2,z3,z248,z5])],[(0,[z1,z2,z3,z5,z845,z6]),(0,[z1,z2,z3,z4,z846,z6]),(0,[z129,z23,z1,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z847]),(0,[z410,z1,z2,z3,z5,z848]),(0,[z1,z2,z61,z323,z5,z6])],[(0,[z1,z2,z3,z4,z5,z149]),(0,[z1,z2,z3,z4,z849,z6]),(0,[z1,z2,z4,z5,z17,z734]),(0,[z1,z94,z2,z3,z4,z477])],[(0,[z1,z2,z4,z850,z5,z6]),(0,[z1,z2,z3,z4,z179,z6]),(0,[z176,z1,z2,z4,z5,z6]),(0,[z1,z2,z851,z3,z4,z5]),(0,[z1,z46,z3,z4,z10,z118]),(0,[z1,z2,z3,z852,z5,z6])],[(0,[z1,z2,z853,z4,z5,z6]),(0,[z1,z2,z854,z3,z4,z5]),(0,[z23,z40,z57,z3,z4,z5]),(0,[z1,z2,z3,z4,z855,z6]),(0,[z450,z7,z1,z2,z3,z5]),(0,[z203,z7,z1,z2,z3,z4]),(0,[z23,z1,z2,z3,z4,z177]),(0,[z1,z2,z3,z4,z856,z6]),(0,[z1,z2,z3,z4,z857,z6]),(0,[z1,z3,z4,z730,z10,z6]),(0,[z155,z1,z2,z3,z5,z119])]],
   [[(0,[z1,z2,z4,z127,z276,z6]),(0,[z129,z1,z3,z4,z5,z55]),(0,[z858,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z859]),(0,[z176,z204,z1,z2,z4,z5]),(1,[z1,z3,z4,z97,z123])],[(0,[z146,z2,z3,z261,z4,z6]),(0,[z23,z1,z2,z4,z5,z282]),(0,[z458,z7,z2,z3,z4,z5]),(0,[z1,z2,z3,z323,z5,z860])],[(0,[z52,z480,z3,z4,z5,z6]),(0,[z1,z2,z3,z299,z248,z6]),(0,[z1,z2,z3,z4,z861,z6]),(0,[z23,z1,z2,z3,z4,z127]),(0,[z1,z2,z862,z56,z5,z6]),(0,[z1,z2,z3,z4,z863,z6]),(0,[z1,z2,z3,z49,z105,z6])],[(0,[z23,z1,z2,z3,z864,z5]),(0,[z7,z1,z2,z3,z5,z182])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z865,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z866,z5]),(0,[z40,z1,z3,z4,z544,z6]),(0,[z23,z1,z2,z3,z867,z5]),(0,[z1,z2,z3,z868,z4,z6]),(0,[z1,z2,z432,z4,z5,z180])],[(0,[z1,z2,z3,z4,z869,z5]),(0,[z1,z2,z3,z870,z5,z6]),(0,[z1,z2,z871,z3,z4,z6]),(0,[z1,z2,z3,z4,z872,z6]),(0,[z1,z2,z3,z4,z5,z873]),(0,[z1,z2,z3,z468,z5,z16])],[(0,[z57,z762,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z874,z6]),(0,[z1,z2,z875,z4,z5,z6]),(0,[z171,z88,z1,z2,z5,z6]),(0,[z1,z2,z61,z4,z36,z6]),(0,[z1,z2,z3,z49,z182,z6])]],
   [[(0,[z2,z3,z4,z876,z5,z6]),(0,[z877,z1,z3,z4,z5,z6])],[(0,[z762,z90,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z878,z6]),(0,[z1,z2,z3,z4,z5,z879]),(0,[z23,z1,z2,z3,z4,z335]),(0,[z880,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z245,z104])],[(0,[z40,z762,z3,z4,z5,z6]),(0,[z7,z1,z3,z4,z202,z5]),(0,[z881,z1,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z882,z5])],[(0,[z1,z2,z883,z3,z4,z5]),(0,[z23,z1,z2,z3,z4,z179]),(0,[z45,z23,z1,z3,z4,z82]),(0,[z1,z2,z3,z4,z5,z884]),(0,[z1,z2,z3,z5,z236,z104])],[(0,[z1,z2,z3,z4,z885,z6]),(0,[z1,z2,z886,z4,z5,z6]),(0,[z23,z2,z3,z4,z369,z5]),(0,[z1,z148,z3,z4,z5,z104])],[(0,[z1,z2,z3,z4,z5,z887]),(0,[z1,z2,z3,z4,z888,z6]),(0,[z23,z1,z2,z3,z4,z449]),(0,[z439,z1,z2,z3,z390,z5]),(0,[z72,z1,z2,z560,z4,z5]),(0,[z1,z2,z889,z4,z5,z6])],[(0,[z1,z2,z3,z890,z4,z5]),(0,[z891,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z892,z6]),(0,[z1,z2,z3,z4,z5,z893]),(0,[z270,z1,z2,z4,z37,z6]),(0,[z23,z1,z894,z3,z4,z5]),(0,[z1,z2,z15,z62,z5,z6])],[(0,[z23,z1,z2,z3,z215,z5]),(0,[z23,z2,z3,z4,z5,z235]),(0,[z88,z7,z1,z2,z56,z5]),(0,[z895,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z896,z6])]],
   [[(0,[z897,z1,z2,z3,z4,z6]),(0,[z203,z1,z2,z3,z4,z6]),(0,[z1,z2,z660,z4,z36,z6])],[(0,[z1,z2,z3,z898,z5,z6]),(0,[z1,z2,z3,z4,z899,z6]),(0,[z1,z900,z3,z4,z5,z6]),(0,[z1,z2,z3,z354,z5,z16]),(0,[z1,z3,z4,z96,z97,z123])],[(0,[z1,z2,z3,z4,z5,z19]),(0,[z23,z1,z2,z3,z248,z5]),(0,[z2,z3,z4,z5,z752,z235]),(0,[z2,z3,z4,z5,z6,z752]),(0,[z7,z1,z2,z61,z4,z36]),(0,[z901,z1,z2,z3,z4,z5])],[(0,[z160,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z902]),(0,[z1,z2,z4,z5,z903,z6]),(0,[z1,z2,z3,z4,z904,z6]),(0,[z1,z2,z3,z192,z105,z6])],[(0,[z1,z2,z3,z4,z108,z6]),(0,[z905,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z906])],[(0,[z1,z2,z3,z4,z5,z907]),(0,[z1,z2,z3,z876,z5,z6]),(0,[z370,z1,z311,z3,z4,z5]),(0,[z1,z2,z3,z215,z5,z104]),(0,[z1,z2,z3,z5,z119,z16])],[(0,[z1,z2,z4,z5,z908,z6]),(0,[z909,z1,z2,z3,z4,z6]),(0,[z1,z3,z4,z5,z910,z6]),(0,[z1,z2,z3,z4,z114,z5]),(0,[z663,z7,z2,z3,z4,z5]),(0,[z1,z2,z15,z3,z5,z353])],[(0,[z1,z2,z3,z4,z911,z6]),(0,[z1,z2,z3,z4,z5,z912]),(0,[z1,z2,z3,z4,z5,z913]),(0,[z199,z1,z2,z3,z5,z801])]],
   [[(0,[z106,z2,z54,z4,z141,z6]),(0,[z66,z2,z115,z3,z4,z8]),(0,[z2,z3,z4,z5,z811,z6]),(1,[z1,z2,z862,z5,z6]),(0,[z1,z383,z3,z4,z96,z123])],[(0,[z1,z2,z3,z4,z5,z914]),(0,[z53,z7,z1,z3,z4,z5]),(0,[z66,z189,z2,z3,z4,z6]),(0,[z1,z2,z3,z49,z105,z247])],[(0,[z1,z2,z3,z248,z5,z6]),(0,[z237,z1,z3,z462,z4,z5]),(0,[z2,z3,z4,z811,z8,z6]),(0,[z1,z2,z4,z915,z5,z6]),(0,[z1,z2,z3,z4,z5,z916])],[(0,[z1,z2,z3,z4,z5,z917]),(0,[z7,z1,z2,z3,z4,z141]),(0,[z23,z1,z2,z3,z5,z182]),(0,[z7,z1,z2,z3,z4,z918]),(0,[z1,z2,z3,z5,z919,z6]),(0,[z81,z1,z2,z4,z722,z6])],[(0,[z29,z2,z3,z4,z8,z6]),(0,[z920,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z921])],[(0,[z1,z2,z3,z4,z5,z58]),(0,[z1,z922,z3,z4,z5,z6]),(0,[z20,z2,z3,z876,z5,z6]),(0,[z1,z2,z3,z4,z5,z923]),(0,[z1,z2,z924,z3,z4,z5])],[(0,[z43,z1,z3,z637,z5,z6]),(0,[z1,z2,z3,z4,z5,z925]),(0,[z23,z1,z2,z3,z926,z5]),(0,[z496,z1,z2,z3,z4,z241]),(0,[z269,z1,z2,z545,z4,z5]),(0,[z927,z1,z2,z3,z5,z6])],[(0,[z23,z1,z2,z3,z928,z5]),(0,[z23,z495,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z929,z6]),(0,[z1,z2,z668,z4,z5,z180]),(0,[z155,z1,z2,z3,z5,z16])]],
   [[(0,[z1,z2,z3,z4,z5,z134])],[(0,[z1,z2,z3,z4,z5,z930]),(0,[z23,z1,z3,z4,z202,z5]),(0,[z1,z931,z2,z3,z4,z6]),(0,[z23,z263,z2,z3,z4,z5]),(0,[z1,z2,z932,z4,z5,z6])],[(0,[z1,z2,z3,z4,z933,z6]),(1,[z2,z750,z4,z5,z6]),(0,[z237,z1,z4,z276,z5,z6]),(0,[z23,z1,z2,z3,z4,z934]),(0,[z103,z1,z188,z3,z4,z5]),(0,[z935,z1,z2,z3,z4,z5]),(0,[z1,z3,z936,z4,z5,z6]),(0,[z1,z2,z3,z5,z937,z6])],[(0,[z1,z2,z3,z4,z5,z938])],[(1,[z762,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z939,z6]),(0,[z1,z2,z940,z4,z5,z6]),(0,[z1,z2,z3,z4,z941,z5]),(0,[z155,z7,z1,z2,z3,z5]),(0,[z942,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z5,z92,z801])],[(0,[z1,z2,z943,z3,z4,z5]),(0,[z304,z1,z3,z4,z82,z6])],[(0,[z1,z2,z3,z5,z944,z6]),(0,[z1,z2,z3,z4,z945,z6]),(0,[z146,z2,z3,z4,z87,z55]),(0,[z1,z2,z3,z319,z215,z5]),(0,[z410,z7,z1,z2,z3,z5]),(0,[z1,z374,z3,z4,z10,z6])],[(0,[z946,z1,z2,z3,z4,z5]),(0,[z1,z947,z2,z3,z4,z5]),(0,[z1,z94,z2,z3,z4,z291]),(0,[z948,z2,z3,z4,z5,z6]),(0,[z1,z712,z24,z4,z5,z6]),(0,[z949,z1,z2,z3,z4,z5]),(0,[z1,z2,z298,z49,z105,z6])]],
   [[(0,[z1,z2,z462,z4,z276,z5])],[(0,[z23,z160,z1,z2,z3,z4]),(0,[z1,z2,z3,z950,z5,z6]),(0,[z23,z1,z2,z61,z4,z36]),(0,[z1,z2,z298,z4,z5,z6])],[(0,[z1,z2,z3,z4,z141,z6]),(0,[z225,z1,z2,z285,z4,z5]),(0,[z7,z1,z2,z3,z4,z116])],[(0,[z53,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z951,z5,z6]),(0,[z1,z2,z3,z299,z4,z6]),(0,[z1,z2,z3,z4,z5,z952]),(0,[z88,z1,z2,z56,z5,z119]),(0,[z1,z2,z3,z4,z5,z953])],[(0,[z40,z1,z3,z4,z116,z6]),(0,[z1,z2,z3,z4,z108,z58]),(0,[z63,z2,z18,z4,z5,z6]),(0,[z450,z1,z2,z3,z5,z6]),(0,[z103,z1,z3,z4,z5,z104]),(1,[z1,z2,z3,z4,z748])],[(0,[z1,z2,z3,z462,z215,z5]),(0,[z66,z2,z3,z4,z811,z6]),(0,[z146,z2,z3,z4,z136,z87]),(0,[z7,z2,z3,z4,z5,z406])],[(0,[z1,z3,z4,z202,z5,z6]),(0,[z160,z1,z2,z3,z248,z6]),(0,[z265,z1,z2,z3,z248,z5]),(0,[z1,z2,z601,z4,z5,z17]),(0,[z1,z2,z954,z3,z4,z5]),(0,[z1,z2,z3,z4,z955,z6])],[(0,[z956,z1,z2,z3,z5,z6]),(0,[z237,z1,z3,z4,z127,z6]),(0,[z203,z204,z1,z2,z3,z4]),(0,[z1,z3,z4,z957,z5,z6])]],
   [[(0,[z1,z958,z3,z4,z5,z6]),(0,[z98,z1,z138,z24,z5,z6]),(0,[z635,z1,z3,z4,z5,z104])],[(0,[z450,z1,z2,z3,z293,z5]),(0,[z1,z959,z2,z3,z4,z5]),(0,[z2,z3,z4,z5,z960,z6])],[(0,[z23,z1,z2,z3,z4,z141]),(0,[z1,z3,z4,z642,z10,z6])],[(0,[z52,z89,z90,z3,z4,z5]),(0,[z961,z1,z2,z3,z4,z5]),(0,[z563,z7,z2,z3,z4,z5]),(0,[z1,z962,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z381,z123]),(0,[z1,z963,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z964])],[(0,[z1,z2,z3,z820,z5,z6]),(0,[z20,z2,z276,z21,z5,z6])],[(0,[z1,z2,z3,z4,z5,z965]),(0,[z1,z2,z3,z4,z966,z6]),(0,[z1,z2,z3,z4,z136,z5]),(0,[z1,z2,z967,z3,z5,z6])],[(0,[z7,z63,z2,z18,z4,z5]),(0,[z7,z190,z2,z3,z4,z5]),(0,[z45,z1,z3,z4,z5,z118])],[(0,[z7,z2,z3,z4,z5,z378]),(0,[z1,z2,z3,z4,z5,z968]),(0,[z969,z1,z3,z4,z5,z6]),(0,[z970,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z5,z167]),(0,[z172,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z49,z625,z6]),(0,[z23,z38,z2,z3,z4,z5]),(0,[z23,z1,z2,z3,z971,z5]),(0,[z1,z2,z15,z3,z449,z6]),(0,[z972,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z973]),(0,[z1,z2,z3,z4,z5,z181]),(0,[z129,z7,z1,z3,z4,z5])],[(0,[z1,z2,z3,z4,z974,z6]),(0,[z203,z1,z3,z4,z202,z6]),(0,[z66,z1,z3,z4,z128,z6]),(0,[z93,z1,z3,z4,z10,z6]),(0,[z1,z2,z61,z36,z182,z6])],[(0,[z1,z2,z975,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z976]),(0,[z33,z1,z2,z3,z294,z6]),(1,[z2,z3,z4,z811,z6]),(0,[z146,z2,z3,z4,z465,z6]),(0,[z7,z1,z3,z4,z128,z5])],[(0,[z40,z57,z3,z4,z544,z6]),(0,[z1,z2,z3,z4,z5,z977]),(0,[z1,z2,z978,z3,z4,z5]),(0,[z23,z1,z922,z3,z4,z5]),(0,[z979,z1,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z6,z786]),(0,[z1,z980,z3,z4,z5,z6])],[(0,[z1,z2,z3,z5,z981,z6]),(0,[z7,z1,z2,z3,z4,z145]),(0,[z1,z2,z3,z5,z717,z6])],[(0,[z45,z1,z3,z4,z627,z6]),(0,[z1,z2,z3,z4,z982,z6]),(0,[z7,z1,z2,z3,z299,z4]),(0,[z1,z2,z3,z983,z5,z6]),(0,[z1,z3,z4,z136,z128,z5]),(0,[z1,z2,z984,z3,z4,z5]),(0,[z7,z1,z244,z3,z83,z5]),(0,[z1,z2,z3,z4,z717,z6]),(0,[z1,z94,z3,z4,z97,z6])],[(0,[z1,z2,z985,z4,z5,z6]),(0,[z106,z160,z2,z54,z4,z6]),(0,[z1,z2,z3,z4,z5,z986]),(0,[z1,z2,z3,z4,z987,z5]),(0,[z1,z9,z621,z3,z4,z5]),(0,[z1,z2,z988,z4,z5,z6])]],
   [[(0,[z53,z1,z3,z248,z5,z6]),(0,[z1,z2,z3,z4,z5,z989]),(0,[z1,z2,z3,z990,z5,z6]),(0,[z72,z1,z2,z5,z17,z236])],[(0,[z1,z2,z991,z3,z4,z6]),(0,[z1,z2,z3,z5,z992,z6]),(0,[z23,z1,z2,z3,z4,z116]),(0,[z1,z2,z4,z5,z734,z180])],[(0,[z1,z2,z3,z4,z993,z6]),(0,[z1,z2,z4,z5,z994,z6]),(0,[z1,z2,z3,z995,z5,z6]),(0,[z23,z2,z3,z4,z5,z401]),(0,[z1,z2,z3,z4,z5,z996])],[(0,[z1,z3,z83,z417,z5,z6]),(0,[z106,z2,z248,z54,z5,z6]),(0,[z1,z2,z3,z4,z997,z6]),(0,[z1,z3,z4,z128,z37,z6]),(0,[z23,z2,z3,z4,z5,z207]),(0,[z998,z1,z2,z3,z4,z5])],[(0,[z109,z1,z2,z3,z4,z143]),(0,[z999,z1,z2,z3,z4,z5]),(1,[z1,z2,z4,z5,z734])],[(0,[z1,z2,z3,z4,z5,z1000]),(0,[z1,z2,z3,z4,z1001,z6]),(0,[z1,z2,z3,z4,z5,z353]),(0,[z1,z2,z3,z4,z1002,z5])],[(0,[z1,z2,z3,z1003,z5,z6]),(0,[z1,z2,z3,z4,z1004,z6]),(0,[z1,z3,z4,z5,z6,z1005]),(0,[z1,z2,z3,z4,z1006,z5]),(0,[z1,z2,z3,z4,z335,z6]),(0,[z1,z2,z4,z862,z5,z6])],[(0,[z1,z2,z3,z4,z108,z167]),(0,[z106,z53,z54,z4,z5,z6]),(0,[z1007,z1,z3,z4,z5,z6]),(0,[z2,z3,z4,z87,z811,z6])]],
   [[(0,[z20,z2,z3,z462,z21,z5]),(0,[z1,z894,z3,z4,z5,z6]),(0,[z45,z7,z1,z3,z4,z82]),(0,[z1,z2,z3,z5,z1008,z6]),(0,[z1,z2,z3,z4,z5,z1009]),(0,[z1,z2,z3,z4,z1010,z6]),(0,[z1,z1011,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1012]),(0,[z199,z1,z2,z3,z5,z92])],[(0,[z1,z2,z810,z4,z5,z6]),(0,[z1,z2,z3,z4,z1013,z6])],[(0,[z1,z2,z3,z1014,z5,z6]),(0,[z1,z1015,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1016]),(0,[z1017,z1,z2,z3,z5,z6]),(0,[z1,z3,z4,z245,z6,z104]),(1,[z1,z2,z4,z722,z6])],[(0,[z1,z2,z1018,z3,z4,z6]),(0,[z45,z1,z3,z4,z730,z6])],[(0,[z1,z2,z3,z4,z5,z1019]),(0,[z23,z63,z2,z18,z4,z5]),(0,[z1,z2,z3,z4,z5,z1020]),(0,[z23,z1,z2,z3,z4,z1021]),(0,[z45,z1,z3,z4,z82,z6]),(0,[z1,z246,z3,z4,z10,z6]),(0,[z1,z2,z3,z4,z5,z1022]),(0,[z1,z2,z3,z4,z1023,z6])],[(0,[z66,z23,z2,z3,z4,z8]),(0,[z23,z88,z1,z2,z56,z5]),(0,[z1,z2,z3,z862,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1024]),(0,[z1,z2,z3,z4,z5,z1025]),(0,[z1,z2,z15,z223,z5,z6]),(0,[z1,z2,z3,z4,z5,z1026]),(0,[z1,z2,z3,z5,z181,z16]),(0,[z1,z348,z3,z4,z5,z28]),(0,[z1,z579,z3,z4,z5,z28])]],
   [[(0,[z1,z2,z3,z1027,z4,z5]),(0,[z1,z3,z293,z120,z4,z5]),(0,[z146,z2,z3,z4,z657,z6]),(0,[z1028,z1,z2,z3,z4,z6]),(0,[z1,z2,z357,z4,z37,z6])],[(0,[z53,z1,z3,z299,z4,z6]),(0,[z1,z1029,z3,z4,z5,z6]),(0,[z2,z3,z876,z21,z5,z6]),(0,[z176,z1,z2,z462,z4,z5]),(0,[z7,z1,z2,z298,z4,z5]),(0,[z1,z2,z1030,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1031]),(0,[z155,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1032,z5])],[(0,[z1,z2,z3,z928,z5,z6]),(0,[z23,z176,z1,z2,z4,z5]),(0,[z1033,z1,z2,z3,z5,z6]),(0,[z23,z1,z3,z4,z128,z5]),(0,[z7,z2,z368,z3,z4,z5]),(0,[z98,z1,z24,z4,z177,z6]),(0,[z43,z1,z3,z84,z5,z353]),(0,[z1,z2,z583,z3,z4,z32]),(0,[z1,z1034,z3,z4,z5,z6])],[(0,[z52,z1,z3,z4,z544,z6]),(0,[z52,z172,z90,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1035]),(0,[z1,z2,z3,z285,z215,z5]),(0,[z7,z490,z2,z3,z4,z5]),(0,[z410,z1,z2,z3,z5,z6]),(0,[z88,z1,z2,z3,z5,z353]),(0,[z1,z2,z1036,z3,z4,z5])],[(0,[z106,z120,z54,z4,z5,z6]),(0,[z1,z1037,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z145]),(0,[z1,z2,z49,z4,z282,z6])],[(0,[z23,z1,z2,z3,z299,z4]),(0,[z1,z2,z3,z4,z918,z6]),(0,[z23,z1,z244,z3,z83,z5]),(0,[z23,z2,z3,z68,z4,z5]),(0,[z1038,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z1039,z5,z6]),(0,[z43,z1,z3,z84,z5,z6]),(0,[z1,z2,z3,z4,z245,z6]),(0,[z88,z1,z2,z5,z6,z641])],[(0,[z106,z2,z750,z4,z5,z6]),(0,[z265,z1,z2,z3,z4,z5]),(0,[z23,z454,z2,z3,z4,z5]),(0,[z1040,z7,z1,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z1041]),(0,[z1,z1042,z3,z4,z5,z6]),(0,[z1043,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z62,z4,z179,z6]),(0,[z1,z2,z3,z293,z248,z5]),(0,[z88,z161,z1,z2,z5,z6]),(0,[z1,z2,z3,z462,z4,z5]),(0,[z523,z2,z3,z4,z87,z6]),(0,[z23,z366,z2,z3,z4,z5]),(0,[z1,z46,z3,z4,z730,z6]),(0,[z1,z2,z4,z5,z734,z6])],[(0,[z1,z2,z3,z1044,z5,z6]),(0,[z1,z2,z3,z4,z1045,z6]),(0,[z1,z3,z4,z5,z786,z104]),(0,[z1,z2,z3,z4,z5,z786]),(1,[z1,z2,z3,z5,z801])],[(0,[z88,z1,z2,z4,z179,z6]),(0,[z176,z12,z1,z2,z5,z6]),(0,[z540,z1,z621,z3,z4,z5]),(0,[z1,z2,z4,z10,z282,z6]),(0,[z1,z2,z3,z4,z5,z1046])],[(0,[z1,z2,z3,z4,z5,z1047]),(0,[z106,z2,z299,z54,z4,z6]),(0,[z1,z2,z3,z4,z1048,z6]),(0,[z1,z2,z3,z4,z145,z6]),(0,[z1,z2,z3,z4,z1049,z6]),(0,[z155,z1,z2,z3,z5,z92])],[(0,[z53,z160,z1,z3,z4,z6]),(0,[z1,z2,z3,z4,z1050,z5]),(0,[z1,z2,z115,z3,z4,z5]),(0,[z1,z2,z3,z867,z5,z6]),(0,[z1,z2,z3,z323,z5,z6])],[(0,[z237,z203,z1,z3,z4,z6]),(0,[z1,z2,z3,z4,z1051,z6]),(0,[z129,z146,z3,z4,z87,z6]),(0,[z23,z102,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1052])],[(0,[z1,z1053,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1054]),(0,[z1,z2,z3,z1055,z4,z5]),(0,[z1,z2,z61,z323,z36,z6])],[(0,[z1,z1056,z3,z4,z5,z6]),(0,[z541,z1,z148,z3,z4,z5]),(0,[z1057,z1,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z4,z276,z5,z6]),(0,[z1058,z1,z2,z3,z4,z5]),(0,[z1,z1059,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1060,z6]),(0,[z23,z1,z2,z3,z1061,z5]),(0,[z1062,z2,z3,z4,z5,z6]),(0,[z33,z1,z2,z3,z717,z6]),(0,[z1063,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1064,z6]),(0,[z1,z3,z4,z97,z6,z123])],[],[(0,[z1,z2,z3,z319,z5,z16]),(0,[z1,z3,z4,z1065,z5,z6]),(0,[z1,z2,z3,z4,z1066,z6]),(0,[z33,z1,z2,z3,z51,z6])],[(0,[z98,z1,z516,z4,z5,z6]),(0,[z1,z2,z3,z462,z4,z127]),(0,[z23,z33,z1,z2,z3,z51]),(0,[z1,z2,z3,z4,z438,z6]),(0,[z1,z2,z3,z4,z1067,z6])],[(0,[z1,z2,z3,z4,z934,z6]),(0,[z1,z2,z62,z862,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1068]),(0,[z1,z2,z3,z4,z5,z1069]),(0,[z23,z81,z1,z2,z4,z37])],[(0,[z1,z2,z3,z4,z802,z6]),(0,[z1,z2,z3,z4,z449,z6]),(0,[z43,z1,z3,z990,z5,z6]),(0,[z43,z1,z596,z3,z5,z6]),(0,[z1,z2,z3,z1070,z5,z6]),(0,[z88,z1,z2,z862,z5,z6])]],
   [[(0,[z7,z1,z3,z120,z4,z5]),(0,[z23,z1,z2,z298,z4,z5]),(0,[z1,z2,z3,z215,z5,z17]),(0,[z1,z3,z4,z97,z5,z16])],[(0,[z23,z7,z2,z3,z319,z5]),(0,[z1,z2,z3,z5,z801,z6]),(0,[z1,z94,z2,z3,z4,z32])],[(0,[z40,z3,z4,z465,z5,z6]),(0,[z1,z2,z3,z462,z5,z16]),(0,[z410,z1,z2,z3,z5,z921]),(0,[z1,z2,z15,z3,z5,z166])],[(0,[z1,z2,z3,z4,z5,z1071]),(0,[z1,z2,z3,z4,z1072,z6]),(0,[z1,z2,z3,z4,z1073,z6]),(0,[z1,z2,z3,z4,z5,z848])],[(0,[z52,z90,z3,z4,z5,z6]),(0,[z1,z3,z4,z128,z5,z6]),(0,[z1,z2,z3,z4,z1074,z6]),(0,[z1,z2,z3,z4,z5,z1075]),(0,[z176,z1,z4,z202,z5,z6]),(0,[z1,z2,z298,z49,z5,z6])],[(0,[z7,z1,z2,z3,z4,z874]),(0,[z1,z2,z3,z10,z182,z6]),(0,[z1,z2,z15,z62,z438,z6]),(0,[z1,z2,z15,z862,z5,z6]),(0,[z1,z2,z4,z414,z37,z6])],[(0,[z1,z2,z3,z4,z5,z1076]),(0,[z450,z1,z2,z3,z299,z6]),(0,[z1,z2,z61,z499,z4,z6]),(0,[z1,z2,z3,z4,z1077,z6]),(0,[z1,z2,z3,z4,z10,z118])],[(0,[z1,z2,z3,z4,z5,z118])]],
   [[(0,[z81,z1,z2,z350,z4,z6]),(0,[z7,z2,z3,z4,z5,z752]),(0,[z1,z2,z3,z1078,z5,z6]),(0,[z1079,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z245,z28]),(0,[z402,z1,z2,z4,z37,z6])],[(0,[z1,z2,z3,z4,z5,z1080]),(0,[z1,z2,z3,z971,z5,z6]),(0,[z265,z1,z2,z3,z299,z4]),(0,[z1,z3,z4,z127,z202,z6]),(0,[z1,z2,z3,z4,z5,z1081]),(0,[z146,z2,z3,z4,z87,z6]),(0,[z66,z206,z2,z3,z4,z6]),(0,[z1,z2,z3,z1082,z5,z6])],[(0,[z40,z57,z3,z4,z5,z6]),(0,[z52,z680,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1083]),(0,[z237,z7,z1,z3,z4,z5]),(0,[z1,z2,z1084,z4,z5,z6]),(0,[z1,z2,z3,z4,z1085,z6])],[(0,[z1,z2,z1086,z4,z5,z6]),(0,[z199,z1,z2,z3,z5,z181]),(0,[z23,z98,z1,z24,z4,z5]),(0,[z7,z1,z2,z3,z4,z878]),(0,[z1,z2,z3,z5,z1087,z6])],[],[(0,[z88,z1,z2,z703,z5,z6]),(0,[z1,z2,z3,z4,z1088,z6]),(0,[z1,z2,z1089,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z993]),(0,[z1,z2,z3,z4,z5,z752]),(0,[z372,z7,z2,z3,z4,z5]),(0,[z88,z1,z2,z3,z449,z6])],[(0,[z176,z1,z2,z5,z6,z16]),(0,[z1090,z1,z2,z3,z4,z5]),(0,[z1091,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z55])]],
   [[(0,[z1,z3,z4,z5,z1092,z6]),(0,[z23,z1,z2,z3,z4,z1093]),(0,[z7,z2,z3,z4,z5,z251]),(0,[z1,z2,z3,z4,z143,z123]),(0,[z1,z2,z712,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1094]),(0,[z33,z7,z1,z2,z3,z51]),(0,[z1,z3,z4,z990,z5,z6]),(0,[z1,z1095,z3,z4,z5,z6])],[(0,[z1096,z1,z2,z3,z5,z6]),(0,[z52,z1,z3,z4,z116,z6]),(0,[z1,z2,z3,z4,z5,z1097]),(0,[z7,z1,z2,z3,z323,z5]),(0,[z1098,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z1099,z4,z5]),(0,[z1,z2,z3,z4,z1100,z5]),(0,[z1,z2,z3,z4,z5,z734])],[(1,[z1,z3,z4,z10,z118]),(0,[z88,z1,z2,z49,z37,z6]),(0,[z1,z3,z1101,z4,z5,z6])],[(0,[z106,z23,z2,z54,z4,z5]),(0,[z63,z2,z18,z4,z5,z19]),(0,[z1,z2,z3,z5,z126,z1102]),(0,[z833,z1,z2,z3,z5,z126]),(0,[z20,z7,z2,z3,z21,z5]),(0,[z98,z1,z24,z4,z5,z306]),(0,[z1,z2,z3,z4,z5,z1103]),(0,[z566,z1,z3,z4,z82,z6]),(0,[z103,z1,z3,z4,z245,z104]),(0,[z1,z2,z4,z722,z37,z6])],[(0,[z98,z1,z24,z4,z5,z73]),(0,[z88,z1,z2,z56,z5,z6])],[(0,[z1104,z1,z2,z4,z5,z6]),(0,[z7,z146,z2,z3,z4,z87]),(0,[z1,z2,z3,z4,z5,z1105])],[(0,[z1,z2,z3,z1106,z5,z6]),(0,[z23,z1,z3,z120,z4,z5]),(0,[z204,z1,z2,z4,z276,z5])]],
   [[(0,[z1,z2,z3,z4,z1107,z6]),(0,[z1,z2,z3,z293,z4,z5]),(0,[z1,z2,z323,z5,z37,z6]),(0,[z1,z2,z3,z105,z717,z6])],[(0,[z1,z1108,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z91]),(0,[z23,z1,z2,z3,z950,z5]),(0,[z1,z311,z3,z4,z5,z28]),(0,[z1,z2,z3,z4,z1109,z6]),(0,[z1,z2,z3,z4,z1110,z6]),(0,[z1111,z1,z2,z3,z4,z5]),(0,[z1112,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z722,z6]),(0,[z1,z2,z3,z49,z717,z6])],[(0,[z1,z2,z3,z4,z5,z1113]),(0,[z1,z2,z3,z4,z1021,z6]),(0,[z1,z2,z3,z1114,z4,z6]),(0,[z1115,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1116]),(0,[z23,z508,z2,z3,z4,z5]),(0,[z1,z2,z3,z215,z5,z180]),(0,[z1,z2,z1117,z3,z4,z5])],[(0,[z1,z2,z1118,z3,z4,z5]),(0,[z1119,z7,z1,z2,z3,z5]),(0,[z1,z2,z3,z390,z5,z16]),(0,[z1,z2,z3,z5,z484,z16])],[(0,[z237,z1,z3,z4,z5,z6]),(0,[z1,z2,z751,z4,z5,z6]),(0,[z1120,z1,z2,z3,z4,z5])],[(0,[z450,z160,z1,z2,z3,z6]),(0,[z7,z2,z3,z4,z5,z193]),(0,[z1,z2,z3,z4,z730,z6]),(0,[z1,z94,z2,z3,z4,z748])],[(0,[z2,z762,z3,z4,z5,z6]),(0,[z1,z806,z3,z4,z5,z6]),(0,[z1,z2,z4,z82,z282,z6]),(0,[z1,z2,z3,z4,z96,z123])],[(0,[z1,z2,z1121,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1122]),(0,[z1,z2,z4,z5,z1123,z6]),(0,[z23,z2,z3,z4,z5,z752]),(0,[z98,z1,z24,z4,z116,z6]),(0,[z1124,z1,z2,z3,z4,z5])]],
   [[(0,[z227,z1,z3,z4,z10,z6]),(0,[z7,z1,z46,z3,z4,z10]),(0,[z1125,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z717,z51,z6]),(0,[z1,z2,z3,z259,z5,z16])],[(0,[z1,z224,z3,z4,z82,z6]),(0,[z1,z2,z3,z4,z5,z1126]),(0,[z1,z3,z4,z10,z104,z123]),(0,[z1,z2,z3,z49,z335,z6])],[(0,[z40,z57,z3,z4,z5,z58]),(0,[z1,z2,z1127,z4,z5,z6]),(0,[z1,z2,z3,z1128,z4,z5]),(0,[z88,z1,z2,z550,z5,z6]),(0,[z103,z1,z3,z4,z5,z786]),(0,[z1,z2,z3,z323,z5,z964])],[(0,[z1,z2,z3,z1129,z4,z5]),(0,[z66,z7,z2,z3,z4,z8]),(0,[z23,z410,z1,z2,z3,z5]),(0,[z1,z244,z3,z990,z5,z6]),(0,[z1,z2,z3,z4,z5,z1130])],[(0,[z1,z2,z3,z4,z544,z6]),(0,[z1,z2,z3,z4,z1131,z6]),(0,[z1,z3,z1132,z4,z5,z6]),(0,[z20,z176,z1,z2,z5,z6]),(0,[z43,z7,z1,z3,z84,z5]),(0,[z1,z2,z3,z4,z5,z551]),(0,[z303,z1,z3,z4,z82,z6])],[(0,[z1,z3,z4,z36,z128,z6]),(0,[z1,z2,z3,z4,z5,z1133])],[(0,[z129,z1,z3,z4,z5,z6]),(0,[z63,z2,z750,z4,z5,z6]),(0,[z176,z7,z1,z2,z4,z5]),(0,[z23,z43,z1,z3,z84,z5]),(0,[z1,z2,z4,z5,z1134,z6]),(0,[z1,z2,z3,z4,z245,z104])],[(0,[z1,z2,z3,z816,z5,z6]),(0,[z1,z2,z3,z4,z5,z1135]),(0,[z1,z2,z3,z4,z1136,z5]),(0,[z1,z2,z3,z1137,z5,z6]),(0,[z20,z2,z3,z127,z21,z6]),(0,[z1,z2,z3,z4,z748,z6])]],
   [[(0,[z7,z1,z2,z3,z138,z5]),(0,[z7,z2,z3,z4,z5,z645]),(0,[z7,z2,z519,z3,z4,z5]),(1,[z1,z3,z990,z5,z6])],[(0,[z1,z2,z3,z4,z1138,z5]),(0,[z106,z682,z2,z4,z5,z6]),(0,[z23,z1,z2,z3,z323,z5]),(0,[z1,z2,z3,z215,z96,z5]),(0,[z1,z2,z3,z4,z778,z6])],[(1,[z1,z3,z4,z730,z6]),(0,[z88,z1,z2,z233,z5,z6]),(0,[z1,z2,z15,z62,z335,z6])],[(0,[z1139,z1,z2,z3,z4,z5]),(0,[z23,z2,z3,z4,z275,z5]),(0,[z2,z3,z4,z5,z6,z1140]),(0,[z1,z2,z1141,z4,z5,z6]),(0,[z1,z2,z3,z200,z5,z16])],[(0,[z23,z2,z3,z586,z4,z5]),(0,[z1142,z1,z2,z3,z4,z6])],[(0,[z1,z2,z1143,z3,z5,z6]),(0,[z1,z2,z62,z349,z5,z6]),(0,[z1,z2,z3,z319,z5,z6]),(0,[z23,z146,z2,z3,z4,z87]),(0,[z1144,z2,z3,z4,z5,z6])],[(0,[z98,z1,z24,z4,z5,z6]),(0,[z1145,z1,z2,z3,z4,z5]),(0,[z1,z2,z49,z105,z282,z6])],[(0,[z1,z2,z3,z4,z1146,z6]),(0,[z7,z1,z2,z4,z276,z5]),(0,[z1,z383,z3,z4,z5,z6]),(0,[z1,z2,z3,z1147,z4,z5]),(0,[z1,z2,z3,z49,z105,z166])]],
   [[(0,[z1,z2,z3,z1148,z5,z6]),(0,[z1,z2,z3,z4,z5,z1149]),(0,[z1,z2,z3,z4,z1150,z6]),(0,[z1,z2,z3,z4,z1151,z6]),(0,[z1,z3,z990,z84,z5,z6])],[(0,[z1,z3,z462,z4,z202,z5]),(0,[z1152,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z200,z215,z5]),(0,[z1153,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z82,z182,z6]),(0,[z1,z3,z4,z5,z28,z786]),(0,[z1,z653,z3,z4,z5,z28]),(0,[z1,z1154,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z166])],[(0,[z1,z2,z89,z3,z4,z5]),(0,[z1,z3,z4,z1155,z5,z6]),(0,[z20,z2,z3,z21,z5,z6]),(0,[z199,z176,z1,z2,z5,z6]),(0,[z1,z2,z3,z4,z116,z73])],[(0,[z52,z762,z3,z4,z5,z6]),(0,[z160,z1,z3,z120,z4,z6]),(0,[z265,z1,z3,z120,z4,z5]),(0,[z1,z2,z3,z293,z299,z4]),(0,[z1,z2,z3,z4,z145,z353]),(0,[z1,z2,z4,z5,z1156,z6]),(1,[z1,z3,z4,z245,z104]),(0,[z1,z2,z3,z4,z5,z1157]),(0,[z1,z2,z3,z4,z1158,z6])],[(0,[z1,z2,z3,z4,z1159,z6]),(0,[z12,z2,z3,z296,z5,z6]),(0,[z1160,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z96,z455]),(0,[z1,z2,z3,z4,z748,z5])],[(0,[z40,z1,z3,z4,z449,z6]),(0,[z1,z2,z3,z4,z1161,z6]),(0,[z1,z3,z4,z1162,z5,z6]),(0,[z1,z2,z3,z200,z5,z801]),(0,[z1,z2,z3,z254,z5,z92])],[(0,[z2,z3,z4,z5,z6,z1163]),(0,[z1,z9,z3,z4,z5,z28])],[(0,[z52,z552,z3,z4,z5,z6]),(0,[z40,z3,z587,z4,z5,z6]),(0,[z1,z2,z3,z4,z1093,z6]),(0,[z1,z2,z3,z1061,z5,z6]),(0,[z23,z1,z46,z3,z4,z10]),(0,[z23,z2,z3,z319,z5,z235]),(0,[z1164,z1,z2,z3,z4,z5]),(0,[z7,z1,z2,z3,z4,z438])]],
   [[(0,[z1,z2,z1165,z4,z5,z6]),(0,[z106,z450,z1,z2,z5,z6]),(0,[z20,z237,z3,z21,z5,z6]),(0,[z203,z1,z2,z3,z462,z4]),(0,[z23,z221,z2,z3,z4,z5]),(0,[z1166,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1167,z6]),(0,[z1,z3,z83,z990,z5,z6])],[],[(0,[z1168,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1169]),(0,[z237,z204,z1,z3,z4,z5]),(0,[z1,z2,z3,z1170,z4,z5])],[(0,[z1,z2,z3,z1171,z5,z6]),(0,[z1,z2,z1172,z4,z5,z6])],[(0,[z1,z2,z3,z4,z544,z58]),(0,[z450,z53,z1,z3,z5,z6]),(0,[z81,z7,z1,z2,z4,z37]),(0,[z1,z2,z3,z4,z5,z1173])],[(0,[z40,z57,z3,z4,z5,z167]),(0,[z1,z2,z3,z4,z5,z1174]),(0,[z1,z2,z3,z4,z5,z1175]),(0,[z23,z1,z2,z3,z995,z5]),(0,[z1,z244,z3,z83,z5,z6]),(0,[z1,z2,z3,z49,z280,z6])],[(0,[z7,z1,z2,z3,z4,z544]),(0,[z53,z1,z3,z293,z4,z5]),(0,[z1,z2,z3,z4,z5,z1176]),(0,[z1,z3,z4,z5,z10,z118]),(0,[z1,z2,z298,z5,z51,z6])],[(0,[z1,z2,z3,z4,z5,z1177]),(0,[z23,z1,z2,z3,z138,z5]),(0,[z1,z2,z3,z4,z5,z1178]),(0,[z1,z2,z3,z4,z177,z306]),(0,[z98,z410,z1,z24,z5,z6]),(0,[z1,z2,z3,z4,z449,z353]),(0,[z88,z1,z2,z3,z5,z166])]],
   [[(0,[z1,z2,z3,z882,z5,z6]),(0,[z1,z2,z3,z4,z177,z73]),(0,[z1,z483,z3,z4,z10,z6])],[(0,[z1,z2,z3,z4,z1179,z6]),(0,[z450,z63,z1,z2,z5,z6]),(0,[z1,z2,z3,z4,z1180,z6]),(0,[z176,z1,z2,z4,z127,z6]),(0,[z7,z1,z3,z4,z1065,z5]),(0,[z1,z2,z3,z4,z5,z73]),(1,[z1,z3,z4,z5,z786])],[(0,[z1,z2,z3,z4,z1181,z6]),(0,[z20,z203,z2,z3,z21,z6]),(0,[z12,z7,z2,z3,z13,z5]),(0,[z1,z2,z3,z4,z5,z1182]),(0,[z1,z2,z3,z1183,z5,z6])],[(0,[z1,z2,z3,z864,z5,z6]),(0,[z1,z2,z3,z4,z5,z1184]),(0,[z7,z1,z2,z3,z319,z5]),(0,[z1040,z1,z3,z4,z5,z6]),(0,[z43,z1,z3,z84,z145,z6]),(0,[z1185,z1,z3,z4,z5,z6]),(0,[z1,z1186,z3,z4,z5,z6]),(0,[z1187,z1,z2,z3,z4,z5]),(0,[z88,z1,z2,z230,z5,z6]),(0,[z1,z2,z3,z4,z5,z860]),(0,[z1,z2,z3,z4,z748,z123])],[(0,[z20,z204,z2,z3,z21,z5]),(0,[z1,z1188,z3,z4,z5,z6]),(0,[z1,z2,z3,z49,z626,z6]),(0,[z1,z2,z1189,z4,z5,z6])],[(0,[z1,z2,z1190,z4,z5,z6]),(0,[z1,z2,z3,z926,z5,z6]),(0,[z1,z244,z3,z85,z5,z6]),(0,[z1,z2,z3,z4,z82,z118]),(0,[z1,z2,z3,z1191,z4,z5])],[(0,[z23,z1,z2,z4,z276,z5]),(0,[z1,z94,z2,z3,z215,z5]),(0,[z7,z309,z2,z3,z4,z5]),(0,[z1,z2,z3,z5,z1192,z6]),(0,[z72,z155,z1,z2,z5,z17])],[(0,[z1,z2,z3,z4,z1193,z6]),(0,[z1,z1194,z2,z3,z4,z6]),(0,[z1,z2,z3,z1195,z5,z6]),(0,[z1196,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1197,z6])]],
   [[(0,[z1,z2,z3,z4,z127,z6]),(0,[z23,z1,z2,z1172,z4,z5]),(0,[z1119,z1,z2,z3,z5,z6]),(0,[z7,z1,z383,z3,z4,z5]),(0,[z1,z2,z4,z5,z282,z6]),(0,[z1,z2,z3,z335,z51,z6])],[(0,[z1,z2,z3,z4,z5,z1198]),(0,[z1,z2,z3,z4,z5,z1199]),(0,[z106,z265,z2,z54,z4,z5]),(0,[z1,z2,z3,z4,z5,z1200]),(0,[z1,z2,z3,z4,z97,z123])],[(0,[z1,z2,z3,z4,z1201,z5]),(0,[z23,z53,z1,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1202]),(0,[z1,z2,z3,z4,z447,z6]),(0,[z1,z2,z3,z4,z642,z123]),(0,[z1203,z1,z2,z3,z4,z5])],[(0,[z52,z23,z90,z3,z4,z5]),(0,[z199,z1,z2,z3,z462,z5]),(0,[z1,z2,z3,z4,z5,z119]),(0,[z1,z2,z3,z4,z1204,z6])],[(0,[z1,z2,z3,z4,z5,z1205]),(0,[z450,z1,z3,z120,z5,z6]),(0,[z1,z3,z299,z120,z4,z6]),(0,[z1206,z1,z2,z3,z4,z5]),(0,[z23,z1,z2,z1089,z4,z5]),(0,[z23,z1,z2,z3,z983,z5]),(0,[z1,z94,z2,z3,z4,z11]),(0,[z1207,z1,z2,z3,z4,z5])],[(0,[z23,z1,z2,z3,z827,z5]),(0,[z1208,z1,z2,z3,z4,z5]),(0,[z607,z1,z2,z4,z5,z17])],[(0,[z1,z2,z3,z4,z5,z1209]),(0,[z1,z2,z3,z5,z1102,z6]),(0,[z23,z7,z2,z3,z215,z5]),(0,[z23,z1,z2,z3,z4,z438]),(0,[z7,z1,z2,z15,z62,z5]),(0,[z1,z3,z4,z97,z5,z123])],[(0,[z160,z265,z1,z2,z3,z4]),(0,[z1,z2,z3,z138,z5,z6]),(0,[z1,z2,z3,z1210,z5,z6]),(0,[z43,z1,z3,z84,z449,z6]),(0,[z1,z2,z3,z1211,z5,z6])]]]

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
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 527).take 531) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1058).take 178) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1236)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [527, 531, 178] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 113).take 112).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 225).take 31).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [113, 112, 31] = true :=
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

end PEqualNP.Outside.L_meta_87931

theorem PEqualNP.Outside.L_meta_87931 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264008 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87931.solve