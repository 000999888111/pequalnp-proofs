import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87941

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
  Nat.testBit (3941264040 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0002b0ad6c6df1c2#64 ++ 0x00005615ad8dbe38#64 ++ 0xf9c7f1fffcfff1c6#64 ++ 0xff38fe3fff9ffe38#64 : BitVec 256),
   (0x32998663151c36d9#64 ++ 0x065330cc62a386db#64 ++ 0xfeb98e631f1c7fff#64 ++ 0x5fd731cc63e38fff#64 : BitVec 256),
   (0x0d2e0b83a2e05b68#64 ++ 0x81a5c170745c0b6d#64 ++ 0xff3e0f83e3e07ffb#64 ++ 0x9fe7c1f07c7c0fff#64 : BitVec 256),
   (0x4fc00df403b681b0#64 ++ 0x49f801be8076d036#64 ++ 0x5fc00ffc03ff81fb#64 ++ 0xebf801ff807ff03f#64 : BitVec 256),
   (0x67f7d00003db6c00#64 ++ 0x2cfefa00007b6d80#64 ++ 0xeffff00003fffe03#64 ++ 0xfdfffe00007fffc0#64 : BitVec 256),
   (0x97fd6f5ad8000000#64 ++ 0x12ffadeb5b000000#64 ++ 0x77fffffffc000004#64 ++ 0x0effffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z1 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z2 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z3 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z4 : W := mkw 0x67f7500003d34c00 0x2cfeea00007a6980 0x077e700003e38e01 0xa0efce00007c71c0

def z5 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z6 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x77fffffffc000004 0x0effffffff800000

def z7 : W := mkw 0x200290a5257df7db 0x04005214a4afbefb 0x8800000003fffffb 0xf1000000007fffff

def z8 : W := mkw 0x052c2b0ac8000000 0x00a5856159000000 0x77fffffffc000004 0x0effffffff800000

def z9 : W := mkw 0x08080b0280000228 0x8101016050000045 0x00000e0000000038 0x000001c000000007

def z10 : W := mkw 0x67f7f08c6bfbed02 0x2cfefe118d7f7da0 0xeffff19ce3fffe03 0xfdfffe339c7fffc0

def z11 : W := mkw 0x0002b0096c497042 0x000056012d892e08 0xa007f003fc007004 0x1400fe007f800e00

def z12 : W := mkw 0x002e0203a0405a48 0x8005c04074080b49 0xa03e0003e0007e00 0x1407c0007c000fc0

def z13 : W := mkw 0x72d1d460151f2491 0x2e5a3a8c02a3e492 0x00c1f0601c1f8004 0x60183e0c0383f000

def z14 : W := mkw 0x10080663140412d9 0x020100cc6280825b 0x10000e631c0001fc 0x020001cc6380003f

def z15 : W := mkw 0x77ffd66317df7ed9 0x2efffacc62fbefdb 0xfffffe631fffffff 0xffffffcc63ffffff

def z16 : W := mkw 0x30198223151c36d9 0x0603304462a386db 0xa83980031f1c7fff 0x5507300063e38fff

def z17 : W := mkw 0x3299a6ef7d3cb7db 0x065334ddefa796fb 0xfeb98fffff1c7fff 0x5fd731ffffe38fff

def z18 : W := mkw 0x000200a52064d1c0 0x00004014a40c9a38 0xf9c601ffe0fff1c2 0xff38c03ffc1ffe38

def z19 : W := mkw 0x2000800104083649 0x04001000208106c9 0x8000000000007e00 0x1000000000000fc0

def z20 : W := mkw 0x0000b02c4c0da082 0x000016058981b410 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z21 : W := mkw 0x0d2c0b0282800a28 0x81a5816050500145 0x06380e0003000e39 0x00c701c0006001c7

def z22 : W := mkw 0xbfffeffbfffc7ff9 0x97fffdff7fff8fff 0xfffffffffffc7fff 0xdfffffffffff8fff

def z23 : W := mkw 0x0000b02d4c0db0c2 0x00001605a981b618 0xf8c1f07f1c1ff1c6 0x7f183e0fe383fe38

def z24 : W := mkw 0x6002902107df7ed9 0x2c00520420fbefdb 0x8800000003fffffb 0xf1000000007fffff

def z25 : W := mkw 0x052e0203a2c05a48 0x80a5c04074580b49 0xef3e0003e3e07e03 0x9de7c0007c7c0fc0

def z26 : W := mkw 0x000290a5246df1c2 0x00005214a48dbe38 0x8800000000fff1c2 0xf1000000001ffe38

def z27 : W := mkw 0x6ff7dd5003db6c30 0x6dfefbaa007b6d86 0xeffffe0003fffe3b 0xfdffffc0007fffc7

def z28 : W := mkw 0x1299064210000000 0x025320c842000000 0x76b98e631c000004 0x0ed731cc63800000

def z29 : W := mkw 0xb7fdef7bdd1c36d9 0x16ffbdef7ba386db 0xffffffffff1c7fff 0x5fffffffffe38fff

def z30 : W := mkw 0x97ff6fdbf8605140 0x12ffedfb7f0c0a28 0xfffffffffce071c6 0x9fffffffff9c0e38

def z31 : W := mkw 0x00009024040da082 0x000012048081b410 0x00000000001f8000 0x600000000003f000

def z32 : W := mkw 0x000210842061c102 0x00004210840c3820 0x0000000000e38000 0xa0000000001c7000

def z33 : W := mkw 0x9fff4fd3b2e05b68 0x93ffe9fa765c0b6d 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z34 : W := mkw 0x3019820314083649 0x06033040628106c9 0xfe398e031f007fff 0x1fc731c063e00fff

def z35 : W := mkw 0x92992f5ad8000000 0x125325eb5b000000 0x76b98ffffc000004 0x0ed731ffff800000

def z36 : W := mkw 0x0d260981a2e05b68 0x81a4c130345c0b6d 0x89060180e3e07ffb 0x9120c0301c7c0fff

def z37 : W := mkw 0x9008220ad8000000 0x120104415b000000 0x00000003fc000004 0x000000007f800000

def z38 : W := mkw 0x000020ac48248180 0x0000041589049030 0x79c7f1fffcff81c6 0xef38fe3fff9ff038

def z39 : W := mkw 0xdffd6ffedbb681b0 0x5bffadffdb76d036 0x7fffffffffff81ff 0xeffffffffffff03f

def z40 : W := mkw 0x0000200848000000 0x0000040109000000 0x2007f003fc000004 0x0400fe007f800000

def z41 : W := mkw 0x0000200848000000 0x0000040109000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z42 : W := mkw 0x67d18000039a2400 0x0cfa300000734480 0xeff9800003fffe03 0xfdff3000007fffc0

def z43 : W := mkw 0x4800008402a28120 0x4900001080545024 0x0000000000e38000 0xa0000000001c7000

def z44 : W := mkw 0x92bd664ad8000000 0x1257acc95b000000 0x76bffe63fc000004 0x0ed7ffcc7f800000

def z45 : W := mkw 0xd7ff7f5adac34800 0x3affefeb5b586900 0x77fffffffce38004 0xaeffffffff9c7000

def z46 : W := mkw 0x62d1d474011fa490 0x6c5a3a8e8023f492 0x00c1f07c001f8000 0x60183e0f8003f000

def z47 : W := mkw 0x0d2e0b82a2e04b28 0x81a5c170545c0965 0x073e0f80e3e00e39 0x80e7c1f01c7c01c7

def z48 : W := mkw 0x0002308c6861c102 0x000046118d0c3820 0x0146719ce0e38000 0xa028ce339c1c7000

def z49 : W := mkw 0x0008020300001248 0x0001004060000249 0xfe380e0303007ffb 0x1fc701c060600fff

def z50 : W := mkw 0x052c0b0280000000 0x00a5816050000000 0x773e0f83e0000000 0x0ee7c1f07c000000

def z51 : W := mkw 0x3299064211100619 0x065320c8422200c3 0x76b98e631f000e3d 0x0ed731cc63e001c7

def z52 : W := mkw 0x0002000000404000 0x0000400000080800 0xe906000000e07002 0x9d20c000001c0e00

def z53 : W := mkw 0x0802008022e04920 0x81004010045c0924 0x0000000000e00000 0x80000000001c0000

def z54 : W := mkw 0x0002308d6861d142 0x00004611ad0c3a28 0xf946719fe0e3f1c2 0xbf28ce33fc1c7e38

def z55 : W := mkw 0xdfd16dfc5bb681b0 0x5bfa2dbf8b76d036 0x5fc1fffc1fff81ff 0xebf83fff83fff03f

def z56 : W := mkw 0x0002000120405040 0x0000400024080a08 0xa0060003e0007000 0x1400c0007c000e00

def z57 : W := mkw 0x100826ef7c2493db 0x020104ddef84927b 0x10000ffffc0001fc 0x020001ffff80003f

def z58 : W := mkw 0x329bb6ef7d7df7db 0x065376ddefafbefb 0xffffffffffffffff 0xffffffffffffffff

def z59 : W := mkw 0x77f7d46017df6c91 0x2efefa8c02fbed92 0xeffff0601ffffe07 0xfdfffe0c03ffffc0

def z60 : W := mkw 0x3291b46c5d1da493 0x0652368d8ba3b492 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z61 : W := mkw 0x1299064210000000 0x025320c842000000 0x06380e0000000000 0x00c701c000000000

def z62 : W := mkw 0x000000a400248180 0x0000001480049030 0x59c001fc00ff81c2 0xeb38003f801ff038

def z63 : W := mkw 0x3019820314083649 0x06033040628106c9 0xa03980031c007e04 0x1407300063800fc0

def z64 : W := mkw 0x67ffd20303db7e48 0x2cfffa40607b6fc9 0xfffffe0303fffffb 0xffffffc0607fffff

def z65 : W := mkw 0x480000a403b681b0 0x490000148076d036 0x0800000003ff81fb 0xe1000000007ff03f

def z66 : W := mkw 0x0000008400208100 0x0000001080041020 0x0140019c00e38000 0xa0280033801c7000

def z67 : W := mkw 0x4fc00d5003920030 0x49f801aa00724006 0x4fc00e0003ff803b 0xe9f801c0007ff007

def z68 : W := mkw 0x2037d00000496c00 0x2406fa0000092d80 0xa03ff00000007e00 0x1407fe0000000fc0

def z69 : W := mkw 0x90082f7bdc0412d9 0x120105ef7b80825b 0x10000ffffc0001fc 0x020001ffff80003f

def z70 : W := mkw 0x028004e401348190 0x0050009c80269032 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z71 : W := mkw 0x97ffff5bfc497042 0x12ffffeb7f892e08 0xf7fffffffc007004 0x1effffffff800e00

def z72 : W := mkw 0xf7ffff5adbdb6c00 0x3effffeb5b7b6d80 0xfffffffffffffe07 0xffffffffffffffc0

def z73 : W := mkw 0x47c0000003920000 0x08f8000000724000 0x4fc0000003ff8003 0xe9f80000007ff000

def z74 : W := mkw 0x6ff7ddf403ffedb0 0x6dfefbbe807ffdb6 0xfffffffc03fffffb 0xffffffff807fffff

def z75 : W := mkw 0x67f5400003920c00 0x2cfea80000724180 0x0638000003000e01 0x00c70000006001c0

def z76 : W := mkw 0x6ff54df403b68db0 0x6dfea9be8076d1b6 0x5ff80ffc03ff8ffb 0xebff01ff807ff1ff

def z77 : W := mkw 0x4d40099402a28120 0x49a8013280545024 0x0140019c00e38000 0xa0280033801c7000

def z78 : W := mkw 0x0000000000000000 0x0000000000000000 0x5e000e00030001fb 0x0bc001c00060003f

def z79 : W := mkw 0x20008021051c36d9 0x0400100420a386db 0x88000000031c7ffb 0x5100000000638fff

def z80 : W := mkw 0x85646918c8000000 0x10ac8d2319000000 0x0146719ce0000000 0x0028ce339c000000

def z81 : W := mkw 0x37d98f73151c36d9 0x06fb31ee62a386db 0xfff98fff1f1c7fff 0x5fff31ffe3e38fff

def z82 : W := mkw 0x07f7f0ad6c6df1c2 0x00fefe15ad8dbe38 0xfffff1fffcfff1c6 0xfffffe3fff9ffe38

def z83 : W := mkw 0x0002008120605140 0x00004010240c0a28 0xf9060183e0e071c2 0x9f20c0307c1c0e38

def z84 : W := mkw 0x3299064211100619 0x065320c8422200c3 0x06380e0003000e39 0x00c701c0006001c7

def z85 : W := mkw 0x480290a527fff1f2 0x49005214a4fffe3e 0x8800000003fff1fb 0xf1000000007ffe3f

def z86 : W := mkw 0x4fc00d5003920030 0x49f801aa00724006 0x06000e0003000039 0x00c001c000600007

def z87 : W := mkw 0xdffd6f5adb920030 0x5bffadeb5b724006 0x77ffffffff00003d 0x0effffffffe00007

def z88 : W := mkw 0x6526900003db6c00 0x2ca4d200007b6d80 0xef3e000003fffe03 0xfde7c000007fffc0

def z89 : W := mkw 0x4566500002c34800 0x28acca0000586900 0x0146700000e38000 0xa028ce00001c7000

def z90 : W := mkw 0x2002b0ad6d7df7db 0x04005615adafbefb 0xf9c7f1ffffffffff 0xff38fe3fffffffff

def z91 : W := mkw 0x18080ff7142493f9 0x430101fee284927f 0x10000fff1c0001fc 0x020001ffe380003f

def z92 : W := mkw 0x0d2c0b8282a00b28 0x81a5817050540165 0x5f380f8003e00ffb 0x8be701f0007c01ff

def z93 : W := mkw 0x07f5600848000000 0x00feac0109000000 0x77fff1fffc000004 0x0efffe3fff800000

def z94 : W := mkw 0x67f7f0ad6ffffdc2 0x2cfefe15adffffb8 0xfffff1ffffffffc7 0xfffffe3ffffffff8

def z95 : W := mkw 0x2037f0ad6c6dfdc2 0x2406fe15ad8dbfb8 0xf9fff1fffcffffc6 0xff3ffe3fff9ffff8

def z96 : W := mkw 0x052e0b83a0605140 0x00a5c170740c0a28 0xff3e0f83e0e071c2 0x9fe7c1f07c1c0e38

def z97 : W := mkw 0x62d1d000011b2400 0x2c5a3a0000236480 0x00c1f000001f8000 0x60183e000003f000

def z98 : W := mkw 0x0d2e0ba7a2e4dbe8 0x81a5c174f45c9b7d 0xfffe0fffe3fffffb 0xffffc1fffc7fffff

def z99 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0xa63ff00003007e01 0x14c7fe0000600fc0

def z100 : W := mkw 0x32bf8663b55c7ed9 0x8657f0cc76ab8fdb 0xfebf8e63ff1c7fff 0x5fd7f1cc7fe38fff

def z101 : W := mkw 0x0280046001140090 0x0050008c00228012 0x5e800e60031c01fb 0x4bd001cc0063803f

def z102 : W := mkw 0x6566d00003db6c00 0x2cacda00007b6d80 0x8946700003fffe03 0xf128ce00007fffc0

def z103 : W := mkw 0x10080663140412d9 0x020100cc6280825b 0xfe380e631f007fff 0x1fc701cc63e00fff

def z104 : W := mkw 0x0000b02c4c0da082 0x000016058981b410 0x71c7f1fffc1f8004 0x6e38fe3fff83f000

def z105 : W := mkw 0x00029021044d70c0 0x000052042089ae18 0xf9c7f0631cfff1c6 0xff38fe0c639ffe38

def z106 : W := mkw 0xdffd4f5293920030 0x5bffa9ea52724006 0x06380e0003000039 0x00c701c000600007

def z107 : W := mkw 0x4fc29df403ffe1b0 0x49f853be807ffc36 0xffc7fffc03fff1fb 0xfff8ffff807ffe3f

def z108 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x16000ffc030001f9 0x02c001ff8060003f

def z109 : W := mkw 0x0002900000496000 0x0000520000092c00 0xe9c7f00000fff002 0xfd38fe00001ffe00

def z110 : W := mkw 0x0000000000000000 0x0000000000000000 0xee38000003007e03 0x1dc7000000600fc0

def z111 : W := mkw 0x0d260980a2e04920 0x81a4c130145c0924 0x01060180e0e00000 0x8020c0301c1c0000

def z112 : W := mkw 0x0800099400208120 0x4100013280041024 0x0000019c00000000 0x0000003380000000

def z113 : W := mkw 0x0fc00df4002481b0 0x41f801be80049036 0x57c00ffc000001f8 0x0af801ff8000003f

def z114 : W := mkw 0x000290a5246df1c2 0x00005214a48dbe38 0xe9c7f00000fff1c2 0xfd38fe00001ffe38

def z115 : W := mkw 0x0d26398ceae1c922 0x81a4c7319d5c3924 0x0146719ce0e38000 0xa028ce339c1c7000

def z116 : W := mkw 0x0d2ebbafeeedfbea 0x81a5d775fdddbf7d 0xffffffffffffffff 0xffffffffffffffff

def z117 : W := mkw 0x0526000002c04800 0x00a4c00000580900 0x0106000000e00000 0x8020c000001c0000

def z118 : W := mkw 0x0002000002c04800 0x0000400000580900 0x8800000003e07e03 0x91000000007c0fc0

def z119 : W := mkw 0x8d666998eae04920 0x91accd331d5c0924 0x0146719ce0e00000 0x8028ce339c1c0000

def z120 : W := mkw 0x4ff54df403b681b0 0x49fea9be8076d036 0x7ffffffc03ff81fb 0xefffffff807ff03f

def z121 : W := mkw 0x07f5400000000000 0x00fea80000000000 0x67fff00000000000 0x0cfffe0000000000

def z122 : W := mkw 0x48000df403b681b0 0x490001be8076d036 0x18000ffc03ff81fb 0xe30001ff807ff03f

def z123 : W := mkw 0x0002b00848496000 0x0000560109092c00 0xf9c7f1fffcfff006 0xff38fe3fff9ffe00

def z124 : W := mkw 0x0524000002800800 0x00a4800000500100 0x0638000003000e01 0x00c70000006001c0

def z125 : W := mkw 0x000020ad6c2491c2 0x00000415ad849238 0x100001fffc0001c4 0x0200003fff800038

def z126 : W := mkw 0x000000a400248180 0x0000001480049030 0x0800000000ff81c2 0xe1000000001ff038

def z127 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x06f9fe7c1c000004 0x00df3fcf83800000

def z128 : W := mkw 0x3299b66f5d1db6db 0x065336cdeba3b6db 0xfef9fe7f1f1fffff 0x7fdf3fcfe3e3ffff

def z129 : W := mkw 0x002c020280000a08 0x8005804050000141 0x0038000000000e00 0x00070000000001c0

def z130 : W := mkw 0x4fee0ff7a3f6dbf8 0xc9fdc1fef47edb7f 0xfffe0fffe3fffffb 0xffffc1fffc7fffff

def z131 : W := mkw 0x7fd98ff717beb7f9 0x4ffb31fee2f7d6ff 0xfff98fff1fffffff 0xffff31ffe3ffffff

def z132 : W := mkw 0x8d6e6b9beae05b68 0x91adcd737d5c0b6d 0xff7e7f9fe3e07ffb 0x9fefcff3fc7c0fff

def z133 : W := mkw 0x1299264a58000000 0x025324c94b000000 0x77fffffffc000004 0x0effffffff800000

def z134 : W := mkw 0x0d2e2b8beae05b68 0x81a5c5717d5c0b6d 0xffffffffffe07fff 0x9ffffffffffc0fff

def z135 : W := mkw 0x97fd4f5290000000 0x12ffa9ea52000000 0x06380e0000000000 0x00c701c000000000

def z136 : W := mkw 0x2291800001182400 0x0452300000230480 0xeeb98000031c7e03 0x5dd7300000638fc0

def z137 : W := mkw 0x2d3fdb83a2e97f68 0xa5a7fb70745d2fed 0xff3fff83e3e07ffb 0x9fe7fff07c7c0fff

def z138 : W := mkw 0x4fc00dd403b28130 0x49f801ba80765026 0x07400f9c03e38039 0xa0e801f3807c7007

def z139 : W := mkw 0x97ff7fdef861c102 0x12ffeffbdf0c3820 0x77fffffffce38004 0xaeffffffff9c7000

def z140 : W := mkw 0x92fd665ad8000000 0x125faccb5b000000 0x20fff07ffc000004 0x041ffe0fff800000

def z141 : W := mkw 0x6ffd4b0283920e28 0xadffa960507241c5 0x06380e0003000e39 0x00c701c0006001c7

def z142 : W := mkw 0x0d260980a2e04920 0x81a4c130145c0924 0x5f060f80e3e001fb 0x8be0c1f01c7c003f

def z143 : W := mkw 0x0a800df4013481b0 0x415001be80269036 0x5e800ffc031c01fb 0x4bd001ff8063803f

def z144 : W := mkw 0x07c00d5000000000 0x00f801aa00000000 0x57c00ffc00000000 0x0af801ff80000000

def z145 : W := mkw 0x903d620ad8000000 0x1207ac415b000000 0x203ff003fc000004 0x0407fe007f800000

def z146 : W := mkw 0x0000000100001248 0x0000000020000249 0x8800000003007ffb 0x1100000000600fff

def z147 : W := mkw 0xb2d1e4785d1c2491 0x165a3c8f0ba38492 0x00c1f07c1c1c0004 0x40183e0f83838000

def z148 : W := mkw 0x0d080b83a2a01368 0x81a101707454026d 0x5f000f83e3e001fb 0x8be001f07c7c003f

def z149 : W := mkw 0x67f7dd5003db6c00 0x2cfefbaa007b6d80 0xfffffffc03fffe03 0xffffffff807fffc0

def z150 : W := mkw 0xc5667918cac34800 0x38accf2319586900 0x0146719ce0e38000 0xa028ce339c1c7000

def z151 : W := mkw 0x0d2e8ba3a6ec7be8 0x81a5d17474dd8f7d 0xffbf8fe3fffc7fff 0xdff7f1fc7fff8fff

def z152 : W := mkw 0x80002918c8000000 0x1000052319000000 0x0000019ce0000000 0x000000339c000000

def z153 : W := mkw 0x00088223040c32c8 0x0001104460818659 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z154 : W := mkw 0x6000000003920c00 0x2c00000000724180 0x0000000003000e01 0x00000000006001c0

def z155 : W := mkw 0x92d1645858000000 0x125a2c8b0b000000 0x00c1f07c1c000004 0x00183e0f83800000

def z156 : W := mkw 0x80246008c8000000 0x10048c0119000000 0x00067000e0000000 0x0000ce001c000000

def z157 : W := mkw 0x77fd464213920e19 0x2effa8c8427241c3 0x06380e0003000e39 0x00c701c0006001c7

def z158 : W := mkw 0x0000900000092000 0x0000120000012400 0x00c1f000001f8000 0x60183e000003f000

def z159 : W := mkw 0x42c0047401168090 0x4858008e8022d012 0x00c0007c001f8000 0x6018000f8003f000

def z160 : W := mkw 0x0002b0096c497042 0x000056012d892e08 0xe9c7f003fcfff006 0xfd38fe007f9ffe00

def z161 : W := mkw 0x6037d00003db6c00 0x2c06fa00007b6d80 0xa83ff00003fffe03 0xf507fe00007fffc0

def z162 : W := mkw 0x32918460151c2491 0x0652308c02a38492 0x008180601c1c0004 0x4010300c03838000

def z163 : W := mkw 0x42c004f401368190 0x4858009e8026d032 0x59c001fc00ff81c2 0xeb38003f801ff038

def z164 : W := mkw 0x67f7d02107df7cc0 0x2cfefa0420fbef98 0xfffff0631fffffc7 0xfffffe0c63fffff8

def z165 : W := mkw 0x0002900000496000 0x0000520000092c00 0x8800000000fff002 0xf1000000001ffe00

def z166 : W := mkw 0x9ffd4f5292800a28 0x93ffa9ea52500145 0x06380e0003000e39 0x00c701c0006001c7

def z167 : W := mkw 0xf7f7f4585bdb6c00 0x3efefe8b0b7b6d80 0xeffff07c1ffffe07 0xfdfffe0f83ffffc0

def z168 : W := mkw 0x4d400df402a681b0 0x49a801be8054d036 0x11400ffc00e381f8 0xa22801ff801c703f

def z169 : W := mkw 0x47c0046003960090 0x08f8008c0072c012 0x5fc00e6003ff81fb 0xebf801cc007ff03f

def z170 : W := mkw 0x6002900003db6c00 0x2c005200007b6d80 0x8800000003fffe03 0xf1000000007fffc0

def z171 : W := mkw 0x07c00df400248180 0x00f801be80049030 0x5fc00ffc00ff81c2 0xebf801ff801ff038

def z172 : W := mkw 0x00260000a0404800 0x8004c00014080900 0x00060000e0000000 0x0000c0001c000000

def z173 : W := mkw 0xb7fdef5ad9182400 0x16ffbdeb5b230480 0xffffffffff1c7e07 0x5fffffffffe38fc0

def z174 : W := mkw 0x77ffd64213db6c00 0x2efffac8427b6d80 0xfffffe631ffffe07 0xffffffcc63ffffc0

def z175 : W := mkw 0x00080203a0001248 0x8001004074000249 0x00000003e0000000 0x000000007c000000

def z176 : W := mkw 0x6ff7d08123fb7f68 0xadfefa10247f6fed 0xeffff00003fffffb 0xfdfffe00007fffff

def z177 : W := mkw 0x4566708c6ae3c902 0x28acce118d5c7920 0x0146719ce0e38000 0xa028ce339c1c7000

def z178 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0x01c7f00000ff8000 0xe038fe00001ff000

def z179 : W := mkw 0x0008020200000000 0x0001004040000000 0x76380e0300000000 0x0ec701c060000000

def z180 : W := mkw 0x08080b83a0201368 0x810101707404026d 0x10000f83e00001f8 0x020001f07c00003f

def z181 : W := mkw 0x6fffdb83a3fb7f68 0xadfffb70747f6fed 0xffffff83e3fffffb 0xfffffff07c7fffff

def z182 : W := mkw 0x4002100002c34800 0x2800420000586900 0x0000000000e38000 0xa0000000001c7000

def z183 : W := mkw 0x0000000000000000 0x0000000000000000 0x71060183e0000000 0x0e20c0307c000000

def z184 : W := mkw 0x0526900002c96800 0x00a4d20000592d00 0xeffff00003fffe03 0xfdfffe00007fffc0

def z185 : W := mkw 0x2037f0096c497c42 0x2406fe012d892f88 0xa03ff003fc007e04 0x1407fe007f800fc0

def z186 : W := mkw 0x77fdc663179e3ed9 0x2effb8cc62f3c7db 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z187 : W := mkw 0x329b96e7357df7db 0x065372dce6afbefb 0xfeb98e631fffffff 0xffd731cc63ffffff

def z188 : W := mkw 0x0d00098002a00120 0x01a0013000540024 0x5f000f8003e001fb 0x8be001f0007c003f

def z189 : W := mkw 0x5fd90ff613b681b0 0x4bfb21fec276d036 0x7ff98fff1fff81ff 0xefff31ffe3fff03f

def z190 : W := mkw 0x4fc2bdfd6ffff1f2 0x49f857bfadfffe3e 0xffc7fffffffff1ff 0xfff8fffffffffe3f

def z191 : W := mkw 0x2037d00000496c00 0x2406fa0000092d80 0xe9fff00000fffe02 0xfd3ffe00001fffc0

def z192 : W := mkw 0x90082f5ad8000000 0x120105eb5b000000 0x10000ffffc000004 0x020001ffff800000

def z193 : W := mkw 0x000ab2af6c6df3ca 0x00015655ed8dbe79 0xffffffffffffffff 0xffffffffffffffff

def z194 : W := mkw 0x3fbf8fe3b7fc7ff9 0x87f7f1fc76ff8fff 0xffbf8fe3fffc7fff 0xdff7f1fc7fff8fff

def z195 : W := mkw 0x0fc00dd002a00120 0x01f801ba00540024 0x5fc00ffc03e001fb 0x8bf801ff807c003f

def z196 : W := mkw 0x080a028322e05b68 0x81014050645c0b6d 0xfe380e0303e07ffb 0x9fc701c0607c0fff

def z197 : W := mkw 0x08000df4002481b0 0x410001be80049036 0x10000ffc000001f8 0x020001ff8000003f

def z198 : W := mkw 0xf7fd4f5293920c00 0x3effa9ea52724180 0x06380e0003000e01 0x00c701c0006001c0

def z199 : W := mkw 0x3fbd0f4293900e39 0x87f7a1e8527201c7 0x06380e0003000e39 0x00c701c0006001c7

def z200 : W := mkw 0x0d0009a402a481a0 0x01a0013480549034 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z201 : W := mkw 0x000a028320605348 0x00014050640c0a69 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z202 : W := mkw 0x97d16d5858000000 0x12fa2dab0b000000 0x57c1fffc1c000004 0x0af83fff83800000

def z203 : W := mkw 0x2000000001100619 0x04000000002200c3 0x0000000003000e39 0x00000000006001c7

def z204 : W := mkw 0x67f7d46003df6c90 0x2cfefa8c007bed92 0xfffffe6003fffffb 0xffffffcc007fffff

def z205 : W := mkw 0x8566f9bdec6df1c2 0x10acdf37bd8dbe38 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z206 : W := mkw 0x3299864211182400 0x065330c842230480 0xfeb98e631f1c7e07 0x5fd731cc63e38fc0

def z207 : W := mkw 0x92d1645858000000 0x125a2c8b0b000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z208 : W := mkw 0x0d2c0b0282800a28 0x81a5816050500145 0x773e0f83e3000e39 0x0ee7c1f07c6001c7

def z209 : W := mkw 0x0d000df402a481b0 0x41a001be80549036 0x5f000ffc03e001fb 0x8be001ff807c003f

def z210 : W := mkw 0x903ff2affc6df1c2 0x1207fe55ff8dbe38 0xf9fff1fffcfff1c6 0xff3ffe3fff9ffe38

def z211 : W := mkw 0x000020096c001042 0x000004012d800208 0x00000003fc000004 0x000000007f800000

def z212 : W := mkw 0x67f7f0084bdb6c00 0x2cfefe01097b6d80 0xfffff1fffffffe07 0xfffffe3fffffffc0

def z213 : W := mkw 0x92d3f4fd7c6df1c2 0x125a7e9faf8dbe38 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z214 : W := mkw 0x3d3f8b83b6e87f69 0x87a7f17076dd0fed 0xff3f8f83ffe07fff 0x9fe7f1f07ffc0fff

def z215 : W := mkw 0x67f7f0096fdb7c42 0x2cfefe012dfb6f88 0xeffff003fffffe07 0xfdfffe007fffffc0

def z216 : W := mkw 0x0d02098122e05b68 0x81a04130245c0b6d 0xdf000f8003e07ffb 0x9be001f0007c0fff

def z217 : W := mkw 0xf7ffdf5293db6c00 0x3efffbea527b6d80 0xeffffe0003fffe03 0xfdffffc0007fffc0

def z218 : W := mkw 0xf7fd6f5adb920c00 0x3effadeb5b724180 0x77ffffffff000e05 0x0effffffffe001c0

def z219 : W := mkw 0xdffd4ff693b681b0 0x5bffa9fed276d036 0x5ff80ffc03ff81fb 0xebff01ff807ff03f

def z220 : W := mkw 0x301bb20b7c49764b 0x060376416f892ec9 0xa03ff003fc007e04 0x1407fe007f800fc0

def z221 : W := mkw 0x2293b0ad6d7df5c2 0x04527615adafbeb8 0xfffff1ffffffffc7 0xfffffe3ffffffff8

def z222 : W := mkw 0x052e020302c05a48 0x00a5c04060580b49 0xff3e0e0303e07ffb 0x9fe7c1c0607c0fff

def z223 : W := mkw 0x0000000000000000 0x0000000000000000 0x51c001fc00000000 0x0a38003f80000000

def z224 : W := mkw 0x97fd4f5290000000 0x12ffa9ea52000000 0x57f80ffc00000000 0x0aff01ff80000000

def z225 : W := mkw 0x72d98677151eb6d9 0x4e5b30cee2a3d6db 0xfef98e7f1f1fffff 0x7fdf31cfe3e3ffff

def z226 : W := mkw 0x02c0045000000000 0x0058008a00000000 0x00c0007c00000000 0x0018000f80000000

def z227 : W := mkw 0xffffffdbfbfb7f68 0xbffffffb7f7f6fed 0xffffffffffffffff 0xffffffffffffffff

def z228 : W := mkw 0x4d6e0b97a2e2db68 0xc9adc172f45c5b6d 0xff7e0f9fe3e3fffb 0xbfefc1f3fc7c7fff

def z229 : W := mkw 0x67c2900003db6c00 0x2cf85200007b6d80 0xcfc0000003fffe03 0xf9f80000007fffc0

def z230 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x077e7f9ce0000000 0x00efcff39c000000

def z231 : W := mkw 0x85646918c8000000 0x10ac8d2319000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z232 : W := mkw 0x07f7d00000496000 0x00fefa0000092c00 0xeffff00000fff002 0xfdfffe00001ffe00

def z233 : W := mkw 0x7fff8ff7b7fefff9 0xcffff1fef6ffdfff 0xffff8fffffffffff 0xfffff1ffffffffff

def z234 : W := mkw 0xb7fd6f5ad9100619 0x16ffadeb5b2200c3 0x77ffffffff000e3d 0x0effffffffe001c7

def z235 : W := mkw 0x07c00d5000000000 0x00f801aa00000000 0x06000e0000000000 0x00c001c000000000

def z236 : W := mkw 0x1291044010000000 0x0252208802000000 0x008180601c000004 0x0010300c03800000

def z237 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0x10818e631c1c01fc 0x421031cc6383803f

def z238 : W := mkw 0x4d665980a2e34920 0xa9accb30145c6924 0x01467180e0e38000 0xa028ce301c1c7000

def z239 : W := mkw 0x4fc80ff7a3b693f8 0xc9f901fef476d27f 0x5fc00fffe3ff81fb 0xebf801fffc7ff03f

def z240 : W := mkw 0xfffdefffdfbeb7f9 0x5fffbdfffbf7d6ff 0xffffffffffffffff 0xffffffffffffffff

def z241 : W := mkw 0x0526000002c04800 0x00a4c00000580900 0xef3e000003e07e03 0x9de7c000007c0fc0

def z242 : W := mkw 0x280280a127fc7ff9 0x8500501424ff8fff 0x8800000003fc7ffb 0xd1000000007f8fff

def z243 : W := mkw 0x00008021040c30c0 0x0000100420818618 0xf88180631c1c71c6 0x5f10300c63838e38

def z244 : W := mkw 0x97fd6f5bd8001248 0x12ffadeb7b000249 0xffffffffff007fff 0x1fffffffffe00fff

def z245 : W := mkw 0x4fc20df523f6dbf8 0xc9f841bea47edb7f 0xdfc00ffc03fffffb 0xfbf801ff807fffff

def z246 : W := mkw 0x0000a0ad6c2cb1c2 0x00001415ad859638 0xf88181fffc1c71c6 0x5f10303fff838e38

def z247 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z248 : W := mkw 0x0000000000000000 0x0000000000000000 0x708180631c000004 0x0e10300c63800000

def z249 : W := mkw 0x0fff4b83a2e05b68 0x81ffe970745c0b6d 0xffffff83e3e07ffb 0x9ffffff07c7c0fff

def z250 : W := mkw 0x0d2e9b83a2e97b68 0x81a5d370745d2f6d 0xffffff83e3fffffb 0xfffffff07c7fffff

def z251 : W := mkw 0x729b966317df7ed9 0x2e5372cc62fbefdb 0xfeb98e631fffffff 0xffd731cc63ffffff

def z252 : W := mkw 0x6fd1ddf403bfa5b0 0x6dfa3bbe8077f4b6 0x5fc1fffc03ff81fb 0xebf83fff807ff03f

def z253 : W := mkw 0x002e0203a0405a48 0x8005c04074080b49 0xfe3e0e03e3007ffb 0x1fc7c1c07c600fff

def z254 : W := mkw 0x4feebfffeffffbfa 0xc9fdd7fffdffff7f 0xffffffffffffffff 0xffffffffffffffff

def z255 : W := mkw 0x0000200848000000 0x0000040109000000 0x0146719ce0000000 0x0028ce339c000000

def z256 : W := mkw 0xf7fffffffffffdc2 0x3effffffffffffb8 0xffffffffffffffc7 0xfffffffffffffff8

def z257 : W := mkw 0x2d2e8ba3a7fc7ff9 0x85a5d17474ff8fff 0xff3e0f83e3fc7ffb 0xdfe7c1f07c7f8fff

def z258 : W := mkw 0x7fd90ff613b687b9 0x4ffb21fec276d0f7 0x5ff80ffc03ff8ffb 0xebff01ff807ff1ff

def z259 : W := mkw 0x30198223140c36c9 0x06033044628186d9 0xf8b980631c1c7fc6 0x5f17300c63838ff8

def z260 : W := mkw 0x97fffffffc6df1c2 0x12ffffffff8dbe38 0xfffffffffcfff1c6 0xffffffffff9ffe38

def z261 : W := mkw 0x07fd4b0280000000 0x00ffa96050000000 0x77ffff83e0000000 0x0efffff07c000000

def z262 : W := mkw 0x952c2f5ad8000000 0x12a585eb5b000000 0x773e0ffffc000004 0x0ee7c1ffff800000

def z263 : W := mkw 0x08080b83a0201368 0x810101707404026d 0xfe380f83e3007ffb 0x1fc701f07c600fff

def z264 : W := mkw 0x6293900003db6c00 0x2c527200007b6d80 0xeeb9800003fffe03 0xfdd73000007fffc0

def z265 : W := mkw 0x0d00090002800020 0x01a0012000500004 0x06000e0003000039 0x00c001c000600007

def z266 : W := mkw 0x052c0b0280000000 0x00a5816050000000 0x06380e0000000000 0x00c701c000000000

def z267 : W := mkw 0x4fc02dfd6fb691f2 0x49f805bfadf6d23e 0x5fc00fffffff81ff 0xebf801fffffff03f

def z268 : W := mkw 0x07f54d5000000000 0x00fea9aa00000000 0x77fffffc00000000 0x0effffff80000000

def z269 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x0e000e0003ff81fb 0xe1c001c0007ff03f

def z270 : W := mkw 0x7fdbbfff7ffff7fb 0x4ffb77ffeffffeff 0xffffffffffffffff 0xffffffffffffffff

def z271 : W := mkw 0x62d3d00003db6c00 0x2c5a7a00007b6d80 0x88c1f00003fffe03 0xf1183e00007fffc0

def z272 : W := mkw 0x0802008122e05b68 0x81004010245c0b6d 0x8800000003e07ffb 0x91000000007c0fff

def z273 : W := mkw 0x4d4009b403b681b0 0x49a801368076d036 0x0940019c03ff81fb 0xe1280033807ff03f

def z274 : W := mkw 0x3299a66b5d1c36d9 0x065334cd6ba386db 0xffffffffff1c7fff 0x5fffffffffe38fff

def z275 : W := mkw 0x082e0b83a0605b68 0x8105c170740c0b6d 0xb03e0f83e0007ff8 0x1607c1f07c000fff

def z276 : W := mkw 0x67f5d000039b2c00 0x2cfeba0000736580 0x06f9f000031f8e01 0x60df3e000063f1c0

def z277 : W := mkw 0x4fc00dd003b20130 0x49f801ba00764026 0x5f000f8003e001fb 0x8be001f0007c003f

def z278 : W := mkw 0x72d9d663151f36d9 0x2e5b3acc62a3e6db 0xfef9fe631f1fffff 0x7fdf3fcc63e3ffff

def z279 : W := mkw 0x97fd4f5290000000 0x12ffa9ea52000000 0x67fffe0000000000 0x0cffffc000000000

def z280 : W := mkw 0x08000df4002481b0 0x410001be80049036 0x59c00ffc00ff81fa 0xeb3801ff801ff03f

def z281 : W := mkw 0x0002900124497042 0x0000520024892e08 0x8000000000007000 0x1000000000000e00

def z282 : W := mkw 0x6fc08df507beb7f9 0x4df811bea0f7d6ff 0xdfc00ffc03fffffb 0xfbf801ff807fffff

def z283 : W := mkw 0x002eb20bec497a4a 0x8005d6417d892f49 0xa03ff003fc007e04 0x1407fe007f800fc0

def z284 : W := mkw 0x0000202c4c048082 0x0000040589809010 0x0000007c1c000004 0x0000000f83800000

def z285 : W := mkw 0x67f7d0a527fffdc2 0x2cfefa14a4ffffb8 0xeffff00003ffffc3 0xfdfffe00007ffff8

def z286 : W := mkw 0x20088223051c36d9 0x0401104460a386db 0xfe380e03031c7ffb 0x5fc701c060638fff

def z287 : W := mkw 0x1fbf0fc3b2e05b68 0x83f7e1f8765c0b6d 0xffbf8fe3ffe07fff 0x9ff7f1fc7ffc0fff

def z288 : W := mkw 0x4fec0ff683b68bb8 0xc9fd81fed076d177 0x5ff80ffc03ff8ffb 0xebff01ff807ff1ff

def z289 : W := mkw 0x67ffd203a3db7e48 0xacfffa40747b6fc9 0xeffff003e3fffe03 0xfdfffe007c7fffc0

def z290 : W := mkw 0x903f620bf8405a48 0x9207ec417f080b49 0xa03ff003fc007e04 0x1407fe007f800fc0

def z291 : W := mkw 0x0fae0fe3a3f45bf8 0x81f5c1fc747e8b7f 0xffbe0fe3e3fc7ffb 0xdff7c1fc7c7f8fff

def z292 : W := mkw 0x4fee0fd3a3f25b78 0xc9fdc1fa747e4b6f 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z293 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0xa13e0183e0e07e00 0x9427c0307c1c0fc0

def z294 : W := mkw 0x6ff54d5003920c30 0x6dfea9aa00724186 0x06380e0003000e39 0x00c701c0006001c7

def z295 : W := mkw 0xfffffffedbffedb0 0x7fffffffdb7ffdb6 0xffffffffffffffff 0xffffffffffffffff

def z296 : W := mkw 0x080290a526edfbea 0x81005214a4ddbf7d 0x8800000003fffffb 0xf1000000007fffff

def z297 : W := mkw 0x052e0b03a0405a48 0x80a5c16074080b49 0xf73e0f83e0007e00 0x1ee7c1f07c000fc0

def z298 : W := mkw 0x4fc02dfc4bb681b0 0x49f805bf8976d036 0x7fc7ffffffff81ff 0xeff8fffffffff03f

def z299 : W := mkw 0x32918460151c2491 0x0652308c02a38492 0xeeb980601f1c7e07 0x5dd7300c03e38fc0

def z300 : W := mkw 0x3a9b86e337fc7ff9 0x875370dc66ff8fff 0xfeb98e631ffc7fff 0xdfd731cc63ff8fff

def z301 : W := mkw 0x9fff6fdbfae05b68 0x93ffedfb7f5c0b6d 0xffffffffffe07fff 0x9ffffffffffc0fff

def z302 : W := mkw 0x0002b0896c697142 0x000056112d8d2e28 0xf907f183fce071c6 0x9f20fe307f9c0e38

def z303 : W := mkw 0x97f5645858000000 0x12feac8b0b000000 0x67fff07c1c000004 0x0cfffe0f83800000

def z304 : W := mkw 0x2291000001100400 0x0452200000220080 0x0638000003000e01 0x00c70000006001c0

def z305 : W := mkw 0x0008020300001248 0x0001004060000249 0x10000e03000001f8 0x020001c06000003f

def z306 : W := mkw 0x1299064310001248 0x025320c862000249 0xfeb98e631f007fff 0x1fd731cc63e00fff

def z307 : W := mkw 0xb7fd4f5291100619 0x16ffa9ea522200c3 0x06380e0003000e39 0x00c701c0006001c7

def z308 : W := mkw 0x2000800001182400 0x0400100000230480 0x88000000031c7e03 0x5100000000638fc0

def z309 : W := mkw 0x97fd6f7bdc0412d9 0x12ffadef7b80825b 0x77fffffffc0001fc 0x0effffffff80003f

def z310 : W := mkw 0x329b86e3357c77d9 0x065370dc66af8efb 0xffbf8fe3fffc7fff 0xdff7f1fc7fff8fff

def z311 : W := mkw 0x0002b08d6c69f142 0x00005611ad8d3e28 0xa147f19ffce3f004 0xb428fe33ff9c7e00

def z312 : W := mkw 0x4800000003920030 0x4900000000724006 0x0000000003000039 0x0000000000600007

def z313 : W := mkw 0x12998663140c30c0 0x025330cc62818618 0xfeb98e631c1c71c6 0x5fd731cc63838e38

def z314 : W := mkw 0xd7fd6f7ed9168090 0x5affadefdb22d012 0x77fffffffc1f8004 0x6effffffff83f000

def z315 : W := mkw 0x4802b0ad6ffff1f2 0x49005615adfffe3e 0xf9c7f1fffffff1ff 0xff38fe3ffffffe3f

def z316 : W := mkw 0x08082bafec2493ea 0x81010575fd84927d 0x10000ffffc0001fc 0x020001ffff80003f

def z317 : W := mkw 0x0002b08c6869e102 0x000056118d0d3c20 0xe9c7f19ce0fff002 0xfd38fe339c1ffe00

def z318 : W := mkw 0x903d6f5ad8000000 0x1207adeb5b000000 0x303ffffffc000004 0x0607ffffff800000

def z319 : W := mkw 0x0000200848000000 0x0000040109000000 0x00c1f07c1c000004 0x00183e0f83800000

def z320 : W := mkw 0x00008021040c30c0 0x0000100420818618 0x88000000001c71c2 0x5100000000038e38

def z321 : W := mkw 0x000080a5042cb1c0 0x00001014a0859638 0xf9c181ff1cfff1c6 0xff38303fe39ffe38

def z322 : W := mkw 0x2002900000496c00 0x2400520000092d80 0x8000000000007e00 0x1000000000000fc0

def z323 : W := mkw 0x3fbf0fc3b3f05f79 0x87f7e1f8767e0bef 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z324 : W := mkw 0xb299af7bdd1c36d9 0x165335ef7ba386db 0xfeb98fffff1c7fff 0x5fd731ffffe38fff

def z325 : W := mkw 0x92d1f47c5c0da082 0x125a3e8f8b81b410 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z326 : W := mkw 0x3291044011100411 0x0652208802220082 0x0000000000000000 0x0000000000000000

def z327 : W := mkw 0x92d1445010000000 0x125a288a02000000 0x0000000000000000 0x0000000000000000

def z328 : W := mkw 0x0d2e2bafeee4dbea 0x81a5c575fddc9b7d 0xff3e0fffffe07fff 0x9fe7c1fffffc0fff

def z329 : W := mkw 0x9fff6fdafae04920 0x93ffedfb5f5c0924 0x77fffffffce00004 0x8effffffff9c0000

def z330 : W := mkw 0x6ff7d98003fb6d20 0x2dfefb30007f6da4 0xffffff8003fffffb 0xfffffff0007fffff

def z331 : W := mkw 0x052e0b0282c04800 0x00a5c16050580900 0xff3e0f83e3e07e03 0x9fe7c1f07c7c0fc0

def z332 : W := mkw 0x903d620ad8000000 0x1207ac415b000000 0x71fff1fffc000004 0x0e3ffe3fff800000

def z333 : W := mkw 0x3299864211182619 0x065330c8422304c3 0xeeb98e00031c7e3b 0x5dd731c000638fc7

def z334 : W := mkw 0x0d260981a2e05960 0x81a4c130345c0b2c 0xf9060183e0e071c2 0x9f20c0307c1c0e38

def z335 : W := mkw 0x0000800104083040 0x0000100020810608 0xa00180031c007004 0x1400300063800e00

def z336 : W := mkw 0x08000d5000000030 0x410001aa00000006 0x00000e0000000038 0x000001c000000007

def z337 : W := mkw 0x203fd203a0497e48 0xa407fa4074092fc9 0xa03ff003e0007e00 0x1407fe007c000fc0

def z338 : W := mkw 0x0d2e0b82a2e04920 0x81a5c170545c0924 0x773e0f83e0e00000 0x8ee7c1f07c1c0000

def z339 : W := mkw 0x0000800000082000 0x0000100000010400 0xe8818000001c7002 0x5d10300000038e00

def z340 : W := mkw 0x0002300868414002 0x000046010d082800 0x00067000e0000000 0x0000ce001c000000

def z341 : W := mkw 0xdfff6ffffbf6dbf8 0xdbffedffff7edb7f 0xffffffffffffffff 0xffffffffffffffff

def z342 : W := mkw 0x0524000000000000 0x00a4800000000000 0x673e000000000000 0x0ce7c00000000000

def z343 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0x980001fffcfff1c6 0xf300003fff9ffe38

def z344 : W := mkw 0x27b7800003d86c00 0x04f6f000007b0d80 0xefbf800003fc7e03 0xddf7f000007f8fc0

def z345 : W := mkw 0x00000021040410c0 0x0000000420808218 0x100000631c0001c4 0x0200000c63800038

def z346 : W := mkw 0xcd64699ccaa28120 0x59ac8d3399545024 0x0146719ce0e38000 0xa028ce339c1c7000

def z347 : W := mkw 0x67f7f02c4fdfec82 0x2cfefe0589fbfd90 0xeffff07c1ffffe07 0xfdfffe0f83ffffc0

def z348 : W := mkw 0x000000a5242491c2 0x00000014a4849238 0x00000000000001c0 0x0000000000000038

def z349 : W := mkw 0x30198663140c36d9 0x060330cc628186db 0xb0398e631c007ffc 0x160731cc63800fff

def z350 : W := mkw 0x98082ffed82481b0 0x530105ffdb049036 0x10000ffffc0001fc 0x020001ffff80003f

def z351 : W := mkw 0x0000002000040080 0x0000000400008010 0x58800060001c01c2 0x4b10000c00038038

def z352 : W := mkw 0x0d26008122e05b68 0x81a4c010245c0b6d 0xef3e000003e07ffb 0x9de7c000007c0fff

def z353 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0x8e380e0003e07ffb 0x91c701c0007c0fff

def z354 : W := mkw 0x8566799ce861c102 0x10accf339d0c3820 0x0146719ce0e38000 0xa028ce339c1c7000

def z355 : W := mkw 0x62d3f0ad6d7ff5c2 0x2c5a7e15adaffeb8 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z356 : W := mkw 0x0564400000000000 0x00ac880000000000 0x0146700000000000 0x0028ce0000000000

def z357 : W := mkw 0xcfe46dfccbb681b0 0x59fc8dbf9976d036 0x5fc67ffce3ff81fb 0xebf8cfff9c7ff03f

def z358 : W := mkw 0x0035400000000000 0x0006a80000000000 0x203ff00000000000 0x0407fe0000000000

def z359 : W := mkw 0x329b9663155d76d9 0x065372cc62abaedb 0xfffffe631fffffff 0xffffffcc63ffffff

def z360 : W := mkw 0x0540091000000000 0x00a8012200000000 0x0140019c00000000 0x0028003380000000

def z361 : W := mkw 0x0000002400048080 0x0000000480009010 0x00c0007c001f8000 0x6018000f8003f000

def z362 : W := mkw 0xf7fdff5ad91b2400 0x3effbfeb5b236480 0x77fffffffc1f8004 0x6effffffff83f000

def z363 : W := mkw 0x000020ad6c2491c2 0x00000415ad849238 0x59c001fffcff81c6 0xeb38003fff9ff038

def z364 : W := mkw 0x2293900001596400 0x04527200002b2c80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z365 : W := mkw 0x07c02d5848000000 0x00f805ab09000000 0x77c7fffffc000004 0x0ef8ffffff800000

def z366 : W := mkw 0x07f5400000000000 0x00fea80000000000 0x0638000000000000 0x00c7000000000000

def z367 : W := mkw 0x3fbfbfeffffdfffb 0x87f7f7fdffffbfff 0xffffffffffffffff 0xffffffffffffffff

def z368 : W := mkw 0xe7f7f918cbdb6c00 0x3cfeff23197b6d80 0xeffff19ce3fffe03 0xfdfffe339c7fffc0

def z369 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0xb007f1fffc0071c4 0x1600fe3fff800e38

def z370 : W := mkw 0xd7fd6f5adb920000 0x1affadeb5b724000 0x7fffffffffff8007 0xeffffffffffff000

def z371 : W := mkw 0x1008064210000000 0x020100c842000000 0x10000e631c000004 0x020001cc63800000

def z372 : W := mkw 0x4fc80ff703b693f8 0x49f901fee076d27f 0xfff80fff03fffffb 0xffff01ffe07fffff

def z373 : W := mkw 0x4040001400028000 0x4808000280005000 0x0040001c00038000 0x2008000380007000

def z374 : W := mkw 0x07c00d7001140090 0x00f801ae00228012 0x5fc00ffc031c01fb 0x4bf801ff8063803f

def z375 : W := mkw 0x0000300c48018002 0x0000060189003000 0x0040701c00038000 0x20080e0380007000

def z376 : W := mkw 0x62f7d000015b6c00 0x2c5efa00002b6d80 0xa0fff000001ffe00 0x741ffe000003ffc0

def z377 : W := mkw 0x2035400000000c00 0x2406a80000000180 0x0038000000000e00 0x00070000000001c0

def z378 : W := mkw 0x67f7d47403dfec90 0x6cfefa8e807bfd92 0xeffff07c03fffe03 0xfdfffe0f807fffc0

def z379 : W := mkw 0x4000002401168090 0x480000048022d012 0x00000000001f8000 0x600000000003f000

def z380 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x16380ffffc000004 0x02c701ffff800000

def z381 : W := mkw 0x0000002001140090 0x0000000400228012 0x08000000031c01fb 0x410000000063803f

def z382 : W := mkw 0x17d90f5210000000 0x02fb21ea42000000 0x77f98fff1c000004 0x0eff31ffe3800000

def z383 : W := mkw 0x4d40091002820020 0x49a8012200504004 0x0000000000000000 0x0000000000000000

def z384 : W := mkw 0x002eb2afec6dfbca 0x8005d655fd8dbf79 0xf9fff1fffcffffc6 0xff3ffe3fff9ffff8

def z385 : W := mkw 0x0802b0ad6eedfbea 0x81005615adddbf7d 0xf9c7f1ffffffffff 0xff38fe3fffffffff

def z386 : W := mkw 0x4d42b9bd6eeff1e2 0x49a85737adddfe3c 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z387 : W := mkw 0x3299820315183649 0x0653304062a306c9 0xeeb980031f1c7e07 0x5dd7300063e38fc0

def z388 : W := mkw 0x000020ad6c2491c2 0x00000415ad849238 0x71c7f1fffc0001c4 0x0e38fe3fff800038

def z389 : W := mkw 0x9d2e2fdbfae05b68 0x93a5c5fb7f5c0b6d 0xff3e0fffffe07fff 0x9fe7c1fffffc0fff

def z390 : W := mkw 0x32bfd663155d7ed9 0x2657facc62abafdb 0xfebffe631f1c7fff 0x5fd7ffcc63e38fff

def z391 : W := mkw 0x4d6e5b83a2e35b68 0xa9adcb70745c6b6d 0xff7e7f83e3e3fffb 0xbfefcff07c7c7fff

def z392 : W := mkw 0x3299064311101659 0x065320c8622202cb 0xfe380e0303007ffb 0x1fc701c060600fff

def z393 : W := mkw 0x1019020210000000 0x0203204042000000 0x203980031c000004 0x0407300063800000

def z394 : W := mkw 0x600290a527fffdc2 0x2c005214a4ffffb8 0x8800000003ffffc3 0xf1000000007ffff8

def z395 : W := mkw 0x20008021051c36d9 0x0400100420a386db 0xf88180631f1c7fff 0x5f10300c63e38fff

def z396 : W := mkw 0x4fc0bdfc4fbfa1b2 0x49f817bf89f7f436 0x5fc1fffc1fff81ff 0xebf83fff83fff03f

def z397 : W := mkw 0x7fd98f73179e36f9 0x4ffb31ee62f3c6df 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z398 : W := mkw 0x00080b0280000000 0x0001016050000000 0x10000f83e0000000 0x020001f07c000000

def z399 : W := mkw 0x90082f5ad8000000 0x120105eb5b000000 0x71c7fffffc000004 0x0e38ffffff800000

def z400 : W := mkw 0x0002308c6861c102 0x000046118d0c3820 0x71c7f1fffce38004 0xae38fe3fff9c7000

def z401 : W := mkw 0x97fdff7edc0da082 0x12ffbfefdb81b410 0x77fffffffc1f8004 0x6effffffff83f000

def z402 : W := mkw 0x4fc08df507beb1f0 0x49f811bea0f7d63e 0xffc18fff1ffff1ff 0xfff831ffe3fffe3f

def z403 : W := mkw 0x900abffffc6df1c2 0x120157ffff8dbe38 0xf9c7fffffcfff1c6 0xff38ffffff9ffe38

def z404 : W := mkw 0x7fd18df417bea5b1 0x4ffa31be82f7d4b6 0x5fc18ffc1fff81ff 0xebf831ff83fff03f

def z405 : W := mkw 0x1299066211140090 0x025320cc42228012 0x7eb98e631f1c01ff 0x4fd731cc63e3803f

def z406 : W := mkw 0x0002008120605140 0x00004010240c0a28 0x8800000000e071c2 0x91000000001c0e38

def z407 : W := mkw 0x6002900003db6c00 0x2c005200007b6d80 0xe9c7f00003fffe03 0xfd38fe00007fffc0

def z408 : W := mkw 0x0282b4ed6d7df1d2 0x0050569dadafbe3a 0xffc7fffffffff1ff 0xfff8fffffffffe3f

def z409 : W := mkw 0x100ab6ef7c6df3db 0x020156ddef8dbe7b 0xf9c7fffffcfff1fe 0xff38ffffff9ffe3f

def z410 : W := mkw 0x4d660994a2e2c920 0xc9acc132945c5924 0x0146019ce0e38000 0xa028c0339c1c7000

def z411 : W := mkw 0x3a998ff7153cb7f9 0x475331fee2a796ff 0xfeb98fff1f1c7fff 0x5fd731ffe3e38fff

def z412 : W := mkw 0x47c0000003920000 0x08f8000000724000 0x0600000003000001 0x00c0000000600000

def z413 : W := mkw 0x47c2b0ad6ffff1c2 0x08f85615adfffe38 0xffc7f1fffffff1c7 0xfff8fe3ffffffe38

def z414 : W := mkw 0x47c00d5003920000 0x08f801aa00724000 0x5fc00ffc03ff8003 0xebf801ff807ff000

def z415 : W := mkw 0x0d2e9ba7a6edfbea 0x81a5d374f4ddbf7d 0xff3e0f83e3fffffb 0xffe7c1f07c7fffff

def z416 : W := mkw 0x42c0000001120000 0x0858000000224000 0x00c00000001f8000 0x601800000003f000

def z417 : W := mkw 0x47e6000003d24800 0x08fcc000007a4900 0xeffe000003fffe03 0xfdffc000007fffc0

def z418 : W := mkw 0x6802908123fb7f68 0xad005210247f6fed 0x8800000003fffffb 0xf1000000007fffff

def z419 : W := mkw 0x0800008120201368 0x810000102404026d 0x00000000000001f8 0x000000000000003f

def z420 : W := mkw 0x67ffdb0283db6c00 0x2cfffb60507b6d80 0xffffff83e3fffe03 0xfffffff07c7fffc0

def z421 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x263ffe03fc000004 0x04c7ffc07f800000

def z422 : W := mkw 0x303f8203b4487e49 0x8607f04076890fc9 0xa03f8003fc007e04 0x1407f0007f800fc0

def z423 : W := mkw 0x4d2e0ba7a3f6dbf8 0xc9a5c174f47edb7f 0xff3e0f83e3fffffb 0xffe7c1f07c7fffff

def z424 : W := mkw 0x6fd18df403bea5b0 0x4dfa31be8077d4b6 0xfff98ffc03fffffb 0xffff31ff807fffff

def z425 : W := mkw 0x22918460011c2490 0x0452308c00238492 0xfeb98e60031c7ffb 0x5fd731cc00638fff

def z426 : W := mkw 0x0d2ebb8beee97b6a 0x81a5d7717ddd2f6d 0xff3fff83ffe07fff 0x9fe7fff07ffc0fff

def z427 : W := mkw 0x0280000001100000 0x0050000000220000 0x4e800000031c0003 0x49d0000000638000

def z428 : W := mkw 0x329bb66b7d5d76db 0x065376cd6fabaedb 0xfebffe63ff1c7fff 0x5fd7ffcc7fe38fff

def z429 : W := mkw 0x8040601848000000 0x10080c0309000000 0x0040701c00000000 0x00080e0380000000

def z430 : W := mkw 0x9ffffffffeedfbea 0x93ffffffffddbf7d 0xffffffffffffffff 0xffffffffffffffff

def z431 : W := mkw 0x7fffdfe3b7ff7ff9 0xaffffbfc76ffefff 0xffffffe3ffffffff 0xfffffffc7fffffff

def z432 : W := mkw 0x000290a4006de180 0x00005214800dbc30 0xf9c7f1fc00fff1c2 0xff38fe3f801ffe38

def z433 : W := mkw 0x97f56d58d8000000 0x12feadab1b000000 0x01c7f1fcfc000004 0x0038fe3f9f800000

def z434 : W := mkw 0x000280a1246c71c0 0x00005014248d8e38 0xf98781e3fcfc71c6 0xdf30f03c7f9f8e38

def z435 : W := mkw 0x07ec0f5280000000 0x00fd81ea50000000 0x77fe0fffe0000000 0x0effc1fffc000000

def z436 : W := mkw 0x4540000002820000 0x08a8000000504000 0x0140000000e38000 0xa0280000001c7000

def z437 : W := mkw 0x5fc80ff717b693f9 0x4bf901fee2f6d27f 0x5fc00fff1fff81ff 0xebf801ffe3fff03f

def z438 : W := mkw 0x0000a0294c0c30c0 0x0000140529818618 0xf9c7f1fffc1c71c6 0x5f38fe3fff838e38

def z439 : W := mkw 0x4fc000a403b681b0 0x49f800148076d036 0x4fc0000003ff81fb 0xe9f80000007ff03f

def z440 : W := mkw 0x4fc00d5003920030 0x49f801aa00724006 0x57c00ffc03000039 0x0af801ff80600007

def z441 : W := mkw 0x1000046014040091 0x0200008c02808012 0x000000601c000004 0x0000000c03800000

def z442 : W := mkw 0x7fffdff717fffff9 0x6ffffbfee2ffffff 0xffffffff1fffffff 0xffffffffe3ffffff

def z443 : W := mkw 0x6fc29df403ffedb0 0x6df853be807ffdb6 0xdfc00ffc03fffffb 0xfbf801ff807fffff

def z444 : W := mkw 0x0d24090082800820 0x81a4812010500104 0x0000000000000000 0x0000000000000000

def z445 : W := mkw 0x0000000000000000 0x0000000000000000 0x49c0000000ff8002 0xe9380000001ff000

def z446 : W := mkw 0x0000000000000000 0x0000000000000000 0x61c7f00000000000 0x0c38fe0000000000

def z447 : W := mkw 0x98082fdbf8201368 0x930105fb7f04026d 0x10000ffffc0001fc 0x020001ffff80003f

def z448 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0x11060f83e0e001f8 0x8220c1f07c1c003f

def z449 : W := mkw 0x27f5c00001182400 0x04feb80000230480 0xeffff000031c7e03 0x5dfffe0000638fc0

def z450 : W := mkw 0x0d2c0b83a2a01b68 0x81a581707454036d 0x16380f83e3000ff9 0x02c701f07c6001ff

def z451 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0x8e380e00031c7ffb 0x51c701c000638fff

def z452 : W := mkw 0x303fd20314497e49 0x2607fa4062892fc9 0xa03ff0031c007e04 0x1407fe0063800fc0

def z453 : W := mkw 0xdffd6fdedaa28120 0x5bffadfbdb545024 0x77fffffffce38004 0xaeffffffff9c7000

def z454 : W := mkw 0x9ffd6f5ada800a28 0x93ffadeb5b500145 0x77ffffffff000e3d 0x0effffffffe001c7

def z455 : W := mkw 0x4fc23dfc6bf7c1b2 0x49f847bf8d7ef836 0x5fc67ffce3ff81fb 0xebf8cfff9c7ff03f

def z456 : W := mkw 0x0002900000496000 0x0000520000092c00 0xa007f00000007000 0x1400fe0000000e00

def z457 : W := mkw 0x2291800001182400 0x0452300000230480 0x00818000001c0000 0x4010300000038000

def z458 : W := mkw 0x2537d00002c96c00 0x24a6fa0000592d80 0xef3ff00003e07e03 0x9de7fe00007c0fc0

def z459 : W := mkw 0x9011600858000000 0x12022c010b000000 0x0001f0001c000004 0x00003e0003800000

def z460 : W := mkw 0x4a8004e403b681b0 0x4950009c8076d036 0x5e800e6003ff81fb 0xebd001cc007ff03f

def z461 : W := mkw 0x0800008002a00120 0x0100001000540024 0x0800000003e001fb 0x81000000007c003f

def z462 : W := mkw 0x07c2bdfd6c6df1c2 0x00f857bfad8dbe38 0xffc7fffffcfff1c6 0xfff8ffffff9ffe38

def z463 : W := mkw 0x6ff7d0a403ffedb0 0x6dfefa14807ffdb6 0xeffff00003fffffb 0xfdfffe00007fffff

def z464 : W := mkw 0x480000a403b681b0 0x490000148076d036 0x59c001fc03ff81fb 0xeb38003f807ff03f

def z465 : W := mkw 0x27f7d00000496c00 0x24fefa0000092d80 0xe7fff00000007e00 0x1cfffe0000000fc0

def z466 : W := mkw 0x080000a4002481b0 0x4100001480049036 0x00000000000001f8 0x000000000000003f

def z467 : W := mkw 0x3299864315183659 0x065330c862a306cb 0xa6398e031f007e3d 0x14c731c063e00fc7

def z468 : W := mkw 0x97c82f5ad8000000 0x12f905eb5b000000 0x57c00ffffc000004 0x0af801ffff800000

def z469 : W := mkw 0x4564400002820800 0x28ac880000504100 0x0000000000000000 0x0000000000000000

def z470 : W := mkw 0x000290a5246df1c2 0x00005214a48dbe38 0xf9060183e0fff1c2 0xff20c0307c1ffe38

def z471 : W := mkw 0x4566f0ad6eeff9c2 0x28acde15adddff38 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z472 : W := mkw 0x7a9986e717beb7f9 0x4f5330dce2f7d6ff 0xfeb98e631fffffff 0xffd731cc63ffffff

def z473 : W := mkw 0x000230ad6c65d1c2 0x00004615ad8cba38 0x114671fffce381c4 0xa228ce3fff9c7038

def z474 : W := mkw 0x329986e7153cb7d9 0x065330dce2a796fb 0xfff98fff1fffffff 0xffff31ffe3ffffff

def z475 : W := mkw 0x0500000002800000 0x00a0000000500000 0x4f00000003e00003 0x89e00000007c0000

def z476 : W := mkw 0x8564491080000000 0x10ac892210000000 0x0000000000000000 0x0000000000000000

def z477 : W := mkw 0x22918021051c34c0 0x0452300420a38698 0xfeb980631f1c7fc7 0x5fd7300c63e38ff8

def z478 : W := mkw 0x0000200848000000 0x0000040109000000 0x100001fffc000004 0x0200003fff800000

def z479 : W := mkw 0x6ff7d980a3fb6d20 0xadfefb30147f6da4 0xeffff180e3fffe03 0xfdfffe301c7fffc0

def z480 : W := mkw 0x000230ac6865c182 0x000046158d0cb830 0x59c671fce0ff81c2 0xeb38ce3f9c1ff038

def z481 : W := mkw 0xdffffffffffff1f2 0x5bfffffffffffe3e 0xfffffffffffff1ff 0xfffffffffffffe3f

def z482 : W := mkw 0x903d420290000000 0x1207a84052000000 0x0038000000000000 0x0007000000000000

def z483 : W := mkw 0x97fd620ad8000000 0x12ffac415b000000 0x67fff003fc000004 0x0cfffe007f800000

def z484 : W := mkw 0x1008064210000219 0x020100c842000043 0x00000e0000000038 0x000001c000000007

def z485 : W := mkw 0x0d02b9ad6eedf1e2 0x01a05735adddbe3c 0xffc7fffffffff1ff 0xfff8fffffffffe3f

def z486 : W := mkw 0xb2d9e67b5d1c36d9 0x165b3ccf6ba386db 0xfef9fe7f1f1c7fff 0x5fdf3fcfe3e38fff

def z487 : W := mkw 0x0802008122e05b68 0x81004010245c0b6d 0xf9060183e3e07ffb 0x9f20c0307c7c0fff

def z488 : W := mkw 0x080abbafec6df3ea 0x81015775fd8dbe7d 0xf9c7fffffcfff1fe 0xff38ffffff9ffe3f

def z489 : W := mkw 0x1d2e0fe3b6e45bf9 0x83a5c1fc76dc8b7f 0xff3e0fe3ffe07fff 0x9fe7c1fc7ffc0fff

def z490 : W := mkw 0x3fbd8f63979c3ef9 0x87f7b1ec72f387df 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z491 : W := mkw 0x903ff20bfc497042 0x1207fe417f892e08 0xa03ff003fc007004 0x1407fe007f800e00

def z492 : W := mkw 0x3f998fe317bc37f9 0x07f331fc62f786ff 0xffb98fe31ffc7fff 0xdff731fc63ff8fff

def z493 : W := mkw 0x6ff7d99403fbed20 0x6dfefb32807f7da4 0xeffff19c03fffe03 0xfdfffe33807fffc0

def z494 : W := mkw 0x0000047400048090 0x4000008e80009012 0x0000007c00000000 0x0000000f80000000

def z495 : W := mkw 0x47e6500003d34800 0x28fcca00007a6900 0x4fc6700003ff8003 0xe9f8ce00007ff000

def z496 : W := mkw 0x4fee0b83a3f25b68 0x89fdc170747e4b6d 0xfffe0f83e3fffffb 0xffffc1f07c7fffff

def z497 : W := mkw 0x4d66599402e3c920 0x69accb32805c7924 0x0146719c00e38000 0xa028ce33801c7000

def z498 : W := mkw 0xb7fdef5bdc083649 0x16ffbdeb7b8106c9 0xf7fffffffc007e04 0x1effffffff800fc0

def z499 : W := mkw 0x2fbf8b83a3f87f68 0x85f7f170747f0fed 0xffbf8f83e3fc7ffb 0xdff7f1f07c7f8fff

def z500 : W := mkw 0x47c2900003db6000 0x08f85200007b6c00 0xefc7f00003fff003 0xfdf8fe00007ffe00

def z501 : W := mkw 0x97fd6ffffc2491c2 0x12ffadffff849238 0x77fffffffc0001c4 0x0effffffff800038

def z502 : W := mkw 0x052c0b0380001248 0x00a5816070000249 0xff3e0f83e3007ffb 0x1fe7c1f07c600fff

def z503 : W := mkw 0x6ffffbafefffffea 0xadffff75fdfffffd 0xffffffffffffffff 0xffffffffffffffff

def z504 : W := mkw 0x0d2e0b03a2c05a68 0x81a5c16074580b4d 0xa63e0e03e3007e39 0x14c7c1c07c600fc7

def z505 : W := mkw 0x129bb6ef7c6df1c2 0x025376ddef8dbe38 0xfffffffffcfff1c6 0xffffffffff9ffe38

def z506 : W := mkw 0x37bd8f63951c36d9 0x06f7b1ec72a386db 0xffbf8fe3ff1c7fff 0x5ff7f1fc7fe38fff

def z507 : W := mkw 0x32918461151c34d1 0x0652308c22a3869a 0xf88180631c1c71c6 0x5f10300c63838e38

def z508 : W := mkw 0x0000208c68208102 0x000004118d041020 0x0000019ce0000000 0x000000339c000000

def z509 : W := mkw 0x90082ffffc2491c2 0x120105ffff849238 0x10000ffffc0001c4 0x020001ffff800038

def z510 : W := mkw 0x0002000120405a48 0x8000400024080b49 0x8000000000007e00 0x1000000000000fc0

def z511 : W := mkw 0x97fdef7bdc0c30c0 0x12ffbdef7b818618 0xfffffffffc1c71c6 0x5fffffffff838e38

def z512 : W := mkw 0x42c0b47c4d1fa092 0x4858168f89a3f412 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z513 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0x8e38000003fffe03 0xf1c70000007fffc0

def z514 : W := mkw 0x17fd464210000000 0x02ffa8c842000000 0x77fffe631c000004 0x0effffcc63800000

def z515 : W := mkw 0x000290a5246df1c2 0x00005214a48dbe38 0xd9c001fc00fff1c2 0xfb38003f801ffe38

def z516 : W := mkw 0x90080f5290000000 0x120101ea52000000 0x00000e0000000000 0x000001c000000000

def z517 : W := mkw 0x0d2e0ff7a2e4dbf8 0xc1a5c1fef45c9b7f 0xff3e0fffe3e07ffb 0x9fe7c1fffc7c0fff

def z518 : W := mkw 0x67f5400003920c00 0x2cfea80000724180 0x4ff8000003ff8e03 0xe9ff0000007ff1c0

def z519 : W := mkw 0x00000021040412d9 0x000000042080825b 0x00000000000001f8 0x000000000000003f

def z520 : W := mkw 0x0d2c0b0382801a68 0x81a581607050034d 0xfe380e0303007ffb 0x1fc701c060600fff

def z521 : W := mkw 0x32918460151c2491 0x0652308c02a38492 0x5e818e601f1c01ff 0x4bd031cc03e3803f

def z522 : W := mkw 0x08080ff7a02493f8 0xc10101fef404927f 0x10000fffe00001f8 0x020001fffc00003f

def z523 : W := mkw 0x87e46d58c8000000 0x10fc8dab19000000 0x57c67ffce0000000 0x0af8cfff9c000000

def z524 : W := mkw 0x9ffd6ffed82481b0 0x53ffadffdb049036 0x77fffffffc0001fc 0x0effffffff80003f

def z525 : W := mkw 0x4fec0f5283920a38 0xc9fd81ea50724147 0x06380e0003000e39 0x00c701c0006001c7

def z526 : W := mkw 0x680080a507beb7f9 0x4d001014a0f7d6ff 0x8800000003fffffb 0xf1000000007fffff

def z527 : W := mkw 0x22b7d00001596c00 0x2456fa00002b2d80 0xeebff000031c7e03 0x5dd7fe0000638fc0

def z528 : W := mkw 0x92d9665a58000000 0x125b2ccb4b000000 0x76f9fe7f1c000004 0x0edf3fcfe3800000

def z529 : W := mkw 0x0002908120697140 0x00005210240d2e28 0xf9c7f183e0fff1c2 0xff38fe307c1ffe38

def z530 : W := mkw 0x4d4009b402a681a0 0x49a801368054d034 0x59c001fc00ff81c2 0xeb38003f801ff038

def z531 : W := mkw 0x0526b0ad6eedf9c2 0x00a4d615adddbf38 0xfffff1ffffffffc7 0xfffffe3ffffffff8

def z532 : W := mkw 0x9000245858000000 0x1200048b0b000000 0x0000007c1c000004 0x0000000f83800000

def z533 : W := mkw 0x7fd90f5213920639 0x4ffb21ea427240c7 0x06380e0003000e39 0x00c701c0006001c7

def z534 : W := mkw 0x00000d5000000000 0x000001aa00000000 0x10000ffc00000000 0x020001ff80000000

def z535 : W := mkw 0x4fe60df4a3f6c9b0 0xc9fcc1be947ed936 0x5fc60ffce3ff81fb 0xebf8c1ff9c7ff03f

def z536 : W := mkw 0x87f56918c8000000 0x10fead2319000000 0x67fff19ce0000000 0x0cfffe339c000000

def z537 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0x8946719ce0fff1c2 0xf128ce339c1ffe38

def z538 : W := mkw 0xb7ffff5ad8496c00 0x36ffffeb5b092d80 0xf7fffffffc007e04 0x1effffffff800fc0

def z539 : W := mkw 0x67f7d08123fb7d40 0x2cfefa10247f6fa8 0xfffff183e3ffffc3 0xfffffe307c7ffff8

def z540 : W := mkw 0x0000b0084c092002 0x0000160109812400 0x0001f0001c000004 0x00003e0003800000

def z541 : W := mkw 0x97fd6ffed8248180 0x12ffadffdb049030 0x7ffffffffcff81c6 0xefffffffff9ff038

def z542 : W := mkw 0x67f7400003d24c00 0x2cfee800007a4980 0xef3e000003e07e03 0x9de7c000007c0fc0

def z543 : W := mkw 0x3299066211140699 0x065320cc422280d3 0x5eb80e60031c0ffb 0x4bd701cc006381ff

def z544 : W := mkw 0x97ff6f5adac04800 0x12ffedeb5b580900 0xffffffffffe07e07 0x9ffffffffffc0fc0

def z545 : W := mkw 0x67f5d000011b2400 0x2cfeba0000236480 0x67fff000001f8000 0x6cfffe000003f000

def z546 : W := mkw 0x4000000003920000 0x0800000000724000 0x0800000003ff8003 0xe1000000007ff000

def z547 : W := mkw 0x42c0047401168090 0x4858008e8022d012 0x5ec00e7c031f81fb 0x6bd801cf8063f03f

def z548 : W := mkw 0x4fe65df403f7c9b0 0x69fccbbe807ef936 0x5fc67ffc03ff81fb 0xebf8cfff807ff03f

def z549 : W := mkw 0x0524090080000000 0x00a4812010000000 0x01060180e0000000 0x0020c0301c000000

def z550 : W := mkw 0xb7fffffffd7df7db 0x16ffffffffafbefb 0xffffffffffffffff 0xffffffffffffffff

def z551 : W := mkw 0x4566d00002cb6800 0x28acda0000596d00 0xe9c7f00000fff002 0xfd38fe00001ffe00

def z552 : W := mkw 0x000290a5246df1c2 0x00005214a48dbe38 0xf88180631cfff1c6 0xff10300c639ffe38

def z553 : W := mkw 0x0802bdfd6c6df1f2 0x410057bfad8dbe3e 0xf9c7fffffcfff1fe 0xff38ffffff9ffe3f

def z554 : W := mkw 0x12880663151412d9 0x025100cc62a2825b 0x5e800e631f1c01ff 0x4bd001cc63e3803f

def z555 : W := mkw 0x67f5c000039a2c00 0x2cfeb80000734580 0xeeb98000031c7e03 0x5dd7300000638fc0

def z556 : W := mkw 0x4fc00d70039600b0 0x49f801ae0072c016 0x5e800e60031c01fb 0x4bd001cc0063803f

def z557 : W := mkw 0x32918461151c36d9 0x0652308c22a386db 0x888180601f1c7fff 0x5110300c03e38fff

def z558 : W := mkw 0x0002b0096c497042 0x000056012d892e08 0xf1c7f1fffc007004 0x1e38fe3fff800e00

def z559 : W := mkw 0x0d2e3b8feae1db6a 0x81a5c771fd5c3b6d 0xff7e7f9fe3e3fffb 0xbfefcff3fc7c7fff

def z560 : W := mkw 0x2011800000082400 0x0402300000010480 0xa039800000007e00 0x1407300000000fc0

def z561 : W := mkw 0xb03de20bdc083649 0x1607bc417b8106c9 0xa03ff003fc007e04 0x1407fe007f800fc0

def z562 : W := mkw 0x0d26098002e04920 0x01a4c130005c0924 0xff3e0f8003e07ffb 0x9fe7c1f0007c0fff

def z563 : W := mkw 0x0002100000414000 0x0000420000082800 0x0146700000e38000 0xa028ce00001c7000

def z564 : W := mkw 0x0d080b8302a01368 0x01a101706054026d 0xff380f8303e07ffb 0x9fe701f0607c0fff

def z565 : W := mkw 0x0fee0fd3a2e05b68 0x81fdc1fa745c0b6d 0xfffe0fffe3e07ffb 0x9fffc1fffc7c0fff

def z566 : W := mkw 0x080a0b83a2e05b68 0x81014170745c0b6d 0x98000f83e3e07ffb 0x930001f07c7c0fff

def z567 : W := mkw 0x0000008000200100 0x0000001000040020 0x5900018000e001c2 0x8b200030001c0038

def z568 : W := mkw 0x4fc29df527fff1f2 0x49f853bea4fffe3e 0xdfc00ffc03fff1fb 0xfbf801ff807ffe3f

def z569 : W := mkw 0x2011d00000092400 0x24023a0000012480 0x0001f00000000000 0x00003e0000000000

def z570 : W := mkw 0x0000008120201140 0x0000001024040228 0x10000183e00001c0 0x020000307c000038

def z571 : W := mkw 0x47c000a403b68180 0x08f800148076d030 0x5fc001fc03ff81c3 0xebf8003f807ff038

def z572 : W := mkw 0x32998662151c2491 0x065330cc42a38492 0x76b98e631c1c0004 0x4ed731cc63838000

def z573 : W := mkw 0xb2bde66bdd1c36d9 0x1657bccd7ba386db 0xfebffe63ff1c7fff 0x5fd7ffcc7fe38fff

def z574 : W := mkw 0x0008020200000208 0x0001004040000041 0x06380e0003000e39 0x00c701c0006001c7

def z575 : W := mkw 0x22808461051c36d9 0x0450108c20a386db 0xde800e60031c7ffb 0x5bd001cc00638fff

def z576 : W := mkw 0x07f7400002c04800 0x00fee80000580900 0xeffff00003e07e03 0x9dfffe00007c0fc0

def z577 : W := mkw 0x97fd4f5290000000 0x12ffa9ea52000000 0x76b98e631c000004 0x0ed731cc63800000

def z578 : W := mkw 0x0026000000404800 0x0004c00000080900 0xa03e000000007e00 0x1407c00000000fc0

def z579 : W := mkw 0x0008020300001248 0x0001004060000249 0xa038000300007e00 0x1407000060000fc0

def z580 : W := mkw 0x9ffd6fdadaa00120 0x13ffadfb5b540024 0x7fffffffffe001ff 0x8ffffffffffc003f

def z581 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0xa807f003fcfff1c6 0xf500fe007f9ffe38

def z582 : W := mkw 0x77d98663179e36d9 0x0efb30cc62f3c6db 0xfff98e631fffffff 0xffff31cc63ffffff

def z583 : W := mkw 0x9d3f6b8bfae05b68 0x93a7ed717f5c0b6d 0xff3fff83ffe07fff 0x9fe7fff07ffc0fff

def z584 : W := mkw 0x0d02098122e05160 0x01a04130245c0a2c 0xff060f83e3e071fb 0x9fe0c1f07c7c0e3f

def z585 : W := mkw 0x4fc00dd402a28120 0x49f801ba80545024 0x57c00ffc00e38000 0xaaf801ff801c7000

def z586 : W := mkw 0x080a0b83a0605368 0x81014170740c0a6d 0xf9060f83e0e071fa 0x9f20c1f07c1c0e3f

def z587 : W := mkw 0x97ff6f5bf8405a48 0x92ffedeb7f080b49 0xf7fffffffc007e04 0x1effffffff800fc0

def z588 : W := mkw 0x6d2e9b83a3fb7f68 0xada5d370747f6fed 0xff3e0f83e3fffffb 0xffe7c1f07c7fffff

def z589 : W := mkw 0xdfc82ffedbb681b0 0x5bf905ffdb76d036 0x5fc00fffffff81ff 0xebf801fffffff03f

def z590 : W := mkw 0x62d1f02c4d1fa482 0x2c5a3e0589a3f490 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z591 : W := mkw 0x97fd6f7ad9140090 0x12ffadef5b228012 0x7fffffffff1c01ff 0x4fffffffffe3803f

def z592 : W := mkw 0x0000000100001040 0x0000000020000208 0xf8000003000071c2 0x1f00000060000e38

def z593 : W := mkw 0x02880663011412d8 0x005100cc6022825b 0xfeb80e63031c7ffb 0x5fd701cc60638fff

def z594 : W := mkw 0x22918021051c36d9 0x0452300420a386db 0xeeb98000031c7ffb 0x5dd7300000638fff

def z595 : W := mkw 0x18080fe3b42413f9 0x830101fc7684827f 0x10000fe3fc0001fc 0x020001fc7f80003f

def z596 : W := mkw 0x0000046000040090 0x0000008c00008012 0x10000e60000001f8 0x020001cc0000003f

def z597 : W := mkw 0x856c6b1ac8000000 0x10ad8d6359000000 0x777e7f9fe0000000 0x0eefcff3fc000000

def z598 : W := mkw 0x4ac00df4013681b0 0x495801be8026d036 0x10c00ffc001f81f8 0x621801ff8003f03f

def z599 : W := mkw 0x0800000002800a28 0x8100000000500145 0x0000000003000e39 0x00000000006001c7

def z600 : W := mkw 0x67d1d000039b2400 0x2cfa3a0000736480 0x4fc1f00003ff8003 0xe9f83e00007ff000

def z601 : W := mkw 0x47f5400003920000 0x08fea80000724000 0x6ffff00003ff8003 0xedfffe00007ff000

def z602 : W := mkw 0x3a998fe3b53c37f9 0x875331fc76a786ff 0xfeb98fe3ff1c7fff 0x5fd731fc7fe38fff

def z603 : W := mkw 0x0d260980a2e04920 0x81a4c130145c0924 0xef3e0180e3e07e03 0x9de7c0301c7c0fc0

def z604 : W := mkw 0x4fc00d74039680b0 0x49f801ae8072d016 0x06c00e7c031f8039 0x60d801cf8063f007

def z605 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0xa0b980631c1c7e04 0x5417300c63838fc0

def z606 : W := mkw 0x301bb2af7c6df7cb 0x06037655ef8dbef9 0xf9fff1fffcffffc6 0xff3ffe3fff9ffff8

def z607 : W := mkw 0xb03ff20ad8496c00 0x3607fe415b092d80 0xa03ff003fc007e04 0x1407fe007f800fc0

def z608 : W := mkw 0x4d40099402a28120 0x49a8013280545024 0x5f400f9c03e381fb 0xabe801f3807c703f

def z609 : W := mkw 0x6ff7fdfd6ffffdf2 0x6dfeffbfadffffbe 0xffffffffffffffff 0xffffffffffffffff

def z610 : W := mkw 0x3299864314083649 0x065330c8628106c9 0xf6b98e631c007e04 0x1ed731cc63800fc0

def z611 : W := mkw 0x62d1400001120400 0x2c5a280000224080 0x0000000000000000 0x0000000000000000

def z612 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0x88c1f07c1cfff1c6 0xf1183e0f839ffe38

def z613 : W := mkw 0x4fc20df523f6d1f0 0x49f841bea47eda3e 0xffc60fffe3fff1fb 0xfff8c1fffc7ffe3f

def z614 : W := mkw 0x97ffff5ad8496000 0x12ffffeb5b092c00 0xfffffffffcfff006 0xffffffffff9ffe00

def z615 : W := mkw 0x4d0009a403b681b0 0x49a001348076d036 0x5f000f8003ff81fb 0xebe001f0007ff03f

def z616 : W := mkw 0x32998662151c2699 0x065330cc42a384d3 0x06b98e601f1c0e3d 0x40d731cc03e381c7

def z617 : W := mkw 0x42c0045001120010 0x4858008a00224002 0x0000000000000000 0x0000000000000000

def z618 : W := mkw 0x02808461051c30d0 0x0050108c20a3861a 0xfe818e631f1c71ff 0x5fd031cc63e38e3f

def z619 : W := mkw 0x42c2b4fd6d7ff1d2 0x4858569fadaffe3a 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z620 : W := mkw 0x953d6b0ad8000000 0x12a7ad615b000000 0x773fff83fc000004 0x0ee7fff07f800000

def z621 : W := mkw 0x9ffd6fdbf8201368 0x93ffadfb7f04026d 0x77fffffffc0001fc 0x0effffffff80003f

def z622 : W := mkw 0x62d1d000011b2400 0x2c5a3a0000236480 0xeef9f000031ffe03 0x7ddf3e000063ffc0

def z623 : W := mkw 0x37bf866317dc7ed9 0x06f7f0cc62fb8fdb 0xffbf8e631ffc7fff 0xdff7f1cc63ff8fff

def z624 : W := mkw 0x0280044001100010 0x0050008800220002 0x06000e0003000039 0x00c001c000600007

def z625 : W := mkw 0x000000a400248180 0x0000001480049030 0x100001fc000001c0 0x0200003f80000038

def z626 : W := mkw 0x47c0047403968090 0x48f8008e8072d012 0x4fc0007c03ff8003 0xe9f8000f807ff000

def z627 : W := mkw 0x000220ad6c64d1c2 0x00004415ad8c9a38 0xf90601fffce071c6 0x9f20c03fff9c0e38

def z628 : W := mkw 0x0d2c0b83a0201368 0x81a581707404026d 0x773e0f83e00001f8 0x0ee7c1f07c00003f

def z629 : W := mkw 0x0d2e0b0282c04a28 0x81a5c16050580945 0xef3e0e0003e07e3b 0x9de7c1c0007c0fc7

def z630 : W := mkw 0x0800098000200120 0x0100013000040024 0x10000f80000001f8 0x020001f00000003f

def z631 : W := mkw 0x4040500000030000 0x28080a0000006000 0x0040700000038000 0x20080e0000007000

def z632 : W := mkw 0x6577d00002cb6c00 0x2caefa0000596d80 0xa17ff00000e3fe00 0xb42ffe00001c7fc0

def z633 : W := mkw 0x0291000000000000 0x0052200000000000 0x66b9800000000000 0x0cd7300000000000

def z634 : W := mkw 0x07c0000000000000 0x00f8000000000000 0x47c0000000000000 0x08f8000000000000

def z635 : W := mkw 0x37fdc663151c36d9 0x06ffb8cc62a386db 0xfffffe631f1c7fff 0x5fffffcc63e38fff

def z636 : W := mkw 0x0526008122e05940 0x00a4c010245c0b28 0xff3e0183e3e07fc3 0x9fe7c0307c7c0ff8

def z637 : W := mkw 0x4566500002c34800 0x28acca0000586900 0xef7e700003e3fe03 0xbdefce00007c7fc0

def z638 : W := mkw 0x052ebbafec6df1c2 0x00a5d775fd8dbe38 0xfffffffffcfff1c6 0xffffffffff9ffe38

def z639 : W := mkw 0x002e0283a0605b48 0x8005c050740c0b69 0xf93e0183e0e07fc2 0x9f27c0307c1c0ff8

def z640 : W := mkw 0x480200a523f6dbf8 0xc9004014a47edb7f 0x8800000003fffffb 0xf1000000007fffff

def z641 : W := mkw 0xd2d1647c59168090 0x5a5a2c8f8b22d012 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z642 : W := mkw 0x77ffd20317db7e49 0x2efffa4062fb6fc9 0xeffff0031ffffe07 0xfdfffe0063ffffc0

def z643 : W := mkw 0x67f5400003920c00 0x2cfea80000724180 0x67fff00003000e01 0x0cfffe00006001c0

def z644 : W := mkw 0x0d00098002a00120 0x01a0013000540024 0x0100018000e00000 0x80200030001c0000

def z645 : W := mkw 0x02d1400000000000 0x005a280000000000 0x00c1f00000000000 0x00183e0000000000

def z646 : W := mkw 0x97fd4f5290000000 0x12ffa9ea52000000 0x773e0f83e0000000 0x0ee7c1f07c000000

def z647 : W := mkw 0x0500090000000000 0x00a0012000000000 0x57000f8000000000 0x0ae001f000000000

def z648 : W := mkw 0x3011800014082401 0x0602300002810480 0x000180001c000004 0x0000300003800000

def z649 : W := mkw 0x60009000011b2400 0x2c00120000236480 0x00000000001f8000 0x600000000003f000

def z650 : W := mkw 0x0002b0ac6c6de182 0x000056158d8dbc30 0x01c7f1fcfcff8004 0xe038fe3f9f9ff000

def z651 : W := mkw 0x4fec0ff683b681b0 0x49fd81fed076d036 0x7ffe0fffe3ff81fb 0xefffc1fffc7ff03f

def z652 : W := mkw 0x12990663140412d9 0x025320cc6280825b 0x76b98e631c0001fc 0x0ed731cc6380003f

def z653 : W := mkw 0x6fff4b83a3f25f68 0xadffe970747e4bed 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z654 : W := mkw 0x10088663140c32d9 0x020110cc6281865b 0xf8818e631c1c71fe 0x5f1031cc63838e3f

def z655 : W := mkw 0x20008020051c2491 0x0400100400a38492 0x00000000001c0000 0x4000000000038000

def z656 : W := mkw 0x956c6f5ad8000000 0x12ad8deb5b000000 0x11467ffffc000004 0x0228cfffff800000

def z657 : W := mkw 0x72d18474151ea491 0x4e5a308e82a3d492 0x00c1807c1c1f8004 0x6018300f8383f000

def z658 : W := mkw 0xf7ffff7bdfdf7ed9 0x3effffef7bfbefdb 0xffffffffffffffff 0xffffffffffffffff

def z659 : W := mkw 0x6002b0ad6ffffdc2 0x2c005615adffffb8 0xf9c7f1ffffffffc7 0xff38fe3ffffffff8

def z660 : W := mkw 0x6fffdb0283db6e28 0xadfffb60507b6dc5 0xeffffe0003fffe3b 0xfdffffc0007fffc7

def z661 : W := mkw 0x77fff6ef7fffffdb 0x2efffeddeffffffb 0xffffffffffffffff 0xffffffffffffffff

def z662 : W := mkw 0x4fe60df403f6c9b0 0x49fcc1be807ed936 0xfffe0ffc03fffffb 0xffffc1ff807fffff

def z663 : W := mkw 0x0d26b9adeeedf9e2 0x81a4d735bdddbf3c 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z664 : W := mkw 0x4fc0098003b20120 0x09f8013000764024 0x5fc00f8003ff81fb 0xebf801f0007ff03f

def z665 : W := mkw 0x67f7d0a403ffed80 0x2cfefa14807ffdb0 0xfffff1fc03ffffc3 0xfffffe3f807ffff8

def z666 : W := mkw 0x0d2c0b8282a00120 0x01a5817050540024 0x7f3e0f83e3e001fb 0x8fe7c1f07c7c003f

def z667 : W := mkw 0x0f800de003b401b0 0x01f001bc00768036 0x5f800fe003fc01fb 0xcbf001fc007f803f

def z668 : W := mkw 0x2299820301183648 0x04533040602306c9 0xfeb98e03031c7ffb 0x5fd731c060638fff

def z669 : W := mkw 0x957d6b1ad8000000 0x12afad635b000000 0x217ff19ffc000004 0x042ffe33ff800000

def z670 : W := mkw 0x67f7d02107df7ed9 0x2cfefa0420fbefdb 0xeffff00003fffffb 0xfdfffe00007fffff

def z671 : W := mkw 0x77ffd64213db6e19 0x2efffac8427b6dc3 0xeffffe0003fffe3b 0xfdffffc0007fffc7

def z672 : W := mkw 0x92d96f5ad8000000 0x125b2deb5b000000 0x10c1fffffc000004 0x02183fffff800000

def z673 : W := mkw 0x08002dfd6c2491f2 0x410005bfad84923e 0x10000ffffc0001fc 0x020001ffff80003f

def z674 : W := mkw 0x08000980a0200120 0x8100013014040024 0x00000180e0000000 0x000000301c000000

def z675 : W := mkw 0x4fc0099403b28120 0x49f8013280765024 0x4fc0019c03ff8003 0xe9f80033807ff000

def z676 : W := mkw 0x0280046001140090 0x0050008c00228012 0x00800060001c0000 0x4010000c00038000

def z677 : W := mkw 0x0026500000414800 0x2004ca0000082900 0x0006700000000000 0x0000ce0000000000

def z678 : W := mkw 0x0002b0296c4d70c2 0x000056052d89ae18 0xf887f063fc1c71c6 0x5f10fe0c7f838e38

def z679 : W := mkw 0x3019020210000609 0x06032040420000c1 0x0038000000000e00 0x00070000000001c0

def z680 : W := mkw 0xb7fdef7add1c2491 0x16ffbdef5ba38492 0x77fffffffc1c0004 0x4effffffff838000

def z681 : W := mkw 0x6fffdff7a3fffff8 0xedfffbfef47fffff 0xffffffffe3fffffb 0xfffffffffc7fffff

def z682 : W := mkw 0x32990663151416d9 0x065320cc62a282db 0x16380e631f000ffd 0x02c701cc63e001ff

def z683 : W := mkw 0xb7fdcf73951c36d9 0x16ffb9ee72a386db 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z684 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x01c001fc00ff8000 0xe038003f801ff000

def z685 : W := mkw 0x0000b0ac4c2da182 0x000016158985b430 0x59c1f1fc1cff81c6 0xeb383e3f839ff038

def z686 : W := mkw 0x0002b02c4c4de082 0x000056058989bc10 0xe9c7f07c1cfff006 0xfd38fe0f839ffe00

def z687 : W := mkw 0x0280044000000000 0x0050008800000000 0x56800e6000000000 0x0ad001cc00000000

def z688 : W := mkw 0x00008020040c2080 0x0000100400818410 0x008180601c1c0004 0x4010300c03838000

def z689 : W := mkw 0x0002b02d6c4df0c2 0x00005605ad89be18 0xa0c7f07ffc1ff004 0x7418fe0fff83fe00

def z690 : W := mkw 0x002c020280000000 0x0005804050000000 0x203e0003e0000000 0x0407c0007c000000

def z691 : W := mkw 0x0000b0ad6c2db1c2 0x00001615ad85b638 0x10c1f1fffc1f81c4 0x62183e3fff83f038

def z692 : W := mkw 0x47c00d7401168090 0x48f801ae8022d012 0x57c00ffc001f8000 0x6af801ff8003f000

def z693 : W := mkw 0x47f7500002c34800 0x28feea0000586900 0x67fff00000e38000 0xacfffe00001c7000

def z694 : W := mkw 0x30088663151c36d9 0x060110cc62a386db 0x98000e631f1c7fff 0x530001cc63e38fff

def z695 : W := mkw 0x1008020314001249 0x0201004062800249 0x000000031c000004 0x0000000063800000

def z696 : W := mkw 0xf2d1f458591b2400 0x3e5a3e8b0b236480 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z697 : W := mkw 0x0002208968605140 0x000044112d0c0a28 0xf9c7f1fffce071c6 0x9f38fe3fff9c0e38

def z698 : W := mkw 0x4d42399c6ae3c122 0x49a847338d5c7824 0x0146719ce0e38000 0xa028ce339c1c7000

def z699 : W := mkw 0x3293b4ed7d7df5d3 0x0652769dafafbeba 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z700 : W := mkw 0x680290a403ffedb0 0x6d005214807ffdb6 0x8800000003fffffb 0xf1000000007fffff

def z701 : W := mkw 0x082e0283a2e05b68 0x8105c050745c0b6d 0xa83e0003e3e07ffb 0x9507c0007c7c0fff

def z702 : W := mkw 0xf7fff20adbdb6c00 0x3efffe415b7b6d80 0xeffff003fffffe07 0xfdfffe007fffffc0

def z703 : W := mkw 0x0002008020604100 0x00004010040c0820 0x01060180e0e00000 0x8020c0301c1c0000

def z704 : W := mkw 0x62d3d000015b6400 0x2c5a7a00002b6c80 0xe9c7f00000fff002 0xfd38fe00001ffe00

def z705 : W := mkw 0x17bd0f4290000000 0x02f7a1e852000000 0x77bf8fe3fc000004 0x0ef7f1fc7f800000

def z706 : W := mkw 0x4ac004f403b681b0 0x4958009e8076d036 0x08c0007c03ff81fb 0xe118000f807ff03f

def z707 : W := mkw 0x680290a527ffffea 0xad005214a4fffffd 0x8800000003fffffb 0xf1000000007fffff

def z708 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x7fc18fff1fff81ff 0xeff831ffe3fff03f

def z709 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0xfff98e631fffffff 0xffff31cc63ffffff

def z710 : W := mkw 0x92fd665ad8000000 0x125faccb5b000000 0x71fff1fffc000004 0x0e3ffe3fff800000

def z711 : W := mkw 0x97ffdff7b46df1c2 0x12fffbfef68dbe38 0x8e380e0000fff1c2 0xf1c701c0001ffe38

def z712 : W := mkw 0x62d1f47c4d1fa492 0x6c5a3e8f89a3f492 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z713 : W := mkw 0x903d620ad8000000 0x1207ac415b000000 0x303ff1fffc000004 0x0607fe3fff800000

def z714 : W := mkw 0x62d3d00003db6c00 0x2c5a7a00007b6d80 0xeef9f00003fffe03 0xfddf3e00007fffc0

def z715 : W := mkw 0x8d266988eae04920 0x91a4cd311d5c0924 0x01067180e0e00000 0x8020ce301c1c0000

def z716 : W := mkw 0x08000df4002481b0 0x410001be80049036 0x18000ffc00ff81fa 0xe30001ff801ff03f

def z717 : W := mkw 0x200290a5257df5d3 0x04005214a4afbeba 0x8800000000fff1c2 0xf1000000001ffe38

def z718 : W := mkw 0x3299264a59100619 0x065324c94b2200c3 0x77ffffffff000e3d 0x0effffffffe001c7

def z719 : W := mkw 0x27f7d00000496c00 0x24fefa0000092d80 0xeffff00000fffe02 0xfdfffe00001fffc0

def z720 : W := mkw 0x32998677151cb6d9 0x465330cee2a396db 0xfeb98e7f1f1c7fff 0x5fd731cfe3e38fff

def z721 : W := mkw 0xd83d62aedbb681b0 0x5b07ac55db76d036 0x283ff003ffff81ff 0xe507fe007ffff03f

def z722 : W := mkw 0x4ac00df4013681b0 0x495801be8026d036 0x59c00ffc00ff81fa 0xeb3801ff801ff03f

def z723 : W := mkw 0x0d2e1b83a2e15b68 0x81a5c370745c2b6d 0xff7e7f83e3e3fffb 0xbfefcff07c7c7fff

def z724 : W := mkw 0xb7fd6f5ad9100400 0x16ffadeb5b220080 0x77ffffffff000e05 0x0effffffffe001c0

def z725 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x11c00ffc00ff81f8 0xe23801ff801ff03f

def z726 : W := mkw 0x6ad9db83a13b3768 0xad5b3b70742766ed 0x10c1ff83e01f81f8 0x62183ff07c03f03f

def z727 : W := mkw 0x4d2e1b83a2e35b68 0xa9a5c370745c6b6d 0xff3e0f83e3e3fffb 0xbfe7c1f07c7c7fff

def z728 : W := mkw 0x07ec2f5ac8000000 0x00fd85eb59000000 0x77fffffffc000004 0x0effffffff800000

def z729 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0xa1c7f1fffcfff004 0xf438fe3fff9ffe00

def z730 : W := mkw 0x2837ddf4006dedb0 0x6506fbbe800dbdb6 0xb03ffffc00007ff8 0x1607ffff80000fff

def z731 : W := mkw 0xcd667998eae34920 0xb9accf331d5c6924 0x0146719ce0e38000 0xa028ce339c1c7000

def z732 : W := mkw 0x9ffd6f5ad8000030 0x53ffadeb5b000006 0x77fffffffc00003c 0x0effffffff800007

def z733 : W := mkw 0xb2d1f47c5d1da493 0x165a3e8f8ba3b492 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z734 : W := mkw 0x4fe40df403b681b0 0x49fc81be8076d036 0x7ffe0ffc03ff81fb 0xefffc1ff807ff03f

def z735 : W := mkw 0x0002b0ad6c6df3db 0x00005615ad8dbe7b 0xf9c7f1fffcfff1fe 0xff38fe3fff9ffe3f

def z736 : W := mkw 0x0002b08c6869e102 0x000056118d0d3c20 0xf9c7f1fffcfff006 0xff38fe3fff9ffe00

def z737 : W := mkw 0x0035600848000000 0x0006ac0109000000 0x71fff1fffc000004 0x0e3ffe3fff800000

def z738 : W := mkw 0x07f7d00002c96800 0x00fefa0000592d00 0xeffff00003fffe03 0xfdfffe00007fffc0

def z739 : W := mkw 0x72999663151f36d9 0x2e5332cc62a3e6db 0xfeb98e631f1fffff 0x7fd731cc63e3ffff

def z740 : W := mkw 0x42ee0677a156dad8 0xc85dc0cef42adb5b 0xa0fe007fe01ffe00 0x741fc00ffc03ffc0

def z741 : W := mkw 0x0d2cbb2ece8daaaa 0x81a59765d9d1b555 0x06f9fe7c1f1f8e3d 0x60df3fcf83e3f1c7

def z742 : W := mkw 0x90082ffffc2493db 0x120105ffff84927b 0x10000ffffc0001fc 0x020001ffff80003f

def z743 : W := mkw 0x67f560ad6fb69dc2 0x2cfeac15adf6d3b8 0x163801ffff000fc5 0x02c7003fffe001f8

def z744 : W := mkw 0x67f560084b920c00 0x2cfeac0109724180 0x77fff1ffff000e05 0x0efffe3fffe001c0

def z745 : W := mkw 0x0002b0ad6c6dfbca 0x80005615ad8dbf79 0xf9c7f1fffcffffc6 0xff38fe3fff9ffff8

def z746 : W := mkw 0x203ff20bec497e4a 0xa407fe417d892fc9 0xa03ff003fc007e04 0x1407fe007f800fc0

def z747 : W := mkw 0x32990663151416d9 0x065320cc62a282db 0xfe380e631f007fff 0x1fc701cc63e00fff

def z748 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x7fffffffff0001ff 0x0fffffffffe0003f

def z749 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x0f400f9c03ff81fb 0xe1e801f3807ff03f

def z750 : W := mkw 0x97fd6f5ad8000219 0x12ffadeb5b000043 0x77fffffffc00003c 0x0effffffff800007

def z751 : W := mkw 0x9ad364d97ae05b68 0x935a6c9b2f5c0b6d 0x88c1f07c1fe07fff 0x91183e0f83fc0fff

def z752 : W := mkw 0x0000200848000000 0x0000040109000000 0x3007f1fffc000004 0x0600fe3fff800000

def z753 : W := mkw 0x77f7d00017db6c01 0x2efefa0002fb6d80 0xeffff0001ffffe07 0xfdfffe0003ffffc0

def z754 : W := mkw 0xd7fd6f5ad9120010 0x5affadeb5b224002 0x77fffffffc000004 0x0effffffff800000

def z755 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x7ffffffffcff8006 0xefffffffff9ff000

def z756 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0xffffff83e3e07ffb 0x9ffffff07c7c0fff

def z757 : W := mkw 0x052e0b0382c05a48 0x00a5c16070580b49 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z758 : W := mkw 0x0000200848000000 0x0000040109000000 0x79c7f1fffcff8006 0xef38fe3fff9ff000

def z759 : W := mkw 0x4566d00002cb6800 0x28acda0000596d00 0xeffff00003fffe03 0xfdfffe00007fffc0

def z760 : W := mkw 0x0008020300001248 0x0001004060000249 0xff3e0f83e3007ffb 0x1fe7c1f07c600fff

def z761 : W := mkw 0xf7f7d45013db6c00 0x3efefa8a027b6d80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z762 : W := mkw 0x000290a5246df3ca 0x00005214a48dbe79 0x8800000003fffffb 0xf1000000007fffff

def z763 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0xffbf8fe3ffe07fff 0x9ff7f1fc7ffc0fff

def z764 : W := mkw 0x4fc02d584b920030 0x49f805ab09724006 0x77c7ffffff00003d 0x0ef8ffffffe00007

def z765 : W := mkw 0x100ab20b7c49724b 0x020156416f892e49 0xa007f003fc007004 0x1400fe007f800e00

def z766 : W := mkw 0x92fd6f5ad8000000 0x125fadeb5b000000 0x30fffffffc000004 0x061fffffff800000

def z767 : W := mkw 0x12880663151412d9 0x025100cc62a2825b 0xfeb80e631f1c7fff 0x5fd701cc63e38fff

def z768 : W := mkw 0x0802b0ad6c6df3ea 0x81005615ad8dbe7d 0xf9c7f1fffcfff1fe 0xff38fe3fff9ffe3f

def z769 : W := mkw 0xfffd6f5adb920e28 0xbfffadeb5b7241c5 0x77ffffffff000e3d 0x0effffffffe001c7

def z770 : W := mkw 0x6577d00002cb6c00 0x2caefa0000596d80 0xe9fff00000fffe02 0xfd3ffe00001fffc0

def z771 : W := mkw 0x329b36ce7971c71b 0x065366d9cf2e38e3 0x077e7f9ce3e38e39 0xa0efcff39c7c71c7

def z772 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0xb63e0f83e3007ff9 0x16c7c1f07c600fff

def z773 : W := mkw 0x30198663140c36d9 0x060330cc628186db 0xfe398e631f007fff 0x1fc731cc63e00fff

def z774 : W := mkw 0x080a0b83a2e05b68 0x81014170745c0b6d 0xfe380f83e3e07ffb 0x9fc701f07c7c0fff

def z775 : W := mkw 0xfffd4f5293920c30 0x7fffa9ea52724186 0x06380e0003000e39 0x00c701c0006001c7

def z776 : W := mkw 0x97fd6f5ad9100010 0x12ffadeb5b220002 0x77ffffffff00003d 0x0effffffffe00007

def z777 : W := mkw 0x4ac00df403b681b0 0x495801be8076d036 0x18c00ffc03ff81fb 0xe31801ff807ff03f

def z778 : W := mkw 0x0002b0ac6c6de182 0x000056158d8dbc30 0x71c7f1fffcff8004 0xee38fe3fff9ff000

def z779 : W := mkw 0x7d598b9716aab769 0x4fab3172e2d556ed 0xa179819f1ce3fe04 0xb42f3033e39c7fc0

def z780 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0x8f3e0f80e3e07ffb 0x91e7c1f01c7c0fff

def z781 : W := mkw 0x0002b0294c4d70c0 0x000056052989ae18 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z782 : W := mkw 0x92d9665a58000000 0x125b2ccb4b000000 0x77fffffffc000004 0x0effffffff800000

def z783 : W := mkw 0x1019220a58000000 0x020324414b000000 0x71fff1fffc000004 0x0e3ffe3fff800000

def z784 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0xae3e0e03e3e07ffb 0x95c7c1c07c7c0fff

def z785 : W := mkw 0x72d98663151e36d9 0x0e5b30cc62a3c6db 0xfef98e631f1fffff 0x7fdf31cc63e3ffff

def z786 : W := mkw 0x12998663140c32c8 0x025330cc62818659 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z787 : W := mkw 0x72d1b47c5d1fa493 0x4e5a368f8ba3f492 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z788 : W := mkw 0xf7fd4f5293920e19 0x3effa9ea527241c3 0x06380e0003000e39 0x00c701c0006001c7

def z789 : W := mkw 0x42c004f401368190 0x4858009e8026d032 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z790 : W := mkw 0x3291a46c5d1ca493 0x0652348d8ba39492 0x0081807c1c1c0004 0x4010300f83838000

def z791 : W := mkw 0x10088663140c32d9 0x020110cc6281865b 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z792 : W := mkw 0x4fc2bd596fdb7072 0x49f857ab2dfb6e0e 0xa607fe03ff00703d 0x14c0ffc07fe00e07

def z793 : W := mkw 0x0d2c0b0382801a68 0x81a581607050034d 0xff3e0f83e3007ffb 0x1fe7c1f07c600fff

def z794 : W := mkw 0x6ff7dd5003db6c30 0x6dfefbaa007b6d86 0xfffffffc03fffe3b 0xffffffff807fffc7

def z795 : W := mkw 0x480290a526eff1e2 0x49005214a4ddfe3c 0x8800000000fff1c2 0xf1000000001ffe38

def z796 : W := mkw 0x08082fffec2493fa 0xc10105fffd84927f 0x10000ffffc0001fc 0x020001ffff80003f

def z797 : W := mkw 0xf7fd6f5ad9120400 0x3effadeb5b224080 0x77fffffffc000004 0x0effffffff800000

def z798 : W := mkw 0x4fd14df403b681b0 0x49fa29be8076d036 0x5fc1fffc03ff81fb 0xebf83fff807ff03f

def z799 : W := mkw 0x082e0283a2e05b68 0x8105c050745c0b6d 0xfe3e0e03e3e07ffb 0x9fc7c1c07c7c0fff

def z800 : W := mkw 0x1008064310001248 0x020100c862000249 0xfe380e631f007fff 0x1fc701cc63e00fff

def z801 : W := mkw 0x6537d00003db6c00 0x2ca6fa00007b6d80 0xef3ff00003fffe03 0xfde7fe00007fffc0

def z802 : W := mkw 0x97c82f5ad8000000 0x12f905eb5b000000 0x77c7fffffc000004 0x0ef8ffffff800000

def z803 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x1e000ffc03ff81fb 0xe3c001ff807ff03f

def z804 : W := mkw 0x3299864311183648 0x065330c8622306c9 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z805 : W := mkw 0xd7fd6f5ada820000 0x1affadeb5b504000 0x77fffffffce38004 0xaeffffffff9c7000

def z806 : W := mkw 0x22b7d00001596c00 0x2456fa00002b2d80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z807 : W := mkw 0x480290a527fffbfa 0xc9005214a4ffff7f 0x8800000003fffffb 0xf1000000007fffff

def z808 : W := mkw 0x30198223140c36c9 0x06033044628186d9 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z809 : W := mkw 0x92bd664ad8000000 0x1257acc95b000000 0x77fffffffc000004 0x0effffffff800000

def z810 : W := mkw 0x0008220a48000000 0x0001044149000000 0x77fffffffc000004 0x0effffffff800000

def z811 : W := mkw 0x4ac004f403b681b0 0x4958009e8076d036 0x5ec00e7c03ff81fb 0xebd801cf807ff03f

def z812 : W := mkw 0x67f7d90083db6c00 0x2cfefb20107b6d80 0xeffff180e3fffe03 0xfdfffe301c7fffc0

def z813 : W := mkw 0x3fb78de0b7fc6db1 0x87f6f1bc16ff8db6 0x018781e0fcfc0004 0xc030f03c1f9f8000

def z814 : W := mkw 0x0002b08968697140 0x000056112d0d2e28 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z815 : W := mkw 0x3291b4685d1d2493 0x0652368d0ba3a492 0x0081f0601c1c0004 0x40103e0c03838000

def z816 : W := mkw 0x0008028320201348 0x0001005064040269 0xfe380f83e3007ffb 0x1fc701f07c600fff

def z817 : W := mkw 0x4d66799c6ae3c922 0x69accf338d5c7924 0x0146719ce0e38000 0xa028ce339c1c7000

def z818 : W := mkw 0xcd66699ceae2c920 0xd9accd339d5c5924 0x0146719ce0e38000 0xa028ce339c1c7000

def z819 : W := mkw 0x0d2e0b87a2e0db68 0x81a5c170f45c1b6d 0xff7e0f9fe3e3fffb 0xbfefc1f3fc7c7fff

def z820 : W := mkw 0x080290a526edf1e2 0x01005214a4ddbe3c 0x8800000003fff1fb 0xf1000000007ffe3f

def z821 : W := mkw 0x0d2e1b87a2e1db6a 0x81a5c370f45c3b6d 0xff3e0f83e3e3fffb 0xbfe7c1f07c7c7fff

def z822 : W := mkw 0x0564600848000000 0x00ac8c0109000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z823 : W := mkw 0x0000b0ac4c2da182 0x000016158985b430 0x79c7f1fffcff81c6 0xef38fe3fff9ff038

def z824 : W := mkw 0x4fe40df403b689b0 0x49fc81be8076d136 0x5ff80ffc03ff8ffb 0xebff01ff807ff1ff

def z825 : W := mkw 0x0026900000496800 0x0004d20000092d00 0xe9fff00000fffe02 0xfd3ffe00001fffc0

def z826 : W := mkw 0x080290a526edf9e2 0x81005214a4ddbf3c 0x8800000000fff1c2 0xf1000000001ffe38

def z827 : W := mkw 0x6ff7d00003db6c30 0x6dfefa00007b6d86 0xeffff00003fffe3b 0xfdfffe00007fffc7

def z828 : W := mkw 0x4fc009a403b681a0 0x09f801348076d034 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z829 : W := mkw 0x6ff7d90003db6c20 0x2dfefb20007b6d84 0xeffffe0003fffe3b 0xfdffffc0007fffc7

def z830 : W := mkw 0x0a800df4013481b0 0x415001be80269036 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z831 : W := mkw 0x0d2e0b03a2c05a68 0x81a5c16074580b4d 0xfe3e0e03e3007ffb 0x1fc7c1c07c600fff

def z832 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0xb6398e631f007ffd 0x16c731cc63e00fff

def z833 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0xae398e031f1c7fff 0x55c731c063e38fff

def z834 : W := mkw 0x000230ac6865c182 0x000046158d0cb830 0x79c7f1fffcff81c6 0xef38fe3fff9ff038

def z835 : W := mkw 0x329b96e7357df7db 0x065372dce6afbefb 0x8e380e0003fffffb 0xf1c701c0007fffff

def z836 : W := mkw 0x12990663140412d9 0x025320cc6280825b 0xfeb98e631f007fff 0x1fd731cc63e00fff

def z837 : W := mkw 0xb2d9c673151c36d9 0x165b38ce62a386db 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z838 : W := mkw 0x3291a4685d1c2491 0x0652348d0ba38492 0x00c1f07c1c1c0004 0x40183e0f83838000

def z839 : W := mkw 0x67f7d90003db6c00 0x2cfefb20007b6d80 0xffffff8003fffe03 0xfffffff0007fffc0

def z840 : W := mkw 0x080290a5246df3ea 0x81005214a48dbe7d 0x8800000000fff1fa 0xf1000000001ffe3f

def z841 : W := mkw 0x18082feffc2493fb 0x830105fdff84927f 0x10000ffffc0001fc 0x020001ffff80003f

def z842 : W := mkw 0x4d400df402a681b0 0x49a801be8054d036 0x59c00ffc00ff81fa 0xeb3801ff801ff03f

def z843 : W := mkw 0x4fc29df527fff1f2 0x49f853bea4fffe3e 0x8e000e0003fff1fb 0xf1c001c0007ffe3f

def z844 : W := mkw 0x4d000df403b681b0 0x49a001be8076d036 0x5f000ffc03ff81fb 0xebe001ff807ff03f

def z845 : W := mkw 0xf00abf5adbdb6c00 0x3e0157eb5b7b6d80 0x98000ffffffffe07 0xf30001ffffffffc0

def z846 : W := mkw 0x97fd6f5ada800000 0x12ffadeb5b500000 0x7fffffffffe00007 0x8ffffffffffc0000

def z847 : W := mkw 0x556e566316c75ad9 0x2aadcacc62d8eb5b 0x11467e631ce381fc 0xa228cfcc639c703f

def z848 : W := mkw 0x9ffd6f5ada800820 0x93ffadeb5b500104 0x77fffffffc000004 0x0effffffff800000

def z849 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x0ec00e7c03ff81fb 0xe1d801cf807ff03f

def z850 : W := mkw 0x3299864315183659 0x065330c862a306cb 0xfe398e031f007fff 0x1fc731c063e00fff

def z851 : W := mkw 0x6ff7d91003db6c20 0x6dfefb22007b6d84 0xeffff00003fffe03 0xfdfffe00007fffc0

def z852 : W := mkw 0x2037d00000496c00 0x2406fa0000092d80 0xa83ff00000fffe02 0xf507fe00001fffc0

def z853 : W := mkw 0x62d3d000015b6400 0x2c5a7a00002b6c80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z854 : W := mkw 0x956c6f5ad8000000 0x12ad8deb5b000000 0x71c7fffffc000004 0x0e38ffffff800000

def z855 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0xfffe0fffe3e07ffb 0x9fffc1fffc7c0fff

def z856 : W := mkw 0x400290a5257ff1d2 0x48005214a4affe3a 0x8800000000fff1c2 0xf1000000001ffe38

def z857 : W := mkw 0x47e6900003db6800 0x08fcd200007b6d00 0xeffff00003fffe03 0xfdfffe00007fffc0

def z858 : W := mkw 0x27f7d00001596400 0x04fefa00002b2c80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z859 : W := mkw 0x680290a527fffdf2 0x6d005214a4ffffbe 0x8800000003fffffb 0xf1000000007fffff

def z860 : W := mkw 0x200290a5257df5c2 0x04005214a4afbeb8 0x8800000003ffffc3 0xf1000000007ffff8

def z861 : W := mkw 0x22998223051c36c8 0x0453304460a386d9 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z862 : W := mkw 0x952c2f5ad8000000 0x12a585eb5b000000 0x77fffffffc000004 0x0effffffff800000

def z863 : W := mkw 0x8d66799ceae1c922 0x91accf339d5c3924 0x0146719ce0e38000 0xa028ce339c1c7000

def z864 : W := mkw 0x080a028322e05b68 0x81014050645c0b6d 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z865 : W := mkw 0x303ff20b7c497e4b 0x2607fe416f892fc9 0xa03ff003fc007e04 0x1407fe007f800fc0

def z866 : W := mkw 0x32998663b51c36d9 0x865330cc76a386db 0xfeb98e63ff1c7fff 0x5fd731cc7fe38fff

def z867 : W := mkw 0x62b7d00003db6c00 0x2c56fa00007b6d80 0xeebff00003fffe03 0xfdd7fe00007fffc0

def z868 : W := mkw 0x0d6e0b93a2e05b68 0x81adc172745c0b6d 0xff7e0f9fe3e07ffb 0x9fefc1f3fc7c0fff

def z869 : W := mkw 0x72d98673151e36d9 0x4e5b30ce62a3c6db 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z870 : W := mkw 0x0d0a0b8322e05368 0x01a14170645c0a6d 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z871 : W := mkw 0x17d92f5a58000000 0x02fb25eb4b000000 0x77fffffffc000004 0x0effffffff800000

def z872 : W := mkw 0x0524200848000000 0x00a4840109000000 0x77fff1fffc000004 0x0efffe3fff800000

def z873 : W := mkw 0x0002b0ac486de180 0x00005615890dbc30 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z874 : W := mkw 0x07f56d5848000000 0x00feadab09000000 0x77fffffffc000004 0x0effffffff800000

def z875 : W := mkw 0x4ff54df403b681b0 0x49fea9be8076d036 0x5ff80ffc03ff81fb 0xebff01ff807ff03f

def z876 : W := mkw 0x000290a5246df1c2 0x00005214a48dbe38 0x80000000000071c0 0x1000000000000e38

def z877 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0xfff98fff1f1c7fff 0x5fff31ffe3e38fff

def z878 : W := mkw 0x47f7400003d24800 0x08fee800007a4900 0xeffff00003fffe03 0xfdfffe00007fffc0

def z879 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0xfffffe631f1c7fff 0x5fffffcc63e38fff

def z880 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0xfffff0631ffffe07 0xfffffe0c63ffffc0

def z881 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0xffffffffff007e07 0x1fffffffffe00fc0

def z882 : W := mkw 0x72d9c663151e36d9 0x2e5b38cc62a3c6db 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z883 : W := mkw 0xb03ff20bf8497e48 0xb607fe417f092fc9 0xa03ff003fc007e04 0x1407fe007f800fc0

def z884 : W := mkw 0x000ab20bec49724a 0x800156417d892e49 0xa007f003fc007004 0x1400fe007f800e00

def z885 : W := mkw 0x02d1600848000000 0x005a2c0109000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z886 : W := mkw 0x000020ad6c2491c2 0x00000415ad849238 0x79c7f1fffcff81c6 0xef38fe3fff9ff038

def z887 : W := mkw 0x1008020314001249 0x0201004062800249 0xfe380e031f007fff 0x1fc701c063e00fff

def z888 : W := mkw 0x4d6e0b93a2e25b68 0xc9adc172745c4b6d 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z889 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0x8ef9f00003fffe03 0xf1df3e00007fffc0

def z890 : W := mkw 0x0500290848000000 0x00a0052109000000 0x77c7fffffc000004 0x0ef8ffffff800000

def z891 : W := mkw 0x0d2c0b8382a01368 0x01a581707054026d 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z892 : W := mkw 0x0d26098122e05960 0x01a4c130245c0b2c 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z893 : W := mkw 0xa564e939cd1c36d9 0x14ac9d2739a386db 0x8946719ce31c7ffb 0x5128ce339c638fff

def z894 : W := mkw 0x3299820315183649 0x0653304062a306c9 0xfeb98e031f1c7fff 0x5fd731c063e38fff

def z895 : W := mkw 0x080a0b83a0605368 0x81014170740c0a6d 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z896 : W := mkw 0x32d98673151c36d9 0x065b30ce62a386db 0xfef98e7f1f1c7fff 0x5fdf31cfe3e38fff

def z897 : W := mkw 0x72998667151eb6d9 0x4e5330cce2a3d6db 0xfeb98e631f1fffff 0x7fd731cc63e3ffff

def z898 : W := mkw 0x0fc00df4002481b0 0x41f801be80049036 0x5fc00ffc00ff81fa 0xebf801ff801ff03f

def z899 : W := mkw 0x4fc0099403b28120 0x49f8013280765024 0x5fc00f9c03ff81fb 0xebf801f3807ff03f

def z900 : W := mkw 0x00002d5848000000 0x000005ab09000000 0x71c7fffffc000004 0x0e38ffffff800000

def z901 : W := mkw 0xfffd4f5293920639 0x5fffa9ea527240c7 0x06380e0003000e39 0x00c701c0006001c7

def z902 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0x8eb98e601f1c7fff 0x51d731cc03e38fff

def z903 : W := mkw 0x000822af6c2493ca 0x00010455ed849279 0x10000ffffc0001fc 0x020001ffff80003f

def z904 : W := mkw 0xfffd6f5adb920c30 0x7fffadeb5b724186 0x77ffffffff000e3d 0x0effffffffe001c7

def z905 : W := mkw 0x72d1f46c5d1fa493 0x2e5a3e8d8ba3f492 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z906 : W := mkw 0x6037d00003db6c00 0x2c06fa00007b6d80 0xe9fff00003fffe03 0xfd3ffe00007fffc0

def z907 : W := mkw 0x0d262988eae04920 0x81a4c5311d5c0924 0x0146719ce0e00000 0x8028ce339c1c0000

def z908 : W := mkw 0xbffd6f5adb900e39 0x97ffadeb5b7201c7 0x77ffffffff000e3d 0x0effffffffe001c7

def z909 : W := mkw 0x052e028322e05b48 0x00a5c050645c0b69 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z910 : W := mkw 0xdffd4f5293920a38 0xdbffa9ea52724147 0x06380e0003000e39 0x00c701c0006001c7

def z911 : W := mkw 0x97fd6f5ada800800 0x12ffadeb5b500100 0x77ffffffff000e05 0x0effffffffe001c0

def z912 : W := mkw 0x80002918c8000000 0x1000052319000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z913 : W := mkw 0x47c004e403b68190 0x08f8009c8076d032 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z914 : W := mkw 0x0d080b83a2a01368 0x81a101707454026d 0xff380f83e3e07ffb 0x9fe701f07c7c0fff

def z915 : W := mkw 0xf7fd6f5adb920e19 0x3effadeb5b7241c3 0x77ffffffff000e3d 0x0effffffffe001c7

def z916 : W := mkw 0xf7fd6f5adb920c00 0x3effadeb5b724180 0x7fffffffffff8e07 0xeffffffffffff1c0

def z917 : W := mkw 0xd7fd6f5ad9120000 0x1affadeb5b224000 0x77fffffffc1f8004 0x6effffffff83f000

def z918 : W := mkw 0x0008020300001248 0x0001004060000249 0xfeb98e631f007fff 0x1fd731cc63e00fff

def z919 : W := mkw 0x67f7d000a3db6c00 0xacfefa00147b6d80 0xeffff000e3fffe03 0xfdfffe001c7fffc0

def z920 : W := mkw 0xb291a4785d1c2491 0x1652348f0ba38492 0x0081807c1c1c0004 0x4010300f83838000

def z921 : W := mkw 0x0000a0ad4c2cb1c0 0x00001415a9859638 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z922 : W := mkw 0x47c290a527fff1c2 0x08f85214a4fffe38 0xcfc0000003fff1c3 0xf9f80000007ffe38

def z923 : W := mkw 0x9008220ad8000000 0x120104415b000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z924 : W := mkw 0x856c6b1ac8000000 0x10ad8d6359000000 0x77fffffffc000004 0x0effffffff800000

def z925 : W := mkw 0x67d1d000039b2400 0x2cfa3a0000736480 0xeff9f00003fffe03 0xfdff3e00007fffc0

def z926 : W := mkw 0x002e0283a0605b48 0x8005c050740c0b69 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z927 : W := mkw 0x47c020084b920000 0x08f8040109724000 0x7fc7f1ffffff8007 0xeff8fe3ffffff000

def z928 : W := mkw 0x6ff54df403b68db0 0x6dfea9be8076d1b6 0x7ffffffc03ff8ffb 0xefffffff807ff1ff

def z929 : W := mkw 0x5fd10df413b681b0 0x4bfa21be8276d036 0x5fc18ffc1fff81ff 0xebf831ff83fff03f

def z930 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0xae3ff00003fffe03 0xf5c7fe00007fffc0

def z931 : W := mkw 0x4d6e5b97a2e3db68 0xe9adcb72f45c7b6d 0xff7e7f9fe3e3fffb 0xbfefcff3fc7c7fff

def z932 : W := mkw 0x080290a5246df1f2 0x41005214a48dbe3e 0x8800000000fff1fa 0xf1000000001ffe3f

def z933 : W := mkw 0x07fd6b0ac8000000 0x00ffad6159000000 0x77fffffffc000004 0x0effffffff800000

def z934 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0xffc7fffffffff1ff 0xfff8fffffffffe3f

def z935 : W := mkw 0x953d6b0ad8000000 0x12a7ad615b000000 0x77fffffffc000004 0x0effffffff800000

def z936 : W := mkw 0x0002b0ad6c6df3ca 0x00005615ad8dbe79 0xf9c7f1ffffffffff 0xff38fe3fffffffff

def z937 : W := mkw 0x2002b0ad6c6dfdc2 0x24005615ad8dbfb8 0xf9c7f1fffcffffc6 0xff38fe3fff9ffff8

def z938 : W := mkw 0x052e0b83a0605348 0x00a5c170740c0a69 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z939 : W := mkw 0x000220ad6864d1c0 0x00004415ad0c9a38 0xf9c7f1fffcfff1c6 0xff38fe3fff9ffe38

def z940 : W := mkw 0x953d6f5ad8000000 0x12a7adeb5b000000 0x773ffffffc000004 0x0ee7ffffff800000

def z941 : W := mkw 0x0291200848000000 0x0052240109000000 0x77fff1fffc000004 0x0efffe3fff800000

def z942 : W := mkw 0x0d6e4b83a2e05b68 0x81adc970745c0b6d 0xff7e7f83e3e07ffb 0x9fefcff07c7c0fff

def z943 : W := mkw 0x67d3900003db6400 0x0cfa7200007b6c80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z944 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0x9e380f83e3e07ffb 0x93c701f07c7c0fff

def z945 : W := mkw 0x000000a400248180 0x0000001480049030 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z946 : W := mkw 0xfffd4f5293920e28 0xbfffa9ea527241c5 0x06380e0003000e39 0x00c701c0006001c7

def z947 : W := mkw 0x18082fff7c2493fb 0x430105ffef84927f 0x10000ffffc0001fc 0x020001ffff80003f

def z948 : W := mkw 0x4d400df403b681b0 0x49a801be8076d036 0x19400ffc03ff81fb 0xe32801ff807ff03f

def z949 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0x11c7f1fffcff81c4 0xe238fe3fff9ff038

def z950 : W := mkw 0x67f7d44003db6c00 0x2cfefa88007b6d80 0xfffffe6003fffe03 0xffffffcc007fffc0

def z951 : W := mkw 0x6ff7d90083db6c20 0xadfefb20107b6d84 0xeffff00003fffe03 0xfdfffe00007fffc0

def z952 : W := mkw 0x0d2e0b83a2e05b68 0x81a5c170745c0b6d 0xfffe0f83e3fffffb 0xffffc1f07c7fffff

def z953 : W := mkw 0x000822afec2493ca 0x80010455fd849279 0x100001fffc0001c4 0x0200003fff800038

def z954 : W := mkw 0x97d16d5858000000 0x12fa2dab0b000000 0x77c7fffffc000004 0x0ef8ffffff800000

def z955 : W := mkw 0x0002b0096c497042 0x000056012d892e08 0xf9c7f1fffcfff006 0xff38fe3fff9ffe00

def z956 : W := mkw 0x957d6b1ad8000000 0x12afad635b000000 0x71fff1fffc000004 0x0e3ffe3fff800000

def z957 : W := mkw 0x98082ffff82493f8 0xd30105ffff04927f 0x10000ffffc0001fc 0x020001ffff80003f

def z958 : W := mkw 0x4d0009a403b681b0 0x49a001348076d036 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z959 : W := mkw 0x90082f5ad8000000 0x120105eb5b000000 0x3007fffffc000004 0x0600ffffff800000

def z960 : W := mkw 0x052e0b03a0405a48 0x80a5c16074080b49 0xff3e0f83e3007ffb 0x1fe7c1f07c600fff

def z961 : W := mkw 0xd7fd6f5ada820800 0x3affadeb5b504100 0x77fffffffc000004 0x0effffffff800000

def z962 : W := mkw 0x4d2e0b87a2e2db68 0xc9a5c170f45c5b6d 0xff3e0f83e3e3fffb 0xbfe7c1f07c7c7fff

def z963 : W := mkw 0x47e6500003d34800 0x28fcca00007a6900 0xeffe700003fffe03 0xfdffce00007fffc0

def z964 : W := mkw 0x6577d00003db6c00 0x2caefa00007b6d80 0xa97ff00003fffe03 0xf52ffe00007fffc0

def z965 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x11c7fffffc000004 0x0238ffffff800000

def z966 : W := mkw 0x0d260980a2e04920 0x81a4c130145c0924 0xff3e0f80e3e07ffb 0x9fe7c1f01c7c0fff

def z967 : W := mkw 0x8d262998eae04920 0x91a4c5331d5c0924 0x0106019ce0e00000 0x8020c0339c1c0000

def z968 : W := mkw 0xb03ff20bfc49764b 0x1607fe417f892ec9 0xa03ff003fc007e04 0x1407fe007f800fc0

def z969 : W := mkw 0x4a8004e403b681b0 0x4950009c8076d036 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z970 : W := mkw 0x3299064311101659 0x065320c8622202cb 0xfeb98e631f007fff 0x1fd731cc63e00fff

def z971 : W := mkw 0x6526900003db6c00 0x2ca4d200007b6d80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z972 : W := mkw 0x0d2c0b83a2a01b68 0x81a581707454036d 0xfe380f83e3007ffb 0x1fc701f07c600fff

def z973 : W := mkw 0x4d66399ceae3c922 0xc9acc7339d5c7924 0x0146719ce0e38000 0xa028ce339c1c7000

def z974 : W := mkw 0x97fd6f5ad8000208 0x12ffadeb5b000041 0x77ffffffff000e3d 0x0effffffffe001c7

def z975 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0xfffff1fc03fffe03 0xfffffe3f807fffc0

def z976 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0xfffff183e3fffe03 0xfffffe307c7fffc0

def z977 : W := mkw 0x20088223051c36d9 0x0401104460a386db 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z978 : W := mkw 0x000ab20b6c49724a 0x000156416d892e49 0xa03ff003fc007e04 0x1407fe007f800fc0

def z979 : W := mkw 0x87e46d58c8000000 0x10fc8dab19000000 0x77c7fffffc000004 0x0ef8ffffff800000

def z980 : W := mkw 0x600290a5257ff5c2 0x2c005214a4affeb8 0x8800000000fff1c2 0xf1000000001ffe38

def z981 : W := mkw 0xb03ff20bdc497e49 0x3607fe417b892fc9 0xa03ff003fc007e04 0x1407fe007f800fc0

def z982 : W := mkw 0x957d6f5ad8000000 0x12afadeb5b000000 0x317ffffffc000004 0x062fffffff800000

def z983 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0x9e380e631f1c7fff 0x53c701cc63e38fff

def z984 : W := mkw 0x4fc00df4a3b681b0 0xc9f801be9476d036 0x5fc00ffce3ff81fb 0xebf801ff9c7ff03f

def z985 : W := mkw 0xd7fd4f5293920000 0x1affa9ea52724000 0x06380e0003000001 0x00c701c000600000

def z986 : W := mkw 0x0d26298ceae0c922 0x81a4c5319d5c1924 0x0106019ce0e00000 0x8020c0339c1c0000

def z987 : W := mkw 0x400290a526eff9c2 0x28005214a4ddff38 0x8800000000fff1c2 0xf1000000001ffe38

def z988 : W := mkw 0x32999667151db6db 0x065332cce2a3b6db 0xfeb98e631f1fffff 0x7fd731cc63e3ffff

def z989 : W := mkw 0x97fd620ad8000000 0x12ffac415b000000 0x77fff1fffc000004 0x0efffe3fff800000

def z990 : W := mkw 0x67f5c000039a2400 0x0cfeb80000734480 0xeffff00003fffe03 0xfdfffe00007fffc0

def z991 : W := mkw 0x02888663051c32d8 0x005110cc60a3865b 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z992 : W := mkw 0x680290a527fff7fb 0x4d005214a4fffeff 0x8800000003fffffb 0xf1000000007fffff

def z993 : W := mkw 0x0540291848000000 0x00a8052309000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z994 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x7fc7fffc03ff81fb 0xeff8ffff807ff03f

def z995 : W := mkw 0x6293900003db6c00 0x2c527200007b6d80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z996 : W := mkw 0x2002b0ad6c6df7cb 0x04005615ad8dbef9 0xf9c7f1fffcffffc6 0xff38fe3fff9ffff8

def z997 : W := mkw 0x400290a527fff1c2 0x08005214a4fffe38 0x8800000003fff1c3 0xf1000000007ffe38

def z998 : W := mkw 0x8d6e4b93a2e05b68 0x91adc972745c0b6d 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z999 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0xa1fff00000fffe00 0xf43ffe00001fffc0

def z1000 : W := mkw 0x12990663111412d8 0x025320cc6222825b 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z1001 : W := mkw 0x4fc00dd003b20120 0x09f801ba00764024 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1002 : W := mkw 0x32d9c663151c36d9 0x065b38cc62a386db 0xfef9fe631f1c7fff 0x5fdf3fcc63e38fff

def z1003 : W := mkw 0x000290a526edf9c2 0x00005214a4ddbf38 0x8800000003ffffc3 0xf1000000007ffff8

def z1004 : W := mkw 0x4fd10df403b681b0 0x49fa21be8076d036 0x7ff98ffc03ff81fb 0xefff31ff807ff03f

def z1005 : W := mkw 0xb7fd6f5ad8000c00 0x36ffadeb5b000180 0x77fffffffc000e04 0x0effffffff8001c0

def z1006 : W := mkw 0x48000df403b681b0 0x490001be8076d036 0x59c00ffc03ff81fb 0xeb3801ff807ff03f

def z1007 : W := mkw 0xf2d1f47c591fa490 0x7e5a3e8f8b23f492 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z1008 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0x7fc60fffe3ff81fb 0xeff8c1fffc7ff03f

def z1009 : W := mkw 0x9000245858000000 0x1200048b0b000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z1010 : W := mkw 0x67f7d0a527fffdc2 0x2cfefa14a4ffffb8 0x8e38000003ffffc3 0xf1c70000007ffff8

def z1011 : W := mkw 0xf2d1f4785d1f2491 0x3e5a3e8f0ba3e492 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z1012 : W := mkw 0x97f56d58d8000000 0x12feadab1b000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z1013 : W := mkw 0x0d263988eae14922 0x81a4c7311d5c2924 0x01067180e0e00000 0x8020ce301c1c0000

def z1014 : W := mkw 0x000290a5257df1d2 0x00005214a4afbe3a 0x8800000003fff1fb 0xf1000000007ffe3f

def z1015 : W := mkw 0x07c0200848000000 0x00f8040109000000 0x77c7f1fffc000004 0x0ef8fe3fff800000

def z1016 : W := mkw 0x0002b02c4c4de082 0x000056058989bc10 0xf9c7f1fffcfff006 0xff38fe3fff9ffe00

def z1017 : W := mkw 0x200290a5246df7cb 0x04005214a48dbef9 0x8800000000ffffc2 0xf1000000001ffff8

def z1018 : W := mkw 0x4fe40df483b689b0 0xc9fc81be9076d136 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1019 : W := mkw 0x080009a4002481a0 0x0100013480049034 0x59c00ffc00ff81fa 0xeb3801ff801ff03f

def z1020 : W := mkw 0x30198223151c36d9 0x0603304462a386db 0xfe398e031f1c7fff 0x5fc731c063e38fff

def z1021 : W := mkw 0x9ffd6f5ad8000228 0x93ffadeb5b000045 0x77fffffffc00003c 0x0effffffff800007

def z1022 : W := mkw 0x22918461051c34d0 0x0452308c20a3869a 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z1023 : W := mkw 0x002c220ac8000000 0x0005844159000000 0x71fff1fffc000004 0x0e3ffe3fff800000

def z1024 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x363ffffffc000004 0x06c7ffffff800000

def z1025 : W := mkw 0x92d96f5ad8000000 0x125b2deb5b000000 0x71c7fffffc000004 0x0e38ffffff800000

def z1026 : W := mkw 0x0002b0ad6c6df1c2 0x00005615ad8dbe38 0xfffff1ffffffffc7 0xfffffe3ffffffff8

def z1027 : W := mkw 0x00080223040412c8 0x0001004460808259 0xfe380e631f007fff 0x1fc701cc63e00fff

def z1028 : W := mkw 0x62f7d00003db6c00 0x2c5efa00007b6d80 0xa8fff00003fffe03 0xf51ffe00007fffc0

def z1029 : W := mkw 0x3299d663151d36d9 0x26533acc62a3a6db 0xfeb9fe631f1c7fff 0x5fd73fcc63e38fff

def z1030 : W := mkw 0xfffd6f5adb920639 0x5fffadeb5b7240c7 0x77ffffffff000e3d 0x0effffffffe001c7

def z1031 : W := mkw 0x2537d00002c96c00 0x24a6fa0000592d80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z1032 : W := mkw 0x4fe44df403b689b0 0x69fc89be8076d136 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1033 : W := mkw 0x100822af7c2493cb 0x02010455ef849279 0x100001fffc0001c4 0x0200003fff800038

def z1034 : W := mkw 0xb291e4685d1c2491 0x16523c8d0ba38492 0x0081f0601c1c0004 0x40103e0c03838000

def z1035 : W := mkw 0x92992f5ad8000000 0x125325eb5b000000 0x77fffffffc000004 0x0effffffff800000

def z1036 : W := mkw 0xdffd6f5adb920a38 0xdbffadeb5b724147 0x77ffffffff000e3d 0x0effffffffe001c7

def z1037 : W := mkw 0xb7fd6f5ad9100411 0x16ffadeb5b220082 0x77fffffffc000004 0x0effffffff800000

def z1038 : W := mkw 0x0802b0ad6c6df1f2 0x41005615ad8dbe3e 0xf9c7f1fffcfff1fe 0xff38fe3fff9ffe3f

def z1039 : W := mkw 0x4d6e4b83a2e25b68 0xa9adc970745c4b6d 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z1040 : W := mkw 0x00082b0ac8000000 0x0001056159000000 0x71c7fffffc000004 0x0e38ffffff800000

def z1041 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0x8f7e700003fffe03 0xf1efce00007fffc0

def z1042 : W := mkw 0x200290a5246dfdc2 0x24005214a48dbfb8 0x8800000000ffffc2 0xf1000000001ffff8

def z1043 : W := mkw 0x97fd6f5ad8000000 0x12ffadeb5b000000 0x21fff1fffc000004 0x043ffe3fff800000

def z1044 : W := mkw 0x0d000df402a481b0 0x41a001be80549036 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1045 : W := mkw 0x280290a527fdfffb 0x85005214a4ffbfff 0x8800000003fffffb 0xf1000000007fffff

def z1046 : W := mkw 0x98082fffdc2493f9 0x530105fffb84927f 0x10000ffffc0001fc 0x020001ffff80003f

def z1047 : W := mkw 0x6fd10df403b685b0 0x4dfa21be8076d0b6 0x5ff80ffc03ff8ffb 0xebff01ff807ff1ff

def z1048 : W := mkw 0x0d2c2b0aca800a28 0x81a5856159500145 0x77ffffffff000e3d 0x0effffffffe001c7

def z1049 : W := mkw 0x27b7900003d96c00 0x04f6f200007b2d80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z1050 : W := mkw 0x47c00d7003960090 0x08f801ae0072c012 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1051 : W := mkw 0x0d2e9ba7a6edfbea 0x81a5d374f4ddbf7d 0x8e380e0003fffffb 0xf1c701c0007fffff

def z1052 : W := mkw 0x3299864314083649 0x065330c8628106c9 0xfeb98e631f007fff 0x1fd731cc63e00fff

def z1053 : W := mkw 0x77f7d44013db6c00 0x2efefa88027b6d80 0xeffff0601ffffe07 0xfdfffe0c03ffffc0

def z1054 : W := mkw 0x4fe44df403b681b0 0x49fc89be8076d036 0x5fc67ffc03ff81fb 0xebf8cfff807ff03f

def z1055 : W := mkw 0x0f800de403b481b0 0x01f001bc80769036 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1056 : W := mkw 0x97fd6f5ad9100000 0x12ffadeb5b220000 0x7fffffffff1c0007 0x4fffffffffe38000

def z1057 : W := mkw 0x32998663151c36d9 0x065330cc62a386db 0xffbf8fe3ff1c7fff 0x5ff7f1fc7fe38fff

def z1058 : W := mkw 0x77f7d44013db6c11 0x2efefa88027b6d82 0xeffff00003fffe03 0xfdfffe00007fffc0

def z1059 : W := mkw 0x8040601848000000 0x10080c0309000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z1060 : W := mkw 0x082e0b83a0605b68 0x8105c170740c0b6d 0xfe3e0f83e3007ffb 0x1fc7c1f07c600fff

def z1061 : W := mkw 0x000004e400248190 0x0000009c80049032 0x59c00ffc00ff81fa 0xeb3801ff801ff03f

def z1062 : W := mkw 0xdffd6f5adb920030 0x5bffadeb5b724006 0x7fffffffffff803f 0xeffffffffffff007

def z1063 : W := mkw 0x0d2e0b8282e04920 0x01a5c170505c0924 0xff3e0f83e3e07ffb 0x9fe7c1f07c7c0fff

def z1064 : W := mkw 0x903ff20bfc497a4a 0x9207fe417f892f49 0xa03ff003fc007e04 0x1407fe007f800fc0

def z1065 : W := mkw 0x97f5645858000000 0x12feac8b0b000000 0x77fff1fffc000004 0x0efffe3fff800000

def z1066 : W := mkw 0x7fd10df413b685b1 0x4ffa21be8276d0b6 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1067 : W := mkw 0x4fc00df403b681b0 0x49f801be8076d036 0xfff80ffc03fffffb 0xffff01ff807fffff

def z1068 : W := mkw 0x62f7d000015b6c00 0x2c5efa00002b6d80 0xe9fff00000fffe02 0xfd3ffe00001fffc0

def z1069 : W := mkw 0x0008820304083248 0x0001104060810649 0xfe398e031f007fff 0x1fc731c063e00fff

def z1070 : W := mkw 0x9011600858000000 0x12022c010b000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z1071 : W := mkw 0x67f7d44003db6c10 0x2cfefa88007b6d82 0xeffffe0003fffe3b 0xfdffffc0007fffc7

def z1072 : W := mkw 0x32998667151cb6d9 0x065330cce2a396db 0xfef98e7f1f1fffff 0x7fdf31cfe3e3ffff

def z1073 : W := mkw 0xe7f7d91083db6c00 0x3cfefb22107b6d80 0xeffff00003fffe03 0xfdfffe00007fffc0

def z1074 : W := mkw 0x1291244858000000 0x025224890b000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z1075 : W := mkw 0x00080b0380001248 0x0001016070000249 0xfe380f83e3007ffb 0x1fc701f07c600fff

def z1076 : W := mkw 0xdffd6f5ada820020 0x5bffadeb5b504004 0x77fffffffc000004 0x0effffffff800000

def z1077 : W := mkw 0x87f56918c8000000 0x10fead2319000000 0x77fff1fffc000004 0x0efffe3fff800000

def z1078 : W := mkw 0x1d2e0b83b6e05b69 0x83a5c17076dc0b6d 0xff3e0f83ffe07fff 0x9fe7c1f07ffc0fff

def z1079 : W := mkw 0xf2d1e47c5d1ea491 0x5e5a3c8f8ba3d492 0x00c1f07c1c1f8004 0x60183e0f8383f000

def z1080 : W := mkw 0x4a800df403b681b0 0x495001be8076d036 0x5e800ffc03ff81fb 0xebd001ff807ff03f

def z1081 : W := mkw 0x98082ffffc2493ea 0x930105ffff84927d 0x10000ffffc0001fc 0x020001ffff80003f

def z1082 : W := mkw 0x32998662111c2490 0x065330cc42238492 0xfeb98e631f1c7fff 0x5fd731cc63e38fff

def z1083 : W := mkw 0x903d6f5ad8000000 0x1207adeb5b000000 0x71fffffffc000004 0x0e3fffffff800000

def z1084 : W := mkw 0x000a020320405248 0x0001404064080a49 0xfe3e0e03e3007ffb 0x1fc7c1c07c600fff

def z1085 : W := mkw 0x67f7d45003db6c10 0x6cfefa8a007b6d82 0xeffff00003fffe03 0xfdfffe00007fffc0

def z1086 : W := mkw 0x000290a5246df3db 0x00005214a48dbe7b 0x8800000000fff1fa 0xf1000000001ffe3f

def z1087 : W := mkw 0x0d2c0b83a0201368 0x81a581707404026d 0xff3e0f83e3007ffb 0x1fe7c1f07c600fff

def z1088 : W := mkw 0x67f7dd5003db6c00 0x2cfefbaa007b6d80 0xeffffe0003fffe03 0xfdffffc0007fffc0

def z1089 : W := mkw 0x80246008c8000000 0x10048c0119000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z1090 : W := mkw 0x9ffd6f5ada800020 0x13ffadeb5b500004 0x77ffffffff00003d 0x0effffffffe00007

def z1091 : W := mkw 0x17fd664a58000000 0x02ffacc94b000000 0x77fffffffc000004 0x0effffffff800000

def z1092 : W := mkw 0x000290a5246dfbca 0x80005214a48dbf79 0x8800000000ffffc2 0xf1000000001ffff8

def z1093 : W := mkw 0x0002900000496000 0x0000520000092c00 0xeffff00003fffe03 0xfdfffe00007fffc0

def z1094 : W := mkw 0x05242908c8000000 0x00a4852119000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z1095 : W := mkw 0x0d2e0b97a2e0db68 0xc1a5c172f45c1b6d 0xff3e0f9fe3e07ffb 0x9fe7c1f3fc7c0fff

def z1096 : W := mkw 0x002c020380001248 0x0005804070000249 0xfe3e0e03e3007ffb 0x1fc7c1c07c600fff

def z1097 : W := mkw 0x6fc00df403b68db0 0x6df801be8076d1b6 0x5fc00ffc03ff8ffb 0xebf801ff807ff1ff

def z1098 : W := mkw 0x02c0245848000000 0x0058048b09000000 0x71c7f1fffc000004 0x0e38fe3fff800000

def z1099 : W := mkw 0x052e0203a2c05a48 0x80a5c04074580b49 0xff3e0e03e3e07ffb 0x9fe7c1c07c7c0fff

def z1100 : W := mkw 0xdfd14df413b681b0 0x5bfa29be8276d036 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1101 : W := mkw 0x32999663151d36d9 0x065332cc62a3a6db 0xfef9fe631f1fffff 0x7fdf3fcc63e3ffff

def z1102 : W := mkw 0x600290a527ffffdb 0x2c005214a4fffffb 0x8800000003fffffb 0xf1000000007fffff

def z1103 : W := mkw 0xd7fd6f5adb920000 0x1affadeb5b724000 0x77ffffffff000005 0x0effffffffe00000

def z1104 : W := mkw 0x6fd14df403b685b0 0x6dfa29be8076d0b6 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1105 : W := mkw 0x30088663151c36d9 0x060110cc62a386db 0xfe380e631f1c7fff 0x5fc701cc63e38fff

def z1106 : W := mkw 0x2013900000496400 0x0402720000092c80 0xe9fff00000fffe02 0xfd3ffe00001fffc0

def z1107 : W := mkw 0x32918460151c2491 0x0652308c02a38492 0xfeb98e601f1c7fff 0x5fd731cc03e38fff

def z1108 : W := mkw 0x0280244848000000 0x0050048909000000 0x77c7fffffc000004 0x0ef8ffffff800000

def z1109 : W := mkw 0x72d9d677151fb6d9 0x6e5b3acee2a3f6db 0xfef9fe7f1f1fffff 0x7fdf3fcfe3e3ffff

def z1110 : W := mkw 0x4d4009b402a681a0 0x49a801368054d034 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1111 : W := mkw 0x67f7d00003db6c00 0x2cfefa00007b6d80 0xfffffe0003fffffb 0xffffffc0007fffff

def z1112 : W := mkw 0x07c00df401348190 0x00f801be80269032 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1113 : W := mkw 0x47c0047403968090 0x48f8008e8072d012 0x5fc00e7c03ff81fb 0xebf801cf807ff03f

def z1114 : W := mkw 0x1019020310001248 0x0203204062000249 0xfe398e031f007fff 0x1fc731c063e00fff

def z1115 : W := mkw 0x4d6e0b83a2e25b68 0x89adc170745c4b6d 0xff7e0f83e3e3fffb 0xbfefc1f07c7c7fff

def z1116 : W := mkw 0x000290a5246df1c2 0x00005214a48dbe38 0xc9c0000000fff1c2 0xf9380000001ffe38

def z1117 : W := mkw 0x5fc00df417b681b1 0x4bf801be82f6d036 0x5fc00ffc1fff81ff 0xebf801ff83fff03f

def z1118 : W := mkw 0x4d4009b403b681b0 0x49a801368076d036 0x5f400f9c03ff81fb 0xebe801f3807ff03f

def z1119 : W := mkw 0x67f7d45003db6c00 0x2cfefa8a007b6d80 0xeffff07c03fffe03 0xfdfffe0f807fffc0

def z1120 : W := mkw 0x67f7d91003db6c00 0x2cfefb22007b6d80 0xeffff19c03fffe03 0xfdfffe33807fffc0

def z1121 : W := mkw 0x1008264a58000000 0x020104c94b000000 0x71c7fffffc000004 0x0e38ffffff800000

def z1122 : W := mkw 0x17bd2f4ad8000000 0x02f7a5e95b000000 0x77fffffffc000004 0x0effffffff800000

def z1123 : W := mkw 0x00080203a0001248 0x8001004074000249 0xfe380e03e3007ffb 0x1fc701c07c600fff

def z1124 : W := mkw 0x4d66798ceae3c922 0xa9accf319d5c7924 0x0146719ce0e38000 0xa028ce339c1c7000

def z1125 : W := mkw 0x0d2e5b83a2e15b68 0xa1a5cb70745c2b6d 0xff3e7f83e3e07ffb 0x9fe7cff07c7c0fff

def z1126 : W := mkw 0xb7fd6f5ad8000609 0x16ffadeb5b0000c1 0x77fffffffc000e04 0x0effffffff8001c0

def z1127 : W := mkw 0x92bd6f5ad8000000 0x1257adeb5b000000 0x76bffffffc000004 0x0ed7ffffff800000

def z1128 : W := mkw 0xcfe44df483b681b0 0x59fc89be9076d036 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1129 : W := mkw 0x6566d00003db6c00 0x2cacda00007b6d80 0xef7e700003fffe03 0xfdefce00007fffc0

def z1130 : W := mkw 0x303fb20bfc497e4b 0x8607f6417f892fc9 0xa03ff003fc007e04 0x1407fe007f800fc0

def z1131 : W := mkw 0x0fc00df402a481a0 0x01f801be80549034 0x5fc00ffc03ff81fb 0xebf801ff807ff03f

def z1132 : W := mkw 0xcd66799ccae3c920 0x79accf33995c7924 0x0146719ce0e38000 0xa028ce339c1c7000

def z1133 : W := mkw 0x97fd6f5ad8000a08 0x92ffadeb5b000141 0x77fffffffc000e04 0x0effffffff8001c0

def z1134 : W := mkw 0x4fe40df483b681b0 0x49fc81be9076d036 0x5fc60ffce3ff81fb 0xebf8c1ff9c7ff03f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z7,z2,z3,z5,z6])],[(0,[z0,z8,z1,z2,z3,z5,z6]),(0,[z0,z9,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z10,z6]),(0,[z11,z0,z12,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z13,z6]),(0,[z0,z1,z14,z2,z3,z15,z6]),(0,[z0,z1,z16,z2,z3,z5,z6])],[(0,[z0,z1,z2,z17,z3,z5,z6]),(0,[z18,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z19,z2,z3,z5,z6])],[(1,[z20,z21,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z22]),(0,[z23,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z24,z5,z6]),(0,[z0,z25,z1,z2,z3,z5,z6])],[(0,[z20,z26,z0,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z27,z6]),(0,[z0,z1,z28,z3,z5,z6,z29])],[(0,[z0,z1,z2,z3,z5,z6,z30]),(0,[z31,z0,z1,z2,z3,z5,z6]),(0,[z32,z26,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z33]),(0,[z0,z1,z34,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z35,z6]),(0,[z0,z36,z1,z2,z3,z5,z6]),(1,[z0,z1,z28,z3,z5,z29]),(0,[z0,z1,z2,z3,z5,z37,z6]),(0,[z38,z1,z2,z3,z5,z6,z39])],[(0,[z40,z41,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z42,z5,z6]),(0,[z0,z1,z2,z43,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z44,z6]),(0,[z0,z1,z2,z3,z5,z6,z45]),(0,[z0,z1,z2,z3,z46,z5,z6])],[(0,[z0,z47,z1,z2,z3,z5,z6]),(0,[z48,z0,z49,z1,z3,z5,z6]),(0,[z41,z0,z50,z1,z2,z3,z5]),(0,[z26,z0,z1,z51,z2,z3,z5])]],
   [[(0,[z52,z0,z1,z2,z3,z5,z6]),(0,[z26,z0,z0,z1,z2,z3,z5]),(0,[z0,z53,z1,z2,z3,z5,z6]),(0,[z54,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z55])],[(0,[z56,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z57,z2,z58,z3,z6]),(0,[z48,z26,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z59,z6])],[(1,[z0,z60,z2,z3,z5,z6]),(0,[z0,z1,z61,z2,z3,z5,z6]),(0,[z62,z0,z1,z63,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z64,z6]),(0,[z0,z1,z2,z65,z3,z5,z6])],[(0,[z66,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z67,z3,z5,z6]),(0,[z26,z0,z1,z68,z2,z3,z5]),(0,[z0,z1,z63,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z69,z6])],[(0,[z0,z70,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z71]),(1,[z41,z0,z1,z2,z3,z5]),(0,[z26,z0,z1,z2,z3,z5,z72]),(1,[z0,z1,z2,z73,z74,z6])],[(0,[z0,z1,z2,z75,z5,z76,z6]),(0,[z41,z0,z1,z2,z77,z3,z5]),(0,[z78,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z79,z2,z3,z5,z80]),(0,[z0,z1,z2,z81,z3,z5,z6]),(0,[z0,z82,z1,z2,z3,z5,z6])],[(0,[z41,z83,z0,z1,z2,z3,z5]),(0,[z41,z0,z1,z84,z2,z3,z5]),(0,[z62,z26,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z85,z3,z5,z6]),(0,[z0,z1,z2,z86,z3,z5,z87]),(0,[z0,z1,z2,z3,z88,z5,z6]),(0,[z0,z1,z89,z3,z5,z15,z6]),(0,[z0,z1,z90,z2,z3,z5,z6])],[(0,[z0,z1,z91,z2,z3,z5,z6])]],
   [[(0,[z0,z92,z1,z2,z3,z5,z6]),(0,[z0,z93,z1,z2,z3,z5,z94]),(0,[z0,z1,z95,z2,z3,z5,z6])],[(0,[z11,z1,z2,z86,z3,z5,z6]),(0,[z0,z96,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z97,z5,z6])],[(0,[z0,z1,z98,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z99,z5,z6]),(0,[z0,z1,z2,z100,z3,z5,z6]),(0,[z0,z101,z1,z2,z77,z5,z6]),(0,[z0,z1,z2,z3,z102,z5,z6])],[(0,[z41,z20,z0,z1,z2,z3,z5]),(1,[z0,z1,z103,z3,z5,z6]),(0,[z104,z0,z1,z2,z3,z5,z6]),(0,[z105,z0,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z106,z39])],[(1,[z0,z1,z7,z2,z3,z5]),(0,[z0,z1,z2,z3,z107,z5,z6]),(0,[z0,z1,z2,z108,z3,z5,z6]),(0,[z109,z1,z2,z3,z5,z94,z6]),(0,[z110,z0,z1,z2,z3,z5,z6]),(0,[z0,z111,z1,z63,z3,z5,z6]),(0,[z0,z112,z1,z2,z3,z5,z6]),(1,[z0,z1,z14,z89,z3,z6]),(0,[z0,z1,z113,z2,z3,z5,z6]),(0,[z114,z0,z1,z2,z3,z5,z6])],[(0,[z0,z115,z1,z116,z3,z5,z6]),(0,[z109,z0,z1,z2,z3,z75,z6]),(0,[z0,z117,z1,z2,z3,z5,z6]),(0,[z118,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z3,z5,z119,z6]),(1,[z0,z1,z2,z120,z5,z6]),(0,[z0,z121,z1,z2,z122,z5,z6]),(0,[z123,z1,z2,z3,z5,z6,z72])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z0,z124,z1,z2,z3,z5,z6]),(0,[z125,z0,z1,z2,z3,z5,z6]),(0,[z41,z125,z0,z1,z2,z3,z5]),(0,[z126,z26,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z127,z6]),(0,[z0,z1,z2,z128,z3,z5,z6]),(0,[z0,z129,z1,z2,z3,z5,z6]),(0,[z0,z49,z2,z3,z130,z5,z6]),(0,[z0,z101,z1,z2,z5,z131,z6]),(0,[z0,z1,z2,z3,z5,z132,z6]),(0,[z0,z1,z2,z65,z5,z74,z6])]],
   [[(0,[z26,z0,z1,z2,z58,z3,z5]),(0,[z0,z1,z133,z2,z3,z5,z6]),(0,[z41,z0,z1,z134,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z135,z6]),(0,[z41,z0,z1,z2,z65,z3,z5]),(0,[z26,z0,z1,z136,z2,z3,z5])],[(1,[z0,z1,z2,z85,z3,z5]),(0,[z41,z0,z1,z2,z3,z97,z5]),(0,[z0,z1,z137,z2,z3,z5,z6])],[(0,[z0,z1,z2,z138,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z139]),(0,[z0,z1,z2,z3,z5,z140,z6]),(0,[z0,z1,z2,z3,z5,z141,z6]),(0,[z0,z142,z1,z2,z3,z5,z6]),(0,[z0,z143,z1,z2,z3,z5,z6]),(0,[z0,z144,z1,z2,z3,z5,z145])],[(0,[z26,z0,z1,z2,z73,z3,z5]),(0,[z146,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z136,z2,z3,z15,z6]),(1,[z0,z2,z3,z5,z6,z147]),(0,[z0,z148,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z149,z6]),(0,[z0,z1,z2,z3,z5,z6,z150])],[(0,[z0,z1,z116,z2,z3,z5,z6]),(0,[z0,z8,z1,z116,z2,z3,z5]),(0,[z0,z1,z151,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z130,z5])],[(0,[z41,z0,z1,z2,z3,z5,z80]),(0,[z0,z1,z2,z3,z5,z152,z6])],[(0,[z0,z153,z1,z116,z3,z5,z6]),(0,[z0,z1,z2,z3,z154,z5,z6]),(0,[z26,z0,z111,z1,z2,z3,z5]),(0,[z0,z49,z2,z3,z5,z155,z6]),(0,[z0,z1,z2,z3,z5,z156,z6]),(0,[z0,z1,z2,z3,z5,z157,z6]),(0,[z0,z1,z68,z2,z73,z3,z6])],[(0,[z158,z0,z1,z2,z3,z5,z6]),(1,[z0,z12,z2,z159,z5,z6]),(0,[z160,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z161,z5,z6])]],
   [[(0,[z20,z0,z162,z2,z3,z5,z6]),(0,[z0,z1,z2,z163,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z164,z6]),(0,[z26,z11,z0,z1,z2,z3,z5]),(0,[z165,z26,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z166]),(0,[z0,z1,z2,z3,z5,z6,z167]),(0,[z0,z1,z2,z168,z3,z5,z6]),(0,[z0,z1,z2,z169,z3,z5,z6]),(0,[z0,z1,z2,z3,z170,z5,z6])],[(0,[z0,z171,z1,z2,z3,z5,z6]),(0,[z0,z172,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z173]),(0,[z0,z1,z2,z3,z5,z174,z6])],[(0,[z0,z175,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z176,z6])],[(0,[z41,z0,z1,z116,z2,z3,z5]),(0,[z0,z1,z2,z177,z3,z5,z6]),(0,[z125,z1,z2,z3,z75,z5,z6]),(0,[z41,z26,z0,z1,z2,z3,z5]),(0,[z26,z0,z144,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z178,z5,z6]),(0,[z0,z179,z1,z2,z3,z5,z6]),(0,[z0,z180,z1,z2,z3,z181,z6]),(0,[z0,z1,z2,z182,z3,z5,z6])],[(0,[z183,z0,z1,z2,z3,z5,z6]),(0,[z0,z184,z1,z2,z3,z5,z6])],[(0,[z0,z1,z185,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z186,z6]),(0,[z0,z1,z2,z187,z3,z5,z6]),(0,[z0,z1,z2,z159,z3,z5,z6]),(0,[z0,z188,z1,z2,z130,z5,z6]),(0,[z0,z1,z2,z3,z189,z5,z6])],[(0,[z0,z184,z1,z116,z2,z3,z6]),(0,[z41,z0,z1,z2,z3,z190,z5]),(0,[z0,z1,z191,z2,z86,z3,z6]),(0,[z26,z0,z1,z2,z3,z5,z192]),(0,[z0,z193,z1,z2,z3,z5,z6])],[(0,[z41,z48,z0,z1,z2,z3,z5]),(0,[z0,z49,z111,z2,z3,z5,z6]),(0,[z0,z1,z2,z194,z3,z5,z6]),(0,[z0,z1,z195,z2,z3,z5,z6]),(0,[z0,z1,z79,z3,z5,z80,z6]),(0,[z0,z196,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z145,z6,z39])]],
   [[(0,[z62,z0,z197,z1,z2,z5,z6]),(0,[z0,z1,z2,z65,z3,z5,z145]),(1,[z1,z2,z3,z5,z6,z198])],[(0,[z0,z1,z134,z2,z3,z5,z6]),(1,[z0,z1,z2,z65,z5,z145])],[(0,[z11,z0,z101,z1,z2,z5,z6]),(0,[z0,z93,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z199,z3,z5,z6])],[(0,[z0,z200,z1,z2,z3,z5,z6]),(0,[z0,z201,z2,z58,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z202,z6])],[(0,[z20,z0,z1,z2,z3,z5,z6]),(0,[z62,z0,z1,z2,z190,z5,z6]),(0,[z62,z41,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z85,z3,z190,z5]),(0,[z0,z12,z2,z159,z3,z5,z6])],[(0,[z83,z0,z116,z2,z3,z5,z6]),(0,[z83,z1,z116,z2,z3,z5,z6]),(0,[z32,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z203,z2,z3,z5,z6]),(0,[z0,z49,z1,z3,z5,z80,z6]),(0,[z0,z12,z188,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z204,z6]),(0,[z0,z1,z136,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z205,z6]),(0,[z0,z1,z206,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z207,z6]),(0,[z0,z208,z1,z2,z3,z5,z6]),(0,[z26,z0,z50,z1,z2,z3,z5]),(0,[z0,z1,z103,z3,z97,z5,z6]),(0,[z0,z209,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z210,z6])],[(0,[z211,z0,z1,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z5,z212]),(0,[z41,z0,z1,z2,z3,z5,z74]),(0,[z0,z1,z2,z3,z5,z213,z6]),(0,[z0,z1,z2,z214,z3,z5,z6]),(1,[z0,z1,z2,z3,z170,z192])]],
   [[(0,[z0,z1,z2,z3,z5,z215,z6]),(0,[z26,z0,z101,z1,z2,z3,z5]),(0,[z0,z180,z2,z3,z97,z5,z6]),(0,[z0,z1,z28,z2,z3,z5,z29]),(0,[z0,z197,z1,z68,z2,z5,z6]),(0,[z0,z216,z1,z2,z3,z5,z6])],[(0,[z48,z0,z1,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z5,z94]),(0,[z0,z1,z2,z3,z5,z6,z217])],[(0,[z0,z1,z2,z3,z75,z5,z218]),(0,[z0,z1,z2,z3,z5,z6,z219])],[(0,[z41,z0,z1,z2,z3,z5,z29])],[(0,[z0,z1,z220,z2,z58,z5,z6]),(0,[z26,z0,z1,z2,z77,z3,z5]),(0,[z0,z188,z2,z3,z130,z5,z6]),(0,[z0,z1,z221,z2,z3,z5,z6]),(0,[z0,z222,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z106])],[(0,[z20,z0,z49,z2,z3,z5,z6]),(0,[z223,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z224,z6]),(0,[z0,z1,z2,z3,z5,z225,z6]),(0,[z0,z226,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z227]),(0,[z0,z2,z77,z228,z3,z5,z6]),(0,[z0,z1,z2,z89,z3,z5,z6]),(0,[z0,z1,z2,z3,z229,z5,z6]),(0,[z0,z121,z1,z2,z3,z6,z72])],[(0,[z0,z115,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z230,z6]),(0,[z0,z1,z84,z2,z3,z5,z231]),(0,[z62,z0,z1,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z5,z181]),(0,[z0,z49,z2,z3,z5,z181,z6])],[(0,[z0,z232,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z233,z6])]],
   [[],[(0,[z0,z1,z57,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z234]),(0,[z0,z235,z1,z2,z3,z5,z6]),(0,[z0,z1,z236,z2,z3,z5,z6]),(0,[z0,z1,z237,z2,z3,z5,z6]),(0,[z0,z1,z2,z238,z3,z5,z6]),(0,[z0,z1,z2,z3,z239,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z240]),(0,[z0,z1,z2,z3,z5,z149,z6]),(0,[z0,z1,z2,z3,z170,z192,z6])],[(0,[z26,z0,z241,z1,z2,z3,z5]),(0,[z0,z1,z242,z2,z3,z5,z6])],[(0,[z62,z1,z2,z3,z190,z5,z6]),(0,[z0,z1,z2,z86,z3,z27,z6]),(0,[z0,z1,z136,z3,z5,z15,z6]),(0,[z0,z1,z79,z2,z3,z5,z6])],[(1,[z243,z1,z58,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z244]),(0,[z0,z1,z2,z3,z245,z5,z6]),(0,[z246,z0,z1,z2,z3,z5,z6])],[(0,[z247,z0,z1,z2,z3,z5,z6]),(0,[z41,z243,z0,z1,z2,z3,z5]),(0,[z248,z41,z0,z1,z2,z3,z5]),(0,[z0,z1,z249,z2,z3,z5,z6])],[(0,[z126,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z250,z2,z3,z5,z6]),(0,[z41,z0,z121,z1,z2,z3,z5]),(0,[z0,z241,z1,z2,z3,z97,z6])],[(0,[z109,z1,z2,z3,z5,z135,z6]),(0,[z0,z1,z2,z3,z5,z6,z72]),(0,[z0,z1,z2,z3,z5,z251,z6])]],
   [[(0,[z26,z0,z1,z2,z3,z5,z135]),(0,[z0,z1,z2,z3,z5,z252,z6]),(0,[z0,z253,z1,z2,z3,z5,z6]),(1,[z0,z144,z1,z2,z5,z39])],[(0,[z0,z1,z2,z3,z254,z5,z6]),(0,[z255,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z256]),(0,[z125,z0,z1,z2,z3,z75,z6]),(0,[z41,z41,z0,z1,z2,z3,z5]),(0,[z0,z49,z1,z2,z3,z5,z6]),(0,[z0,z1,z257,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z258,z6]),(0,[z0,z1,z259,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z5,z260]),(0,[z0,z2,z3,z97,z5,z181,z6]),(0,[z0,z261,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z262,z6]),(0,[z0,z1,z2,z77,z3,z5,z6]),(0,[z0,z263,z2,z89,z3,z5,z6]),(0,[z0,z1,z2,z3,z264,z5,z6]),(0,[z0,z1,z2,z73,z3,z5,z6])],[(0,[z0,z265,z1,z2,z3,z5,z6]),(0,[z0,z266,z1,z2,z3,z5,z6]),(0,[z62,z0,z1,z2,z5,z74,z6]),(0,[z0,z1,z2,z3,z267,z5,z6]),(0,[z26,z0,z1,z2,z3,z130,z5]),(0,[z0,z268,z1,z2,z3,z5,z6])],[(0,[z41,z0,z1,z2,z194,z3,z5]),(0,[z0,z1,z2,z269,z3,z5,z6]),(0,[z26,z0,z1,z2,z3,z5,z155]),(1,[z0,z101,z1,z5,z131,z6]),(0,[z0,z144,z1,z2,z3,z149,z6]),(1,[z0,z1,z2,z122,z5,z6])],[(1,[z0,z153,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z270,z6])],[(0,[z0,z241,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z271,z5,z6]),(0,[z0,z272,z2,z3,z5,z155,z6]),(0,[z0,z1,z2,z273,z3,z5,z6]),(0,[z0,z1,z2,z5,z74,z6,z39])],[(0,[z248,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z274,z3,z5,z6]),(0,[z0,z12,z1,z2,z159,z5,z6]),(0,[z0,z275,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z276,z5,z6]),(0,[z0,z1,z2,z277,z3,z5,z6]),(0,[z1,z2,z86,z3,z5,z135,z6]),(0,[z0,z1,z2,z3,z5,z278,z6]),(0,[z0,z1,z28,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z279,z6]),(0,[z0,z280,z1,z2,z3,z5,z6]),(0,[z281,z26,z0,z1,z2,z3,z5]),(0,[z26,z0,z1,z2,z3,z5,z39]),(0,[z0,z1,z2,z3,z5,z282,z6])],[(0,[z0,z283,z1,z116,z2,z5,z6]),(0,[z284,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z218]),(0,[z26,z26,z0,z1,z2,z3,z5]),(0,[z26,z0,z1,z2,z3,z5,z285]),(0,[z0,z1,z286,z2,z3,z5,z6]),(0,[z0,z1,z287,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z288,z5,z6]),(0,[z41,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z289,z6]),(0,[z0,z1,z68,z2,z3,z5,z6])],[(0,[z83,z0,z21,z2,z3,z5,z6]),(0,[z0,z21,z1,z2,z3,z5,z207]),(0,[z41,z0,z1,z2,z3,z75,z5]),(0,[z0,z1,z2,z3,z5,z290,z6]),(0,[z0,z1,z291,z2,z3,z5,z6]),(0,[z38,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z122,z3,z5,z6]),(0,[z0,z121,z1,z2,z3,z170,z6])],[(0,[z0,z1,z2,z86,z3,z5,z6]),(0,[z0,z1,z2,z3,z292,z5,z6]),(0,[z109,z0,z180,z1,z2,z3,z6]),(0,[z41,z0,z272,z1,z2,z3,z5]),(0,[z26,z0,z1,z2,z159,z3,z5]),(0,[z0,z293,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z294,z6]),(0,[z0,z1,z2,z3,z5,z6,z295]),(0,[z0,z1,z2,z3,z5,z192,z6])],[(1,[z0,z296,z1,z2,z3,z5]),(0,[z62,z11,z1,z2,z3,z5,z6]),(0,[z41,z109,z0,z1,z2,z3,z5]),(0,[z0,z50,z1,z2,z3,z5,z155]),(0,[z0,z297,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z298,z5,z6]),(0,[z0,z1,z299,z2,z3,z5,z6]),(0,[z0,z1,z2,z300,z3,z5,z6]),(0,[z0,z1,z2,z73,z5,z74,z6])]],
   [[],[(0,[z0,z111,z1,z3,z5,z131,z6]),(0,[z0,z2,z3,z5,z155,z6,z301])],[(0,[z302,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z303,z6]),(0,[z0,z1,z2,z3,z192,z6,z72])],[(0,[z0,z1,z304,z2,z3,z5,z6]),(0,[z40,z0,z1,z2,z3,z5,z6]),(0,[z0,z305,z1,z2,z3,z5,z6]),(0,[z0,z1,z306,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z307]),(0,[z0,z1,z2,z3,z5,z145,z6])],[(1,[z0,z1,z306,z3,z5,z6]),(0,[z0,z1,z308,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z309])],[(0,[z0,z1,z2,z310,z3,z5,z6]),(0,[z311,z0,z1,z2,z3,z5,z6])],[(0,[z243,z0,z1,z84,z3,z5,z6]),(0,[z243,z0,z1,z58,z3,z5,z6]),(0,[z0,z1,z2,z312,z3,z5,z6]),(0,[z0,z1,z313,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z314]),(0,[z0,z1,z14,z2,z3,z5,z6]),(0,[z0,z1,z2,z315,z3,z5,z6])],[(1,[z0,z283,z1,z2,z5,z6]),(1,[z0,z316,z1,z2,z3,z6]),(0,[z317,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z26,z0,z1,z2,z3,z5,z94]),(0,[z41,z1,z2,z3,z75,z5,z6]),(0,[z41,z0,z197,z1,z2,z3,z5]),(0,[z41,z0,z1,z2,z3,z5,z301]),(0,[z0,z162,z2,z194,z3,z5,z6]),(0,[z0,z2,z159,z3,z130,z5,z6]),(0,[z0,z1,z2,z3,z5,z318,z6]),(0,[z0,z1,z68,z2,z5,z74,z6])],[(0,[z20,z83,z1,z2,z3,z5,z6]),(1,[z0,z241,z2,z3,z181,z6])],[(0,[z319,z41,z0,z1,z2,z3,z5]),(0,[z320,z26,z0,z1,z2,z3,z5]),(0,[z26,z0,z1,z2,z3,z5,z29]),(0,[z321,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z322,z2,z3,z5,z6])],[(0,[z0,z1,z2,z323,z3,z5,z6]),(0,[z11,z0,z1,z63,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z324])],[(0,[z0,z1,z2,z3,z5,z325,z6]),(0,[z0,z197,z1,z2,z5,z6,z39])],[(0,[z41,z0,z49,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z155,z6]),(0,[z0,z1,z28,z2,z3,z5,z80]),(0,[z0,z197,z1,z2,z3,z74,z6])],[(0,[z0,z1,z326,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z327,z6]),(0,[z20,z21,z1,z2,z3,z5,z6]),(0,[z0,z60,z2,z58,z3,z5,z6]),(0,[z0,z1,z328,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z329]),(0,[z0,z188,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z330,z6]),(0,[z0,z331,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z332]),(0,[z0,z1,z333,z2,z3,z5,z6]),(1,[z0,z1,z2,z5,z76,z6]),(0,[z26,z0,z1,z79,z2,z3,z5])]],
   [[(0,[z0,z334,z1,z2,z3,z5,z6])],[(0,[z335,z0,z1,z2,z3,z5,z6]),(0,[z0,z336,z1,z2,z3,z5,z6]),(0,[z26,z0,z1,z63,z2,z3,z5]),(1,[z0,z1,z34,z3,z5,z6])],[(0,[z243,z0,z49,z1,z3,z5,z6]),(0,[z0,z1,z337,z2,z3,z5,z6]),(0,[z0,z338,z1,z2,z3,z5,z6])],[(0,[z339,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z7,z2,z58,z3,z5]),(0,[z340,z0,z1,z2,z3,z5,z6]),(1,[z62,z41,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z341])],[(0,[z319,z0,z1,z2,z3,z5,z6]),(0,[z243,z1,z2,z58,z3,z5,z6]),(0,[z243,z26,z0,z1,z2,z3,z5]),(0,[z0,z342,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z80,z6,z29]),(0,[z343,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z344,z2,z3,z5,z6])],[(0,[z345,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z87]),(0,[z0,z1,z2,z3,z5,z6,z346])],[(0,[z0,z1,z2,z3,z5,z347,z6]),(0,[z348,z0,z1,z2,z3,z5,z6]),(0,[z41,z1,z2,z3,z5,z6,z260]),(0,[z0,z1,z349,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z350])]],
   [[(0,[z351,z0,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z75,z5,z135,z6]),(0,[z0,z352,z1,z2,z3,z5,z6])],[(0,[z83,z26,z0,z1,z2,z3,z5]),(0,[z41,z0,z353,z1,z2,z3,z5]),(0,[z41,z0,z1,z2,z3,z5,z145]),(0,[z0,z1,z2,z3,z5,z354,z6]),(0,[z0,z1,z2,z3,z355,z5,z6]),(0,[z0,z272,z1,z2,z3,z5,z6]),(0,[z0,z356,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z357]),(0,[z0,z358,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z359,z3,z5,z6]),(0,[z0,z360,z1,z2,z3,z5,z6])],[(0,[z361,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z362]),(0,[z0,z101,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z147,z29]),(0,[z363,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z192,z145])],[(0,[z0,z1,z364,z2,z58,z3,z6]),(1,[z0,z365,z1,z2,z3,z5]),(0,[z0,z366,z1,z2,z3,z5,z6])],[(0,[z21,z1,z116,z2,z3,z5,z6]),(0,[z0,z1,z2,z367,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z207]),(1,[z0,z70,z1,z2,z5,z6]),(0,[z62,z0,z12,z1,z2,z5,z6]),(1,[z41,z1,z2,z3,z5,z260])],[(1,[z0,z1,z136,z3,z15,z6]),(0,[z0,z1,z2,z3,z5,z6,z368]),(0,[z369,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z370])],[(0,[z0,z1,z2,z3,z5,z231,z6]),(0,[z0,z1,z371,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z332,z6]),(0,[z0,z1,z2,z3,z372,z5,z6]),(0,[z0,z1,z2,z373,z3,z5,z6]),(0,[z0,z50,z162,z2,z3,z5,z6]),(1,[z0,z1,z63,z77,z5,z6]),(0,[z0,z374,z1,z2,z3,z5,z6])],[(0,[z375,z0,z1,z2,z3,z5,z6]),(0,[z281,z0,z1,z2,z3,z5,z6]),(0,[z0,z49,z180,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z376,z5,z6])],[(0,[z0,z1,z377,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z378,z6])],[(0,[z0,z1,z2,z379,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z380,z6]),(1,[z41,z109,z1,z2,z3,z5]),(0,[z0,z1,z162,z2,z3,z5,z6]),(0,[z381,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z382,z2,z3,z5,z6])],[(0,[z0,z1,z2,z383,z3,z5,z6]),(1,[z0,z49,z194,z3,z5,z6]),(0,[z0,z384,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z181,z6]),(0,[z0,z385,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z386,z3,z5,z6]),(0,[z0,z1,z387,z2,z3,z5,z6]),(0,[z0,z197,z1,z68,z2,z3,z6]),(0,[z388,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z389])],[(1,[z125,z1,z2,z3,z75,z6]),(0,[z0,z241,z180,z2,z3,z5,z6]),(0,[z0,z272,z1,z2,z3,z5,z301]),(0,[z0,z1,z2,z390,z3,z5,z6])],[(1,[z41,z1,z2,z3,z75,z5]),(0,[z0,z1,z306,z3,z5,z6,z301]),(0,[z0,z1,z14,z89,z3,z5,z6]),(0,[z0,z2,z89,z391,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z318])]],
   [[(0,[z0,z1,z392,z2,z3,z5,z6]),(0,[z26,z0,z1,z84,z2,z3,z5]),(1,[z0,z280,z1,z2,z5,z6]),(1,[z0,z1,z2,z3,z5,z218]),(0,[z0,z1,z393,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z394,z5,z94]),(0,[z125,z0,z180,z1,z2,z3,z6]),(0,[z0,z1,z395,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z396,z5,z6]),(1,[z0,z1,z3,z5,z225,z6])],[(0,[z0,z1,z133,z2,z58,z3,z5]),(0,[z0,z1,z2,z3,z5,z397,z6]),(0,[z0,z12,z162,z2,z3,z5,z6])],[(0,[z0,z50,z1,z2,z3,z5,z6]),(0,[z0,z1,z63,z77,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z39])],[(0,[z11,z0,z1,z2,z190,z5,z6]),(0,[z0,z398,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z399,z6]),(0,[z0,z1,z2,z3,z5,z131,z6]),(0,[z400,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z401]),(0,[z0,z1,z2,z3,z402,z5,z6]),(1,[z0,z1,z364,z2,z3,z6]),(1,[z109,z1,z2,z3,z94,z6]),(0,[z26,z0,z1,z2,z3,z5,z301]),(0,[z0,z1,z2,z3,z5,z403,z6])]],
   [[(0,[z1,z2,z3,z75,z5,z94,z6])],[(0,[z41,z0,z1,z2,z3,z5,z131]),(0,[z0,z1,z2,z3,z5,z404,z6]),(1,[z0,z180,z2,z3,z97,z6]),(0,[z0,z1,z405,z2,z3,z5,z6]),(0,[z0,z121,z1,z2,z3,z5,z72])],[(0,[z0,z153,z1,z2,z3,z5,z6]),(0,[z320,z0,z1,z2,z3,z5,z6]),(0,[z406,z26,z0,z1,z2,z3,z5]),(0,[z26,z0,z1,z2,z65,z3,z5]),(0,[z0,z1,z2,z3,z407,z5,z6]),(0,[z0,z49,z1,z162,z3,z5,z6]),(0,[z0,z408,z1,z2,z3,z5,z6]),(0,[z0,z1,z409,z2,z3,z5,z6])],[(1,[z0,z184,z1,z2,z3,z6]),(0,[z125,z109,z1,z2,z3,z5,z6]),(0,[z26,z0,z1,z2,z3,z97,z5]),(1,[z0,z188,z2,z130,z5,z6]),(0,[z0,z1,z2,z410,z3,z5,z6]),(0,[z0,z1,z2,z411,z3,z5,z6])],[(0,[z0,z1,z2,z412,z3,z5,z6]),(0,[z41,z0,z180,z1,z2,z3,z5]),(0,[z26,z0,z49,z1,z2,z3,z5]),(0,[z0,z1,z2,z413,z3,z5,z6]),(0,[z0,z1,z2,z414,z3,z5,z6])],[(0,[z83,z0,z162,z2,z3,z5,z6]),(0,[z20,z0,z116,z2,z3,z5,z6]),(0,[z0,z1,z84,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z190,z5,z6]),(0,[z41,z0,z1,z162,z2,z3,z5]),(0,[z0,z1,z2,z228,z3,z5,z6])],[(1,[z0,z115,z1,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z170,z5]),(0,[z26,z0,z1,z415,z2,z3,z5]),(0,[z0,z1,z2,z416,z3,z5,z6]),(1,[z0,z1,z2,z3,z161,z6])],[(0,[z11,z0,z1,z2,z3,z5,z6]),(0,[z62,z0,z188,z1,z2,z5,z6]),(0,[z125,z0,z1,z14,z2,z3,z6]),(0,[z26,z0,z1,z2,z3,z5,z80]),(0,[z0,z1,z2,z417,z3,z5,z6]),(0,[z0,z241,z1,z2,z3,z181,z6]),(0,[z0,z1,z2,z3,z5,z418,z6]),(0,[z0,z419,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z420,z6]),(1,[z1,z2,z3,z5,z6,z106])]],
   [[(0,[z0,z1,z2,z3,z5,z421,z6]),(0,[z0,z1,z422,z2,z3,z5,z6]),(0,[z0,z1,z2,z423,z3,z5,z6])],[(0,[z0,z50,z1,z2,z3,z5,z301]),(0,[z0,z1,z2,z3,z5,z424,z6]),(0,[z0,z1,z425,z2,z3,z5,z6])],[(0,[z0,z1,z426,z2,z3,z5,z6]),(0,[z0,z280,z1,z2,z75,z5,z6]),(0,[z0,z353,z1,z2,z3,z5,z6]),(0,[z0,z427,z1,z2,z3,z5,z6])],[(0,[z62,z1,z2,z3,z5,z135,z6]),(0,[z0,z1,z2,z428,z3,z5,z6]),(0,[z165,z0,z1,z2,z3,z5,z6]),(0,[z0,z49,z1,z28,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z429,z6]),(0,[z0,z1,z2,z65,z5,z145,z6])],[(0,[z0,z1,z2,z3,z5,z6,z430]),(0,[z243,z0,z1,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z86,z3,z5])],[(0,[z26,z0,z1,z116,z2,z3,z5]),(0,[z0,z283,z1,z2,z3,z5,z6]),(0,[z41,z26,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z431,z6]),(1,[z0,z1,z3,z5,z278,z6]),(0,[z0,z1,z2,z3,z5,z6,z29])],[(0,[z41,z0,z1,z28,z2,z3,z5]),(0,[z0,z162,z2,z3,z5,z155,z6]),(1,[z0,z2,z391,z3,z5,z6]),(0,[z432,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z120,z5,z6])],[(0,[z0,z296,z1,z116,z2,z3,z5]),(0,[z0,z1,z2,z3,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z433,z6]),(0,[z0,z49,z1,z14,z3,z5,z6]),(0,[z434,z0,z1,z2,z3,z5,z6]),(0,[z0,z435,z1,z2,z3,z5,z6])]],
   [[(0,[z26,z0,z1,z2,z3,z190,z5]),(0,[z0,z1,z2,z3,z5,z212,z6]),(0,[z0,z111,z1,z3,z5,z80,z6]),(0,[z0,z1,z2,z436,z3,z5,z6]),(0,[z0,z1,z2,z3,z437,z5,z6]),(0,[z438,z0,z1,z2,z3,z5,z6]),(0,[z0,z144,z1,z2,z3,z5,z39]),(0,[z0,z1,z2,z439,z3,z5,z6])],[(0,[z26,z0,z1,z2,z440,z3,z5]),(0,[z0,z1,z2,z3,z5,z285,z6]),(0,[z0,z1,z441,z2,z3,z5,z6]),(0,[z0,z12,z1,z2,z130,z5,z6]),(0,[z0,z1,z2,z3,z5,z442,z6]),(0,[z0,z1,z2,z3,z5,z443,z6])],[(0,[z0,z444,z1,z2,z3,z5,z6]),(0,[z445,z0,z1,z2,z3,z5,z6]),(0,[z446,z41,z0,z1,z2,z3,z5]),(0,[z41,z0,z1,z14,z2,z3,z5]),(0,[z0,z49,z1,z3,z5,z15,z6]),(0,[z0,z1,z2,z3,z5,z6,z447]),(0,[z0,z448,z1,z2,z3,z5,z6]),(0,[z0,z1,z449,z2,z3,z5,z6])],[(0,[z0,z450,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z394,z5,z6]),(0,[z0,z1,z451,z2,z3,z5,z6]),(0,[z0,z180,z162,z2,z3,z5,z6]),(0,[z0,z1,z452,z2,z3,z5,z6])],[(0,[z0,z316,z1,z2,z3,z5,z6]),(0,[z11,z0,z1,z2,z5,z74,z6]),(0,[z0,z1,z2,z3,z5,z6,z453])],[(0,[z0,z1,z2,z3,z5,z6,z454]),(0,[z0,z1,z2,z3,z455,z5,z6]),(0,[z456,z0,z1,z2,z3,z5,z6]),(0,[z109,z0,z1,z2,z3,z74,z6]),(0,[z0,z1,z457,z2,z3,z5,z6]),(0,[z0,z1,z458,z2,z3,z5,z6])],[(0,[z0,z201,z1,z2,z3,z5,z6]),(1,[z62,z1,z2,z190,z5,z6]),(0,[z62,z41,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z86,z3,z5,z332]),(0,[z0,z1,z2,z3,z5,z459,z6]),(0,[z0,z1,z2,z460,z3,z5,z6])],[(0,[z0,z70,z1,z2,z58,z5,z6]),(1,[z0,z1,z191,z2,z3,z6]),(0,[z0,z49,z1,z194,z3,z5,z6]),(0,[z0,z461,z1,z2,z3,z5,z6]),(0,[z0,z462,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z463,z6])]],
   [[(0,[z0,z1,z2,z464,z3,z5,z6]),(0,[z0,z111,z162,z2,z3,z5,z6]),(0,[z0,z1,z465,z2,z3,z5,z6])],[(0,[z109,z0,z241,z1,z2,z3,z6]),(0,[z26,z0,z1,z2,z3,z5,z74]),(0,[z0,z1,z2,z3,z130,z5,z6]),(1,[z0,z1,z79,z3,z5,z80]),(0,[z0,z466,z1,z2,z3,z5,z6]),(0,[z0,z1,z68,z2,z3,z6,z72]),(0,[z123,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z467,z2,z3,z5,z6]),(0,[z31,z26,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z468,z6])],[(0,[z0,z1,z2,z58,z3,z5,z6]),(1,[z38,z1,z2,z3,z5,z6]),(0,[z0,z121,z1,z2,z3,z5,z192])],[(0,[z0,z1,z364,z2,z3,z5,z6]),(0,[z0,z1,z2,z469,z3,z5,z6]),(0,[z446,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z34,z159,z3,z5,z6]),(0,[z470,z0,z1,z2,z3,z5,z6]),(1,[z0,z253,z2,z3,z5,z6]),(0,[z0,z1,z2,z471,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z370]),(0,[z0,z1,z2,z3,z5,z74,z6]),(0,[z0,z1,z2,z3,z5,z472,z6])],[(0,[z41,z0,z12,z1,z2,z3,z5]),(0,[z473,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z474,z3,z5,z6]),(0,[z109,z0,z1,z14,z2,z3,z6]),(0,[z0,z475,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z65,z3,z5,z39])],[(0,[z0,z1,z2,z3,z5,z476,z6]),(0,[z62,z0,z1,z2,z86,z5,z6]),(0,[z0,z1,z477,z2,z3,z5,z6]),(0,[z478,z41,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z479,z6]),(0,[z480,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z6,z481]),(0,[z0,z1,z2,z3,z5,z482,z6]),(0,[z26,z0,z1,z2,z3,z5,z181]),(0,[z0,z1,z2,z3,z5,z483,z6])],[(0,[z48,z0,z111,z1,z3,z5,z6]),(0,[z0,z1,z484,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z5,z15]),(0,[z0,z485,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z486])],[(0,[z0,z21,z1,z2,z3,z5,z454]),(0,[z0,z487,z1,z2,z3,z5,z6]),(0,[z0,z111,z1,z162,z3,z5,z6]),(0,[z0,z488,z1,z2,z3,z5,z6]),(0,[z0,z1,z489,z2,z3,z5,z6])],[(0,[z0,z1,z2,z490,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z491,z6]),(0,[z0,z1,z2,z492,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z493,z6]),(0,[z0,z1,z2,z73,z3,z5,z318])],[(0,[z20,z0,z21,z2,z3,z5,z6]),(1,[z0,z1,z220,z2,z5,z6]),(0,[z0,z111,z1,z2,z3,z5,z6]),(0,[z0,z1,z159,z3,z5,z225,z6]),(0,[z494,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z495,z3,z5,z6]),(0,[z0,z1,z2,z3,z496,z5,z6]),(0,[z0,z1,z2,z497,z3,z5,z6])],[(0,[z0,z49,z2,z194,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z498])],[(0,[z0,z162,z2,z3,z5,z181,z6]),(0,[z0,z1,z499,z2,z3,z5,z6])],[(0,[z0,z1,z2,z500,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z501]),(0,[z0,z502,z2,z3,z5,z6,z29]),(0,[z0,z197,z1,z2,z65,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z503,z6]),(0,[z0,z1,z84,z2,z3,z5,z234]),(0,[z0,z504,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z75,z5,z399]),(0,[z26,z0,z121,z1,z2,z3,z5]),(0,[z0,z1,z505,z2,z3,z5,z6])],[(0,[z0,z1,z220,z2,z3,z5,z6]),(0,[z0,z1,z2,z506,z3,z5,z6])],[(0,[z0,z1,z507,z2,z3,z5,z6]),(0,[z508,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z509,z6]),(0,[z0,z1,z2,z3,z5,z145,z72])],[(0,[z125,z26,z0,z1,z2,z3,z5]),(0,[z26,z0,z180,z1,z2,z3,z5]),(0,[z0,z111,z1,z28,z3,z5,z6]),(0,[z510,z0,z1,z2,z3,z5,z6])],[(0,[z26,z0,z1,z2,z3,z5,z260])],[(0,[z0,z1,z2,z3,z5,z6,z511]),(0,[z0,z1,z2,z512,z3,z5,z6]),(0,[z109,z0,z1,z68,z2,z3,z6]),(0,[z41,z0,z1,z2,z3,z513,z5]),(0,[z26,z0,z1,z2,z3,z170,z5]),(0,[z0,z1,z514,z2,z3,z5,z6]),(0,[z515,z0,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z394,z5]),(0,[z0,z1,z2,z3,z5,z516,z6]),(0,[z26,z0,z1,z2,z194,z3,z5]),(0,[z0,z50,z2,z3,z5,z6,z301]),(0,[z0,z1,z517,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z518,z5,z6]),(0,[z41,z0,z1,z2,z274,z3,z5]),(0,[z0,z144,z1,z2,z3,z161,z6])]],
   [[(0,[z519,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z68,z2,z3,z170,z6])],[(0,[z0,z520,z1,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z73,z3,z5]),(0,[z0,z1,z521,z2,z3,z5,z6])],[(0,[z0,z111,z1,z3,z5,z15,z6]),(0,[z0,z522,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z301]),(0,[z0,z1,z63,z2,z77,z5,z6]),(0,[z0,z197,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z523,z6]),(0,[z0,z1,z2,z3,z5,z6,z524])],[(1,[z0,z201,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z525,z5,z6]),(0,[z0,z1,z2,z3,z5,z526,z6])],[(0,[z41,z0,z1,z451,z2,z3,z5]),(0,[z26,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z527,z2,z3,z5,z6])],[(0,[z26,z0,z1,z2,z3,z75,z5]),(0,[z0,z1,z415,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z528,z6]),(0,[z529,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z28,z79,z3,z5,z6])],[(0,[z0,z296,z1,z2,z3,z5,z6]),(0,[z0,z1,z60,z2,z3,z5,z6]),(0,[z0,z1,z2,z530,z3,z5,z6]),(1,[z41,z1,z2,z86,z3,z5]),(0,[z41,z0,z188,z1,z2,z3,z5]),(0,[z26,z0,z272,z1,z2,z3,z5]),(0,[z0,z111,z1,z194,z3,z5,z6]),(0,[z0,z531,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z532,z6]),(0,[z0,z1,z2,z3,z5,z533,z6]),(0,[z0,z1,z63,z2,z5,z131,z6]),(0,[z534,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z41,z109,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z535,z5,z6]),(0,[z0,z50,z272,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z536,z6])],[(0,[z537,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z538])],[(0,[z0,z1,z2,z3,z5,z539,z6]),(0,[z109,z0,z1,z136,z2,z3,z6]),(0,[z0,z1,z2,z3,z170,z5,z72])],[(0,[z540,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z541]),(0,[z0,z1,z191,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z542,z5,z6]),(0,[z0,z1,z543,z2,z3,z5,z6]),(0,[z11,z0,z197,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z544]),(0,[z0,z1,z2,z3,z545,z5,z6]),(0,[z0,z1,z2,z546,z3,z5,z6])],[(0,[z0,z1,z2,z547,z3,z5,z6]),(0,[z0,z1,z2,z3,z548,z5,z6]),(0,[z0,z1,z2,z3,z5,z80,z6]),(0,[z0,z1,z2,z3,z5,z39,z72])],[(0,[z0,z549,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z119,z6,z301])],[(0,[z0,z1,z2,z3,z5,z6,z550]),(0,[z0,z1,z2,z551,z3,z5,z6]),(0,[z0,z253,z2,z77,z3,z5,z6]),(0,[z552,z0,z1,z2,z3,z5,z6]),(0,[z0,z553,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z14,z136,z3,z5,z6]),(0,[z0,z1,z554,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z555,z5,z6]),(0,[z125,z0,z1,z2,z3,z74,z6])],[(0,[z0,z1,z2,z556,z3,z5,z6]),(0,[z109,z26,z0,z1,z2,z3,z5]),(0,[z26,z0,z197,z1,z2,z3,z5]),(0,[z0,z1,z557,z2,z3,z5,z6]),(0,[z558,z0,z1,z2,z3,z5,z6])],[(0,[z0,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z454]),(0,[z0,z1,z559,z2,z3,z5,z6]),(0,[z0,z1,z51,z2,z3,z5,z6]),(0,[z0,z1,z560,z2,z3,z5,z6]),(0,[z0,z1,z14,z2,z89,z3,z6]),(0,[z0,z1,z2,z3,z5,z6,z561]),(0,[z0,z562,z1,z2,z3,z5,z6])],[(0,[z563,z0,z1,z2,z3,z5,z6]),(0,[z26,z0,z12,z1,z2,z3,z5]),(0,[z0,z564,z1,z2,z3,z5,z6]),(0,[z0,z1,z565,z2,z3,z5,z6]),(0,[z0,z566,z1,z2,z3,z5,z6])],[(0,[z567,z0,z1,z2,z3,z5,z6]),(0,[z125,z0,z241,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z568,z5,z6]),(0,[z0,z1,z569,z2,z3,z5,z6]),(0,[z0,z1,z3,z97,z5,z278,z6])],[(0,[z570,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z571,z3,z5,z6]),(0,[z41,z0,z101,z1,z2,z3,z5]),(0,[z0,z1,z572,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z573]),(1,[z123,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z231]),(0,[z26,z1,z2,z3,z5,z135,z6])]],
   [[(0,[z0,z574,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z234]),(0,[z26,z0,z1,z2,z3,z5,z15]),(0,[z0,z1,z2,z3,z5,z6,z147]),(0,[z0,z1,z2,z73,z3,z5,z370]),(0,[z0,z1,z575,z2,z3,z5,z6])],[(0,[z0,z576,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z577,z6]),(0,[z0,z162,z2,z3,z130,z5,z6]),(0,[z0,z12,z1,z2,z3,z5,z6]),(0,[z0,z578,z1,z2,z3,z5,z6])],[(0,[z41,z0,z1,z2,z269,z3,z5]),(0,[z0,z579,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z580]),(0,[z0,z1,z2,z3,z170,z74,z6]),(0,[z581,z0,z1,z2,z3,z5,z6])],[(0,[z41,z0,z21,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z582,z6])],[(0,[z0,z49,z12,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z583]),(1,[z0,z121,z1,z2,z3,z72])],[(0,[z0,z584,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z585,z3,z5,z6])],[(1,[z0,z1,z133,z2,z3,z5]),(0,[z125,z0,z1,z2,z3,z94,z6]),(0,[z0,z586,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z587]),(0,[z0,z1,z2,z3,z5,z588,z6]),(0,[z0,z1,z2,z3,z5,z6,z589])]],
   [[(0,[z0,z1,z2,z3,z75,z5,z6]),(0,[z0,z1,z2,z3,z590,z5,z6]),(0,[z41,z0,z241,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z119,z6]),(0,[z0,z1,z2,z3,z5,z6,z591]),(0,[z0,z263,z1,z2,z3,z5,z6])],[(0,[z592,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z89,z3,z5]),(0,[z0,z593,z1,z2,z3,z5,z6]),(0,[z0,z1,z594,z2,z3,z5,z6])],[(0,[z243,z48,z1,z2,z3,z5,z6]),(0,[z0,z365,z1,z2,z3,z190,z5]),(0,[z0,z1,z2,z3,z513,z5,z6]),(0,[z247,z26,z0,z1,z2,z3,z5]),(0,[z0,z1,z595,z2,z3,z5,z6]),(0,[z596,z0,z1,z2,z3,z5,z6])],[(0,[z26,z0,z1,z2,z3,z5,z145]),(0,[z0,z1,z2,z3,z5,z597,z6]),(0,[z0,z1,z2,z598,z3,z5,z6])],[(0,[z83,z0,z1,z2,z3,z5,z6]),(0,[z0,z599,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z600,z5,z6]),(1,[z0,z502,z2,z3,z5,z6]),(0,[z0,z1,z2,z601,z3,z5,z6]),(0,[z0,z1,z2,z3,z170,z5,z192])],[(0,[z41,z1,z2,z86,z3,z5,z6]),(0,[z0,z1,z2,z602,z3,z5,z6]),(0,[z0,z101,z1,z3,z5,z131,z6]),(0,[z0,z603,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z198])],[(0,[z1,z84,z2,z58,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z298,z5]),(0,[z41,z0,z1,z2,z3,z5,z135]),(1,[z0,z50,z2,z3,z5,z301])],[(0,[z0,z1,z2,z604,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z87]),(0,[z183,z41,z0,z1,z2,z3,z5]),(0,[z0,z1,z605,z2,z3,z5,z6]),(0,[z0,z1,z606,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z607])]],
   [[(0,[z11,z0,z188,z1,z2,z5,z6]),(1,[z0,z93,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z76,z6]),(1,[z0,z2,z228,z3,z5,z6])],[(0,[z0,z316,z1,z116,z2,z3,z6]),(0,[z62,z0,z101,z1,z2,z5,z6]),(0,[z125,z0,z1,z68,z2,z3,z6])],[(0,[z41,z0,z1,z2,z3,z5,z155]),(0,[z0,z1,z2,z608,z3,z5,z6]),(0,[z0,z180,z1,z2,z3,z97,z6])],[(0,[z0,z1,z2,z3,z5,z609,z6]),(0,[z1,z2,z3,z5,z135,z6,z260]),(0,[z0,z1,z2,z440,z3,z5,z6]),(0,[z0,z188,z1,z2,z159,z5,z6]),(0,[z0,z101,z1,z63,z3,z5,z6]),(0,[z0,z1,z610,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z198,z72])],[(0,[z0,z1,z2,z3,z611,z5,z6]),(0,[z612,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z613,z5,z6]),(0,[z83,z0,z49,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z614]),(0,[z26,z0,z1,z2,z3,z568,z5]),(0,[z0,z1,z2,z615,z3,z5,z6]),(0,[z0,z1,z136,z2,z89,z3,z6]),(0,[z0,z502,z1,z2,z3,z5,z6])],[(0,[z0,z1,z616,z2,z3,z5,z6]),(0,[z0,z1,z2,z617,z3,z5,z6]),(0,[z0,z618,z1,z2,z3,z5,z6]),(0,[z26,z0,z208,z1,z2,z3,z5]),(0,[z26,z0,z188,z1,z2,z3,z5]),(0,[z0,z1,z2,z619,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z620,z6]),(0,[z0,z1,z2,z3,z5,z6,z621]),(0,[z0,z1,z77,z3,z5,z131,z6]),(1,[z0,z263,z2,z3,z5,z6]),(1,[z0,z197,z1,z68,z2,z6])],[(1,[z83,z116,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z27,z6]),(0,[z41,z0,z1,z2,z3,z5,z39]),(0,[z0,z1,z2,z3,z5,z6,z260]),(0,[z0,z1,z2,z3,z622,z5,z6]),(0,[z0,z1,z2,z3,z5,z15,z6])]],
   [[(0,[z0,z1,z2,z623,z3,z5,z6]),(0,[z0,z1,z79,z2,z3,z5,z29])],[(0,[z0,z624,z1,z2,z3,z5,z6]),(0,[z625,z0,z1,z2,z3,z5,z6]),(0,[z41,z0,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z626,z3,z5,z6]),(0,[z627,z0,z1,z2,z3,z5,z6]),(1,[z0,z272,z2,z3,z5,z155]),(0,[z0,z1,z2,z3,z5,z192,z39]),(0,[z0,z628,z1,z2,z3,z5,z6])],[(0,[z0,z629,z1,z2,z3,z5,z6]),(0,[z0,z630,z1,z2,z3,z5,z6]),(0,[z0,z180,z1,z2,z3,z5,z6])],[(1,[z48,z1,z84,z3,z5,z6]),(0,[z41,z0,z1,z2,z159,z3,z5]),(1,[z26,z1,z2,z3,z5,z135]),(0,[z0,z1,z2,z631,z3,z5,z6]),(0,[z0,z1,z2,z3,z632,z5,z6]),(0,[z0,z633,z1,z2,z3,z5,z6]),(0,[z0,z634,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z635,z3,z5,z6])],[(0,[z0,z636,z1,z2,z3,z5,z6]),(0,[z41,z0,z1,z68,z2,z3,z5]),(0,[z0,z1,z2,z637,z3,z5,z6]),(0,[z0,z638,z1,z2,z3,z5,z6])],[(0,[z0,z639,z1,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z5,z72]),(0,[z0,z1,z2,z640,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z641])],[(0,[z109,z0,z1,z2,z3,z94,z6]),(0,[z125,z0,z1,z136,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z642,z6]),(0,[z0,z121,z1,z2,z120,z5,z6])],[(0,[z26,z0,z1,z2,z3,z643,z5]),(0,[z0,z121,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z200,z1,z116,z2,z5,z6]),(0,[z223,z41,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z6]),(0,[z0,z644,z1,z2,z3,z5,z6]),(0,[z0,z645,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z646,z6]),(0,[z0,z647,z1,z2,z3,z5,z6]),(0,[z0,z144,z1,z2,z5,z6,z39])],[(0,[z109,z0,z1,z2,z3,z5,z6])],[(0,[z26,z0,z1,z2,z3,z5,z131]),(0,[z0,z1,z648,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z649,z5,z6])],[(0,[z478,z0,z1,z2,z3,z5,z6]),(0,[z650,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z651,z5,z6]),(0,[z0,z1,z652,z2,z3,z5,z6])],[(0,[z406,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z94,z6]),(0,[z0,z1,z2,z3,z5,z653,z6]),(0,[z0,z1,z654,z2,z3,z5,z6]),(0,[z0,z1,z655,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z656,z6]),(0,[z0,z1,z2,z73,z3,z74,z6])],[(1,[z0,z1,z2,z3,z5,z399]),(1,[z26,z0,z1,z2,z3,z5]),(0,[z0,z49,z1,z3,z5,z131,z6]),(0,[z0,z1,z103,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z657,z6]),(0,[z0,z1,z2,z3,z5,z6,z658]),(0,[z0,z1,z2,z3,z659,z5,z6])],[(0,[z0,z1,z2,z3,z5,z660,z6]),(0,[z0,z1,z2,z3,z5,z661,z6]),(0,[z26,z0,z1,z162,z2,z3,z5]),(0,[z0,z1,z2,z3,z643,z5,z6]),(0,[z0,z1,z2,z3,z662,z5,z6])]],
   [[(0,[z11,z0,z1,z2,z86,z5,z6]),(0,[z247,z41,z0,z1,z2,z3,z5]),(0,[z26,z0,z1,z2,z187,z3,z5]),(0,[z0,z663,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z664,z3,z5,z6])],[(0,[z41,z0,z1,z2,z58,z3,z5]),(0,[z0,z1,z2,z3,z5,z665,z6]),(0,[z0,z1,z2,z3,z5,z5,z6]),(0,[z41,z0,z1,z136,z2,z3,z5]),(0,[z0,z144,z1,z2,z65,z5,z6]),(0,[z0,z666,z1,z2,z3,z5,z6])],[(0,[z0,z1,z667,z2,z3,z5,z6]),(0,[z0,z111,z1,z14,z3,z5,z6]),(0,[z0,z1,z668,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z669,z6]),(0,[z0,z1,z2,z3,z5,z670,z6])],[(0,[z26,z0,z21,z1,z2,z3,z5]),(0,[z48,z1,z84,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z671,z6]),(0,[z0,z1,z2,z3,z5,z672,z6])],[(0,[z0,z673,z1,z2,z3,z5,z6]),(0,[z255,z41,z0,z1,z2,z3,z5]),(0,[z0,z49,z50,z2,z3,z5,z6]),(0,[z0,z49,z1,z63,z3,z5,z6]),(0,[z0,z674,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z675,z3,z5,z6]),(0,[z0,z1,z2,z3,z74,z6,z72])],[(0,[z0,z21,z1,z2,z3,z5,z6]),(1,[z0,z8,z1,z2,z3,z5]),(0,[z41,z0,z1,z79,z2,z3,z5]),(0,[z0,z676,z1,z2,z3,z5,z6]),(0,[z0,z677,z1,z2,z3,z5,z6]),(0,[z678,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z679,z2,z3,z5,z6]),(0,[z26,z0,z1,z2,z86,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z680]),(0,[z0,z1,z2,z3,z5,z681,z6])],[(0,[z0,z365,z1,z2,z3,z5,z6]),(0,[z0,z1,z682,z2,z3,z5,z6]),(0,[z41,z0,z111,z1,z2,z3,z5]),(0,[z41,z0,z1,z63,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z683]),(0,[z0,z1,z2,z684,z3,z5,z6]),(0,[z685,z0,z1,z2,z3,z5,z6]),(0,[z686,z0,z1,z2,z3,z5,z6]),(0,[z0,z687,z1,z2,z3,z5,z6])]],
   [[(0,[z688,z0,z1,z2,z3,z5,z6]),(0,[z1,z2,z86,z3,z190,z5,z6]),(0,[z26,z0,z1,z2,z89,z3,z5]),(0,[z26,z0,z1,z28,z2,z3,z5]),(0,[z689,z0,z1,z2,z3,z5,z6]),(0,[z0,z690,z1,z2,z3,z5,z6]),(0,[z691,z0,z1,z2,z3,z5,z6]),(0,[z0,z241,z2,z3,z5,z181,z6]),(0,[z0,z1,z2,z692,z3,z5,z6]),(0,[z0,z272,z1,z2,z3,z5,z155]),(0,[z0,z1,z2,z391,z3,z5,z6]),(0,[z0,z1,z2,z693,z3,z5,z6]),(0,[z0,z1,z694,z2,z3,z5,z6])],[(1,[z0,z200,z1,z2,z5,z6]),(0,[z41,z11,z0,z1,z2,z3,z5])],[(1,[z0,z111,z162,z3,z5,z6]),(0,[z0,z1,z695,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z696])],[(0,[z48,z0,z1,z58,z3,z5,z6]),(1,[z0,z1,z57,z2,z3,z6]),(0,[z48,z0,z1,z84,z3,z5,z6]),(0,[z697,z0,z1,z2,z3,z5,z6])],[(0,[z243,z0,z111,z1,z3,z5,z6]),(0,[z0,z1,z2,z698,z3,z5,z6]),(0,[z41,z0,z144,z1,z2,z3,z5]),(0,[z348,z26,z0,z1,z2,z3,z5]),(0,[z26,z0,z1,z14,z2,z3,z5]),(0,[z0,z1,z699,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z700,z6]),(0,[z0,z701,z1,z2,z3,z5,z6]),(0,[z0,z144,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z702])],[(0,[z703,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z704,z5,z6]),(0,[z0,z1,z705,z2,z3,z5,z6]),(0,[z0,z197,z1,z2,z73,z5,z6])],[(1,[z41,z26,z1,z2,z3,z5])],[(0,[z41,z0,z1,z2,z3,z5,z192]),(0,[z0,z1,z2,z706,z3,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z5,z707]),(0,[z0,z1,z2,z708,z5,z6]),(0,[z26,z0,z201,z2,z3,z5]),(0,[z0,z1,z709,z3,z5,z6]),(0,[z26,z0,z253,z2,z3,z5]),(0,[z0,z49,z3,z5,z429,z6])],[(0,[z0,z1,z2,z3,z5,z710]),(0,[z0,z201,z364,z2,z3,z6]),(0,[z0,z101,z1,z474,z5,z6]),(0,[z26,z1,z2,z3,z5,z711])],[(0,[z0,z2,z3,z712,z5,z6]),(0,[z0,z1,z2,z3,z5,z713]),(0,[z0,z49,z3,z5,z431,z6]),(0,[z0,z1,z2,z3,z714,z6]),(0,[z0,z502,z28,z3,z5,z6]),(0,[z0,z1,z3,z5,z715,z6])],[(0,[z26,z0,z1,z364,z2,z3]),(0,[z0,z364,z60,z2,z3,z6]),(0,[z0,z716,z1,z2,z5,z6])],[(0,[z41,z1,z2,z86,z3,z27]),(0,[z0,z1,z717,z2,z3,z5]),(0,[z0,z180,z3,z97,z278,z6])],[(0,[z0,z1,z718,z2,z3,z5]),(0,[z0,z1,z719,z2,z3,z6]),(0,[z0,z263,z2,z3,z5,z6]),(0,[z0,z1,z720,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z721])],[(0,[z0,z1,z57,z220,z2,z6]),(0,[z109,z1,z2,z3,z212,z6]),(0,[z26,z0,z1,z136,z3,z15])],[(0,[z0,z1,z2,z722,z5,z6]),(0,[z0,z723,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z724]),(0,[z38,z26,z1,z2,z3,z5]),(0,[z0,z1,z2,z725,z5,z6]),(0,[z0,z2,z3,z97,z726,z6]),(0,[z0,z2,z727,z3,z5,z6]),(0,[z534,z0,z1,z2,z5,z39])]],
   [[(0,[z0,z728,z1,z2,z3,z5]),(0,[z41,z243,z1,z58,z3,z5]),(0,[z729,z1,z2,z3,z5,z6]),(0,[z0,z272,z2,z3,z5,z155]),(0,[z0,z1,z730,z2,z5,z6])],[(0,[z280,z1,z2,z5,z135,z6]),(0,[z26,z123,z1,z2,z3,z5]),(0,[z0,z1,z3,z5,z6,z731])],[(0,[z0,z184,z200,z1,z2,z6]),(0,[z48,z1,z84,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z732]),(0,[z26,z1,z2,z3,z5,z135]),(0,[z41,z0,z2,z3,z5,z147])],[(0,[z48,z0,z201,z3,z5,z6]),(0,[z0,z70,z60,z2,z5,z6]),(0,[z0,z2,z3,z5,z6,z733]),(0,[z0,z1,z2,z734,z5,z6]),(0,[z735,z1,z2,z3,z5,z6]),(0,[z736,z1,z2,z3,z5,z6]),(0,[z0,z737,z1,z2,z3,z5]),(0,[z123,z1,z2,z3,z5,z145])],[(0,[z0,z153,z316,z1,z3,z6]),(0,[z0,z738,z1,z2,z3,z6]),(0,[z109,z0,z1,z2,z76,z6]),(0,[z1,z2,z3,z5,z6,z198]),(0,[z41,z0,z180,z2,z3,z97]),(0,[z41,z638,z1,z2,z3,z5]),(0,[z0,z103,z3,z5,z181,z6]),(0,[z0,z1,z3,z5,z739,z6])],[(0,[z41,z105,z1,z2,z3,z5]),(0,[z0,z12,z2,z740,z5,z6]),(0,[z0,z1,z2,z65,z5,z145])],[(0,[z0,z741,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z742,z6]),(1,[z1,z2,z3,z743,z6]),(0,[z0,z1,z2,z3,z744,z5]),(0,[z41,z1,z505,z2,z3,z5]),(0,[z745,z1,z2,z3,z5,z6])],[(0,[z0,z1,z746,z2,z5,z6]),(0,[z0,z1,z747,z3,z5,z6]),(0,[z62,z26,z1,z2,z190,z5]),(0,[z41,z0,z1,z63,z77,z5]),(0,[z0,z1,z2,z3,z5,z748])]],
   [[(0,[z0,z1,z2,z749,z5,z6]),(0,[z0,z1,z2,z3,z5,z750]),(0,[z1,z2,z3,z5,z135,z87]),(0,[z40,z0,z1,z2,z269,z5]),(0,[z0,z111,z3,z5,z13,z6]),(1,[z0,z2,z3,z5,z751]),(0,[z0,z263,z14,z3,z5,z6])],[(0,[z752,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z753,z6]),(0,[z0,z2,z740,z130,z5,z6])],[(0,[z0,z1,z2,z3,z5,z754]),(0,[z0,z133,z60,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z755]),(0,[z0,z756,z2,z3,z5,z6]),(0,[z0,z757,z2,z3,z5,z6]),(0,[z758,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z759,z3,z6]),(0,[z0,z760,z2,z3,z5,z6]),(0,[z0,z263,z3,z5,z15,z6]),(0,[z0,z1,z2,z3,z170,z192])],[(0,[z0,z1,z2,z3,z6,z761]),(0,[z243,z60,z58,z3,z5,z6]),(0,[z1,z2,z3,z5,z135,z711]),(0,[z762,z0,z1,z2,z3,z5]),(1,[z0,z1,z2,z5,z721])],[(0,[z41,z0,z763,z2,z3,z5]),(0,[z26,z0,z1,z2,z3,z149]),(0,[z0,z272,z2,z3,z5,z751])],[(0,[z26,z0,z241,z2,z3,z181])],[(0,[z0,z153,z296,z1,z3,z5]),(0,[z243,z70,z1,z58,z5,z6]),(0,[z41,z0,z1,z220,z2,z5]),(0,[z0,z1,z2,z3,z764,z5]),(0,[z41,z363,z1,z2,z3,z5]),(0,[z0,z1,z765,z2,z5,z6])]],
   [[(0,[z41,z0,z1,z2,z749,z5]),(0,[z0,z1,z2,z3,z5,z766]),(0,[z0,z1,z767,z3,z5,z6]),(0,[z768,z1,z2,z3,z5,z6])],[(0,[z26,z11,z1,z2,z86,z5]),(0,[z1,z191,z2,z3,z135,z6]),(0,[z41,z165,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z769]),(0,[z38,z1,z2,z3,z5,z72])],[(0,[z243,z193,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z770,z6]),(0,[z62,z485,z1,z2,z5,z6]),(0,[z0,z1,z14,z3,z178,z6])],[(0,[z1,z771,z58,z3,z5,z6]),(0,[z41,z1,z2,z3,z5,z87]),(0,[z1,z2,z3,z75,z744,z5]),(0,[z0,z1,z2,z5,z76,z399]),(0,[z0,z2,z608,z130,z5,z6])],[(0,[z83,z200,z116,z2,z5,z6]),(0,[z0,z8,z1,z2,z3,z5]),(0,[z0,z772,z2,z3,z5,z6]),(0,[z41,z0,z2,z228,z3,z5]),(0,[z0,z1,z773,z3,z5,z6]),(0,[z0,z774,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z775])],[(0,[z0,z1,z2,z3,z5,z234]),(0,[z0,z1,z133,z220,z2,z5]),(0,[z0,z1,z2,z3,z5,z776]),(0,[z0,z12,z2,z684,z5,z6]),(0,[z0,z1,z2,z777,z5,z6])],[(0,[z41,z0,z201,z2,z3,z5]),(0,[z0,z197,z1,z2,z99,z6]),(0,[z41,z480,z1,z2,z3,z5]),(0,[z41,z0,z253,z2,z3,z5]),(0,[z778,z1,z2,z3,z5,z6]),(0,[z0,z49,z506,z3,z5,z6]),(0,[z0,z1,z2,z5,z779,z6])],[(0,[z0,z780,z2,z3,z5,z6]),(0,[z0,z1,z7,z220,z2,z5]),(0,[z41,z1,z2,z3,z5,z711]),(0,[z0,z1,z3,z5,z779,z6]),(0,[z781,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z782]),(0,[z243,z1,z58,z3,z5,z6]),(0,[z1,z2,z3,z5,z106,z87]),(0,[z26,z0,z188,z2,z130,z5]),(0,[z26,z0,z1,z2,z120,z5]),(0,[z0,z1,z783,z2,z3,z5]),(0,[z0,z1,z2,z149,z6,z39])],[(0,[z243,z0,z201,z3,z5,z6]),(0,[z41,z0,z1,z364,z2,z3]),(0,[z41,z0,z784,z2,z3,z5]),(0,[z26,z0,z1,z3,z5,z119]),(0,[z0,z1,z3,z5,z785,z6])],[(0,[z0,z1,z786,z3,z5,z6]),(0,[z0,z2,z3,z5,z787,z6]),(0,[z1,z2,z3,z5,z6,z788])],[(0,[z0,z1,z2,z789,z5,z6]),(0,[z0,z1,z2,z601,z3,z72])],[(0,[z0,z790,z2,z3,z5,z6]),(0,[z41,z0,z1,z136,z3,z15]),(0,[z0,z353,z2,z3,z5,z155])],[(0,[z0,z1,z791,z3,z5,z6]),(0,[z1,z2,z3,z792,z5,z6]),(0,[z11,z1,z606,z2,z5,z6]),(0,[z26,z0,z793,z2,z3,z5]),(0,[z26,z0,z1,z2,z3,z794]),(0,[z26,z0,z1,z34,z3,z5]),(0,[z0,z49,z705,z3,z5,z6]),(0,[z0,z1,z2,z795,z3,z5])],[(0,[z0,z796,z1,z2,z3,z6]),(0,[z0,z201,z220,z2,z5,z6]),(0,[z0,z111,z3,z5,z132,z6]),(0,[z0,z2,z159,z740,z5,z6])],[(0,[z0,z1,z133,z364,z2,z3]),(0,[z1,z2,z86,z5,z6,z219]),(0,[z41,z123,z1,z2,z3,z5]),(0,[z0,z188,z2,z740,z5,z6]),(0,[z0,z1,z2,z3,z120,z72])]],
   [[(0,[z0,z2,z3,z5,z155,z680]),(0,[z0,z101,z1,z5,z131,z6]),(0,[z0,z1,z2,z122,z5,z6])],[(0,[z0,z283,z8,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z797]),(0,[z243,z1,z364,z58,z3,z6]),(0,[z0,z1,z7,z364,z2,z3]),(0,[z109,z93,z1,z2,z3,z5]),(0,[z41,z18,z1,z2,z3,z5]),(0,[z41,z1,z2,z3,z5,z403])],[],[(0,[z41,z1,z2,z312,z3,z5]),(0,[z41,z1,z2,z3,z744,z5]),(0,[z0,z1,z2,z798,z5,z6])],[(0,[z0,z799,z2,z3,z5,z6])],[(0,[z0,z253,z3,z5,z131,z6]),(0,[z0,z1,z800,z3,z5,z6])],[(0,[z0,z50,z306,z3,z5,z6])],[(0,[z0,z1,z2,z3,z801,z6])]],
   [[(0,[z0,z153,z200,z1,z5,z6]),(0,[z62,z0,z1,z2,z27,z6]),(0,[z0,z1,z2,z3,z5,z802]),(0,[z41,z0,z1,z2,z803,z5]),(0,[z104,z26,z1,z2,z3,z5]),(0,[z0,z1,z804,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z805]),(0,[z38,z144,z1,z2,z3,z5])],[(0,[z0,z60,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z27,z332])],[(0,[z0,z296,z1,z2,z3,z5]),(0,[z26,z0,z200,z1,z2,z5]),(0,[z0,z1,z806,z2,z3,z6]),(0,[z41,z160,z1,z2,z3,z5]),(0,[z388,z26,z1,z2,z3,z5]),(0,[z0,z1,z2,z601,z74,z6])],[(0,[z0,z1,z2,z807,z3,z5]),(0,[z41,z0,z1,z2,z3,z149]),(0,[z0,z1,z2,z3,z643,z72]),(0,[z26,z0,z1,z2,z3,z161]),(0,[z0,z253,z63,z3,z5,z6]),(0,[z0,z1,z2,z73,z74,z6]),(0,[z38,z1,z2,z3,z5,z192])],[(0,[z0,z1,z808,z3,z5,z6]),(0,[z0,z162,z128,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z809]),(0,[z41,z109,z1,z2,z3,z513]),(0,[z41,z1,z2,z3,z154,z5]),(0,[z0,z280,z1,z2,z5,z399]),(0,[z41,z0,z241,z2,z3,z181]),(0,[z0,z810,z1,z2,z3,z5]),(0,[z0,z1,z2,z811,z5,z6]),(0,[z0,z1,z2,z3,z812,z6]),(0,[z0,z111,z813,z3,z5,z6]),(0,[z814,z1,z2,z3,z5,z6])],[(0,[z0,z815,z2,z3,z5,z6]),(0,[z0,z241,z2,z3,z726,z6])],[(0,[z0,z816,z2,z3,z5,z6]),(0,[z41,z686,z1,z2,z3,z5]),(0,[z0,z2,z3,z726,z181,z6])],[(0,[z0,z70,z1,z364,z2,z6]),(0,[z0,z1,z817,z3,z5,z6]),(0,[z125,z1,z409,z2,z3,z6]),(0,[z400,z26,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z170,z285]),(0,[z0,z1,z3,z5,z6,z818])]],
   [[(1,[z1,z771,z3,z5,z6]),(0,[z1,z2,z792,z190,z5,z6]),(0,[z41,z1,z409,z2,z3,z5]),(0,[z0,z1,z2,z5,z149,z39])],[(0,[z0,z819,z2,z3,z5,z6]),(0,[z445,z41,z1,z2,z3,z5]),(0,[z109,z93,z1,z2,z3,z94]),(0,[z0,z1,z3,z622,z15,z6]),(0,[z0,z820,z1,z2,z3,z5])],[(0,[z83,z0,z153,z3,z5,z6]),(0,[z0,z821,z2,z3,z5,z6]),(0,[z0,z1,z103,z3,z5,z6]),(0,[z0,z49,z422,z3,z5,z6])],[(0,[z0,z283,z1,z2,z5,z6]),(0,[z0,z316,z1,z2,z3,z6]),(0,[z26,z0,z1,z2,z3,z27]),(0,[z0,z1,z51,z3,z5,z29]),(0,[z0,z50,z306,z3,z5,z301]),(0,[z0,z822,z1,z2,z3,z5])],[(0,[z0,z184,z296,z1,z2,z3]),(0,[z26,z0,z1,z220,z2,z5]),(0,[z0,z1,z191,z2,z3,z87]),(0,[z823,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z41,z0,z1,z57,z2,z3]),(0,[z0,z1,z136,z359,z3,z6]),(0,[z41,z1,z2,z3,z5,z294]),(0,[z0,z12,z159,z5,z225,z6]),(0,[z0,z241,z2,z3,z181,z6])],[(0,[z20,z21,z2,z3,z5,z207]),(0,[z0,z1,z2,z824,z5,z6]),(0,[z11,z384,z1,z2,z5,z6]),(0,[z0,z121,z1,z2,z3,z212]),(0,[z41,z0,z1,z2,z120,z5]),(0,[z0,z825,z1,z2,z3,z6])],[(0,[z20,z0,z153,z3,z5,z6]),(0,[z48,z663,z1,z3,z5,z6]),(0,[z41,z109,z1,z2,z3,z75]),(0,[z41,z0,z1,z3,z5,z119]),(0,[z281,z0,z1,z2,z440,z5]),(0,[z0,z826,z1,z2,z3,z5])]],
   [[(0,[z21,z741,z2,z3,z5,z6]),(0,[z0,z1,z2,z85,z3,z5]),(0,[z0,z1,z2,z3,z827,z6])],[],[(0,[z0,z1,z2,z828,z5,z6]),(0,[z0,z1,z2,z3,z829,z6]),(0,[z0,z830,z1,z2,z5,z6]),(0,[z0,z831,z2,z3,z5,z6]),(0,[z0,z1,z832,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z147]),(0,[z0,z162,z813,z3,z5,z6]),(0,[z0,z1,z2,z3,z149,z6])],[(0,[z0,z1,z2,z5,z76,z6]),(0,[z41,z0,z1,z34,z3,z5])],[(0,[z0,z1,z833,z3,z5,z6]),(0,[z0,z1,z63,z684,z5,z6]),(0,[z834,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z835,z3,z5]),(0,[z41,z1,z606,z2,z3,z5]),(0,[z41,z1,z2,z3,z5,z205]),(0,[z0,z1,z34,z3,z5,z6]),(0,[z0,z1,z836,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z837]),(0,[z41,z0,z838,z2,z3,z5]),(0,[z0,z12,z2,z159,z5,z6]),(0,[z0,z1,z2,z3,z839,z6])],[(0,[z1,z2,z3,z75,z6,z217]),(0,[z41,z685,z1,z2,z3,z5]),(0,[z1,z2,z3,z5,z711,z260]),(0,[z0,z34,z3,z130,z5,z6]),(0,[z0,z840,z1,z2,z3,z5]),(0,[z0,z1,z2,z120,z6,z72])]],
   [[(0,[z0,z1,z841,z2,z3,z6]),(0,[z243,z26,z1,z58,z3,z5]),(0,[z0,z1,z2,z842,z5,z6]),(0,[z0,z1,z2,z3,z843,z5]),(0,[z41,z612,z1,z2,z3,z5]),(0,[z0,z1,z2,z844,z5,z6]),(0,[z0,z1,z2,z3,z5,z845])],[(0,[z0,z1,z2,z3,z5,z846]),(0,[z0,z1,z2,z3,z847,z6]),(0,[z126,z38,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z848]),(0,[z348,z0,z1,z2,z3,z643]),(0,[z0,z272,z415,z2,z3,z5]),(0,[z0,z49,z602,z3,z5,z6]),(0,[z0,z2,z740,z3,z5,z6])],[(0,[z0,z1,z2,z849,z5,z6]),(0,[z41,z515,z1,z2,z3,z5])],[(0,[z41,z1,z2,z3,z5,z157]),(1,[z0,z1,z2,z120,z72])],[(1,[z0,z1,z3,z847,z6]),(0,[z0,z1,z730,z2,z3,z6])],[(0,[z0,z1,z850,z3,z5,z6]),(0,[z243,z1,z220,z58,z5,z6]),(0,[z0,z1,z2,z3,z851,z6]),(0,[z0,z1,z813,z3,z5,z6]),(0,[z0,z12,z34,z159,z5,z6])],[(0,[z26,z0,z153,z1,z3,z5]),(0,[z26,z0,z1,z852,z2,z3])]],
   [[(0,[z41,z0,z200,z1,z2,z5]),(0,[z0,z1,z2,z3,z853,z6]),(0,[z1,z84,z771,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z854]),(0,[z0,z365,z1,z2,z3,z5]),(0,[z26,z558,z1,z2,z3,z5])],[(0,[z478,z0,z1,z2,z3,z513]),(0,[z41,z0,z1,z2,z3,z161])],[(0,[z0,z855,z2,z3,z5,z6]),(0,[z109,z1,z2,z3,z394,z94]),(0,[z41,z321,z1,z2,z3,z5]),(0,[z0,z1,z2,z856,z3,z5])],[(0,[z0,z1,z2,z857,z3,z6]),(0,[z0,z70,z1,z57,z2,z6]),(0,[z0,z1,z858,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z859])],[(0,[z32,z0,z1,z51,z3,z5]),(0,[z26,z0,z502,z2,z3,z5]),(0,[z0,z1,z63,z77,z5,z6]),(0,[z0,z1,z860,z2,z3,z5]),(0,[z0,z1,z14,z3,z847,z6])],[(0,[z0,z1,z861,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z862]),(0,[z0,z1,z3,z5,z863,z6]),(0,[z0,z864,z2,z3,z5,z6]),(0,[z41,z529,z1,z2,z3,z5]),(0,[z0,z1,z2,z414,z5,z39])],[(0,[z0,z49,z489,z3,z5,z6]),(0,[z0,z162,z238,z3,z5,z6])],[(0,[z0,z1,z865,z2,z5,z6]),(0,[z125,z1,z2,z75,z76,z6]),(0,[z41,z232,z1,z2,z3,z5]),(0,[z0,z1,z866,z3,z5,z6]),(0,[z0,z1,z2,z3,z867,z6])]],
   [[(0,[z741,z116,z2,z3,z5,z6]),(0,[z41,z109,z1,z2,z3,z5]),(0,[z0,z868,z2,z3,z5,z6]),(0,[z0,z268,z1,z2,z5,z39])],[(0,[z26,z0,z316,z1,z2,z3]),(0,[z0,z1,z3,z5,z869,z6]),(0,[z0,z1,z2,z792,z5,z6]),(0,[z41,z0,z1,z2,z3,z27]),(0,[z41,z109,z1,z136,z2,z3]),(0,[z41,z432,z1,z2,z3,z5]),(0,[z0,z306,z3,z5,z155,z6])],[(0,[z0,z870,z2,z3,z5,z6]),(0,[z0,z1,z871,z2,z3,z5]),(0,[z41,z193,z1,z2,z3,z5]),(0,[z0,z1,z2,z65,z568,z5]),(0,[z0,z872,z1,z2,z3,z5]),(0,[z873,z1,z2,z3,z5,z6])],[(0,[z83,z8,z116,z2,z3,z5]),(0,[z0,z874,z1,z2,z3,z5]),(0,[z125,z26,z1,z2,z3,z75])],[(0,[z0,z280,z1,z2,z5,z6])],[(0,[z0,z57,z60,z2,z3,z6]),(0,[z0,z1,z2,z875,z5,z6]),(0,[z876,z0,z1,z2,z3,z5]),(0,[z0,z1,z3,z847,z15,z6])],[(0,[z41,z0,z1,z877,z3,z5]),(0,[z0,z144,z1,z2,z298,z5]),(0,[z0,z1,z3,z5,z225,z6]),(0,[z0,z1,z2,z878,z3,z6]),(0,[z0,z1,z2,z120,z170,z6])],[(0,[z0,z1,z879,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z880]),(0,[z26,z0,z1,z306,z3,z5])]],
   [[(0,[z26,z0,z115,z1,z3,z5]),(0,[z0,z153,z184,z1,z3,z6]),(0,[z62,z41,z188,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z881]),(0,[z0,z268,z1,z2,z3,z72]),(0,[z0,z1,z2,z3,z149,z145]),(0,[z144,z1,z2,z5,z106,z39])],[(0,[z83,z193,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z882,z6]),(0,[z0,z1,z2,z5,z6,z883]),(0,[z0,z1,z2,z546,z74,z6]),(0,[z0,z1,z2,z3,z192,z845])],[(0,[z26,z0,z1,z57,z2,z3]),(0,[z41,z1,z2,z3,z99,z5]),(0,[z0,z884,z1,z2,z5,z6]),(0,[z0,z180,z103,z3,z97,z6]),(0,[z0,z885,z1,z2,z3,z5]),(0,[z886,z1,z2,z3,z5,z6])],[(0,[z109,z1,z2,z3,z94,z6]),(0,[z41,z552,z1,z2,z3,z5]),(0,[z41,z1,z2,z3,z5,z533]),(0,[z0,z1,z887,z3,z5,z6])],[(0,[z0,z2,z888,z3,z5,z6]),(0,[z0,z1,z2,z3,z743,z6]),(1,[z41,z280,z1,z2,z5]),(0,[z41,z0,z1,z2,z3,z889]),(0,[z41,z114,z1,z2,z3,z5]),(0,[z0,z890,z1,z2,z3,z5]),(0,[z0,z891,z2,z3,z5,z6]),(0,[z0,z121,z1,z2,z122,z72])],[(0,[z0,z892,z2,z3,z5,z6]),(0,[z0,z180,z2,z3,z97,z6]),(1,[z0,z1,z5,z779,z6]),(0,[z0,z1,z79,z3,z5,z893]),(0,[z0,z121,z1,z2,z3,z845])],[(0,[z0,z1,z894,z3,z5,z6])],[(0,[z0,z8,z115,z1,z3,z5]),(0,[z0,z895,z2,z3,z5,z6]),(1,[z41,z1,z191,z2,z3]),(0,[z0,z188,z2,z130,z5,z6]),(0,[z0,z1,z896,z3,z5,z6]),(0,[z0,z1,z3,z5,z897,z6]),(0,[z0,z144,z1,z2,z5,z39])]],
   [[(0,[z0,z1,z898,z2,z5,z6]),(0,[z0,z1,z2,z899,z5,z6]),(0,[z900,z0,z1,z2,z3,z5])],[(1,[z1,z2,z3,z5,z711])],[(0,[z0,z208,z2,z3,z5,z301]),(0,[z0,z180,z103,z3,z5,z6])],[(0,[z0,z200,z115,z1,z5,z6]),(0,[z1,z2,z3,z5,z6,z106]),(0,[z1,z2,z3,z5,z6,z901])],[(0,[z0,z153,z1,z3,z5,z6]),(0,[z109,z531,z1,z2,z3,z6]),(0,[z41,z0,z1,z902,z3,z5]),(0,[z26,z1,z2,z3,z5,z198]),(0,[z0,z903,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z904]),(0,[z0,z1,z2,z414,z74,z6]),(0,[z0,z144,z1,z2,z149,z39])],[(0,[z41,z0,z153,z1,z3,z5]),(0,[z0,z2,z3,z5,z905,z6]),(0,[z62,z41,z1,z2,z269,z5]),(0,[z0,z1,z2,z3,z906,z6]),(0,[z0,z907,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z908])],[(0,[z0,z909,z2,z3,z5,z6]),(0,[z41,z343,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z74,z370])],[(0,[z0,z153,z283,z1,z5,z6]),(0,[z1,z2,z3,z743,z94,z6]),(0,[z26,z0,z101,z1,z5,z131]),(0,[z1,z2,z3,z5,z6,z910])]],
   [[(0,[z0,z1,z2,z3,z5,z911]),(0,[z41,z1,z2,z3,z5,z541]),(0,[z438,z26,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z912]),(0,[z0,z1,z2,z5,z145,z721])],[(0,[z83,z296,z116,z2,z3,z5]),(0,[z26,z0,z283,z1,z2,z5]),(0,[z0,z1,z2,z913,z5,z6]),(0,[z1,z2,z3,z75,z743,z6]),(0,[z41,z0,z760,z2,z3,z5]),(0,[z0,z914,z2,z3,z5,z6])],[(0,[z0,z1,z57,z133,z2,z3]),(0,[z183,z0,z134,z2,z3,z5]),(0,[z41,z0,z502,z2,z3,z5]),(0,[z0,z2,z391,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z915])],[(0,[z41,z1,z191,z2,z86,z3]),(0,[z0,z2,z3,z5,z155,z751]),(0,[z0,z1,z3,z5,z893,z29])],[(0,[z0,z1,z2,z3,z5,z916]),(0,[z0,z1,z2,z3,z5,z917])],[(0,[z375,z0,z49,z3,z5,z6]),(0,[z0,z793,z2,z3,z5,z6]),(0,[z125,z1,z2,z3,z75,z399])],[(0,[z0,z1,z57,z7,z2,z3]),(0,[z319,z0,z353,z2,z3,z5]),(0,[z0,z918,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z919,z6]),(0,[z0,z2,z3,z5,z6,z920])],[(0,[z41,z0,z316,z1,z2,z3]),(0,[z0,z283,z316,z1,z2,z6]),(0,[z41,z1,z2,z3,z764,z5]),(0,[z41,z488,z1,z2,z3,z5]),(0,[z697,z26,z1,z2,z3,z5]),(0,[z0,z197,z1,z730,z2,z6])]],
   [[(0,[z26,z0,z1,z3,z5,z225]),(0,[z26,z0,z1,z2,z73,z74]),(0,[z921,z1,z2,z3,z5,z6]),(0,[z758,z1,z2,z73,z3,z5])],[(0,[z243,z1,z133,z58,z3,z5]),(0,[z41,z109,z1,z68,z2,z3]),(0,[z41,z1,z2,z440,z3,z5]),(0,[z26,z0,z821,z2,z3,z5]),(0,[z0,z1,z2,z922,z3,z5]),(0,[z0,z1,z2,z3,z5,z923])],[(0,[z83,z283,z116,z2,z5,z6]),(0,[z83,z316,z116,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z924]),(0,[z41,z20,z21,z2,z3,z5]),(0,[z62,z1,z2,z190,z5,z6]),(0,[z0,z1,z2,z3,z925,z6])],[(0,[z0,z926,z2,z3,z5,z6]),(0,[z0,z1,z191,z2,z3,z6]),(0,[z11,z0,z1,z2,z27,z6]),(0,[z0,z1,z2,z927,z3,z5]),(0,[z26,z0,z1,z2,z5,z928]),(0,[z0,z1,z306,z3,z5,z6]),(0,[z0,z1,z2,z929,z5,z6])],[(0,[z0,z8,z200,z1,z2,z5]),(0,[z41,z1,z2,z75,z5,z76]),(0,[z26,z0,z49,z194,z3,z5]),(0,[z0,z1,z113,z68,z2,z6])],[(0,[z0,z296,z115,z1,z3,z5]),(0,[z0,z201,z57,z2,z3,z6]),(0,[z0,z1,z2,z3,z930,z6]),(0,[z0,z1,z2,z3,z513,z192]),(0,[z41,z0,z1,z306,z3,z5]),(0,[z0,z1,z79,z3,z5,z80]),(0,[z0,z2,z931,z3,z5,z6]),(0,[z0,z932,z1,z2,z3,z5])],[(0,[z83,z741,z2,z3,z5,z6]),(0,[z41,z0,z115,z1,z3,z5]),(0,[z0,z933,z1,z2,z3,z5]),(0,[z41,z317,z1,z2,z3,z5]),(0,[z934,z1,z2,z3,z5,z6]),(1,[z758,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z935]),(0,[z38,z1,z2,z3,z5,z6]),(0,[z0,z1,z852,z2,z3,z6]),(0,[z936,z1,z2,z3,z5,z6]),(0,[z1,z937,z2,z3,z5,z6])]],
   [[(0,[z0,z938,z2,z3,z5,z6]),(0,[z0,z1,z451,z3,z5,z80]),(0,[z939,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z940])],[(0,[z41,z48,z1,z84,z3,z5]),(0,[z0,z1,z2,z740,z5,z6]),(0,[z0,z941,z1,z2,z3,z5]),(0,[z0,z942,z2,z3,z5,z6]),(0,[z123,z1,z2,z3,z5,z39])],[(0,[z0,z283,z296,z1,z2,z5]),(0,[z0,z1,z2,z3,z943,z6]),(0,[z41,z0,z944,z2,z3,z5]),(0,[z26,z385,z1,z2,z3,z5]),(0,[z26,z1,z90,z2,z3,z5])],[(0,[z20,z741,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z880,z6]),(0,[z1,z2,z3,z5,z198,z218]),(0,[z41,z462,z1,z2,z3,z5]),(0,[z945,z0,z1,z2,z5,z6])],[(0,[z165,z0,z1,z2,z3,z285])],[(0,[z26,z0,z1,z2,z122,z5]),(0,[z0,z144,z1,z2,z5,z721])],[(0,[z0,z316,z115,z1,z3,z6]),(0,[z0,z1,z2,z3,z5,z332]),(0,[z62,z41,z101,z1,z2,z5]),(0,[z62,z41,z197,z1,z2,z5]),(0,[z41,z0,z780,z2,z3,z5]),(0,[z1,z2,z3,z5,z6,z946]),(0,[z0,z1,z68,z2,z3,z370])],[(0,[z0,z1,z947,z2,z3,z6]),(0,[z62,z1,z2,z298,z5,z6]),(0,[z41,z0,z1,z2,z708,z5]),(0,[z41,z581,z1,z2,z3,z5]),(0,[z26,z0,z1,z14,z89,z3]),(0,[z26,z0,z2,z391,z3,z5]),(0,[z0,z50,z2,z3,z5,z244]),(0,[z0,z49,z100,z3,z5,z6])]],
   [[(0,[z0,z1,z220,z2,z5,z6]),(0,[z0,z1,z2,z3,z794,z6]),(0,[z0,z1,z2,z948,z5,z6])],[(0,[z949,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z950,z6])],[(0,[z0,z1,z2,z3,z951,z6]),(0,[z62,z41,z1,z2,z3,z5]),(0,[z62,z1,z2,z85,z190,z5]),(0,[z41,z470,z1,z2,z3,z5]),(0,[z41,z553,z1,z2,z3,z5]),(0,[z41,z1,z2,z3,z5,z198])],[(0,[z125,z1,z2,z3,z294,z6])],[(0,[z26,z0,z60,z2,z3,z5]),(0,[z0,z952,z2,z3,z5,z6]),(0,[z26,z0,z280,z1,z2,z5]),(0,[z0,z953,z1,z2,z3,z6]),(0,[z0,z50,z2,z3,z5,z751]),(0,[z38,z1,z2,z5,z74,z6])],[(0,[z0,z1,z2,z3,z5,z954]),(0,[z62,z41,z1,z2,z190,z5]),(0,[z11,z1,z2,z5,z294,z6]),(0,[z41,z0,z101,z1,z5,z131]),(0,[z955,z1,z2,z3,z5,z6])],[(0,[z0,z1,z771,z3,z5,z6]),(0,[z41,z125,z1,z2,z3,z75]),(0,[z41,z1,z95,z2,z3,z5]),(0,[z0,z1,z2,z74,z6,z370])],[(0,[z41,z0,z283,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z956]),(0,[z0,z1,z2,z3,z6,z957]),(0,[z0,z1,z77,z5,z779,z6]),(0,[z38,z1,z2,z65,z3,z5])]],
   [[(0,[z0,z1,z902,z3,z5,z6]),(0,[z31,z0,z208,z2,z3,z5]),(0,[z26,z0,z716,z1,z2,z5])],[(0,[z0,z1,z2,z958,z5,z6]),(0,[z48,z1,z771,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z959]),(0,[z125,z0,z1,z2,z76,z6]),(0,[z255,z0,z1,z451,z3,z5]),(0,[z0,z960,z2,z3,z5,z6])],[(0,[z0,z296,z200,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z961]),(0,[z41,z1,z2,z3,z5,z614]),(0,[z26,z0,z12,z2,z159,z5]),(0,[z26,z0,z1,z3,z5,z278]),(0,[z0,z1,z2,z440,z5,z39]),(0,[z0,z2,z962,z3,z5,z6])],[(0,[z0,z1,z2,z963,z3,z6]),(0,[z0,z1,z2,z3,z964,z6]),(1,[z0,z1,z2,z74,z370]),(0,[z0,z1,z2,z120,z5,z72])],[(0,[z0,z1,z2,z3,z5,z207]),(0,[z0,z70,z1,z2,z5,z6]),(0,[z0,z201,z133,z2,z3,z5]),(0,[z41,z1,z2,z3,z5,z260]),(0,[z26,z0,z197,z1,z68,z2]),(0,[z0,z1,z2,z3,z5,z965]),(0,[z0,z966,z2,z3,z5,z6]),(0,[z0,z1,z2,z73,z74,z318]),(0,[z0,z197,z1,z465,z2,z6]),(0,[z0,z1,z3,z5,z967,z6])],[(0,[z0,z1,z2,z5,z6,z968]),(0,[z0,z1,z2,z969,z5,z6]),(0,[z0,z1,z136,z3,z15,z6])],[(0,[z0,z1,z970,z3,z5,z6]),(0,[z0,z201,z7,z2,z3,z5]),(0,[z62,z41,z1,z2,z5,z74]),(0,[z41,z1,z2,z108,z3,z5]),(0,[z41,z0,z1,z3,z5,z225]),(0,[z41,z0,z1,z2,z73,z74]),(0,[z0,z14,z89,z391,z3,z6])],[]],
   [[(0,[z0,z201,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z971,z6]),(0,[z0,z972,z2,z3,z5,z6]),(0,[z41,z109,z241,z1,z2,z3]),(0,[z0,z49,z595,z3,z5,z6]),(0,[z758,z1,z2,z3,z5,z370]),(0,[z123,z1,z2,z3,z74,z6])],[(0,[z0,z70,z1,z133,z2,z5]),(0,[z62,z553,z1,z2,z5,z6]),(0,[z125,z1,z2,z3,z743,z6])],[(0,[z0,z1,z973,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z974]),(0,[z0,z1,z2,z3,z975,z6]),(0,[z41,z0,z49,z194,z3,z5]),(0,[z41,z1,z2,z3,z5,z210]),(0,[z0,z49,z813,z3,z5,z6])],[(0,[z0,z1,z2,z3,z976,z6]),(0,[z0,z316,z200,z1,z2,z6]),(0,[z0,z1,z977,z3,z5,z6]),(0,[z26,z0,z70,z1,z2,z5]),(0,[z41,z1,z2,z86,z3,z5]),(0,[z0,z978,z1,z2,z5,z6])],[(0,[z0,z49,z151,z3,z5,z6]),(0,[z1,z2,z771,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z979]),(0,[z445,z0,z1,z2,z74,z6]),(0,[z0,z49,z194,z3,z5,z6]),(0,[z0,z1,z2,z3,z980,z5]),(0,[z0,z1,z2,z5,z6,z981])],[(0,[z0,z70,z1,z7,z2,z5]),(0,[z125,z1,z2,z3,z75,z6]),(0,[z0,z1,z2,z3,z5,z982])],[(0,[z41,z1,z2,z3,z75,z5]),(0,[z41,z0,z1,z983,z3,z5]),(0,[z0,z1,z2,z984,z5,z6]),(0,[z0,z1,z2,z3,z5,z318]),(0,[z1,z2,z3,z5,z6,z985])],[(0,[z0,z1,z2,z3,z5,z218]),(0,[z0,z2,z813,z3,z5,z6]),(0,[z0,z1,z3,z5,z80,z329])]],
   [[(0,[z0,z184,z8,z1,z2,z3]),(0,[z0,z763,z2,z3,z5,z6]),(0,[z0,z986,z1,z3,z5,z6]),(0,[z0,z101,z1,z5,z779,z6]),(0,[z0,z1,z2,z987,z3,z5])],[(0,[z0,z1,z988,z3,z5,z6]),(0,[z62,z41,z12,z1,z2,z5]),(0,[z1,z2,z86,z3,z764,z5]),(0,[z0,z1,z2,z3,z5,z989]),(0,[z41,z384,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z990,z6]),(0,[z0,z1,z2,z65,z5,z721])],[(0,[z0,z991,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z992]),(0,[z0,z993,z1,z2,z3,z5]),(0,[z0,z1,z730,z2,z73,z6])],[(0,[z0,z8,z316,z1,z2,z3]),(0,[z41,z0,z1,z2,z122,z5]),(0,[z0,z1,z2,z3,z229,z192])],[(0,[z41,z0,z1,z2,z994,z5]),(0,[z26,z1,z2,z3,z659,z5]),(0,[z0,z49,z214,z3,z5,z6]),(0,[z123,z121,z1,z2,z3,z72])],[(0,[z243,z1,z57,z58,z3,z6]),(0,[z0,z1,z2,z3,z995,z6]),(0,[z93,z1,z2,z3,z75,z5]),(0,[z0,z1,z2,z5,z76,z218]),(0,[z41,z0,z1,z14,z89,z3]),(0,[z41,z0,z2,z391,z3,z5])],[(0,[z0,z1,z364,z2,z3,z6]),(0,[z0,z784,z2,z3,z5,z6])],[(0,[z243,z1,z771,z3,z5,z6]),(0,[z26,z0,z1,z988,z3,z5]),(0,[z126,z0,z1,z2,z568,z5]),(0,[z1,z996,z2,z3,z5,z6]),(0,[z0,z1,z2,z997,z3,z5]),(0,[z0,z358,z1,z2,z3,z72])]],
   [[(0,[z20,z699,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z998,z6]),(0,[z223,z0,z1,z2,z298,z5]),(0,[z0,z1,z28,z274,z3,z5]),(0,[z0,z1,z2,z3,z999,z6]),(0,[z0,z1,z1000,z3,z5,z6]),(0,[z0,z1,z2,z1001,z5,z6]),(0,[z0,z1,z1002,z3,z5,z6]),(0,[z758,z0,z1,z2,z3,z5])],[(0,[z41,z83,z116,z2,z3,z5]),(0,[z0,z1,z2,z3,z27,z87]),(0,[z41,z109,z1,z2,z3,z212]),(0,[z41,z109,z1,z2,z3,z74]),(0,[z26,z0,z1,z103,z3,z5]),(0,[z1003,z0,z1,z2,z3,z5])],[(0,[z0,z184,z1,z2,z3,z6]),(0,[z41,z0,z60,z2,z3,z5]),(0,[z41,z0,z280,z1,z2,z5]),(0,[z41,z0,z756,z2,z3,z5]),(0,[z0,z1,z2,z1004,z5,z6]),(0,[z0,z28,z3,z5,z147,z29]),(1,[z0,z1,z730,z2,z6])],[(0,[z83,z153,z116,z3,z5,z6]),(0,[z62,z41,z1,z63,z2,z5]),(0,[z0,z1,z2,z3,z5,z1005]),(0,[z41,z109,z1,z2,z3,z94]),(0,[z41,z109,z180,z1,z2,z3]),(0,[z0,z1,z2,z1006,z5,z6]),(0,[z0,z2,z3,z5,z6,z1007])],[(0,[z41,z0,z1,z2,z1008,z5]),(0,[z41,z82,z1,z2,z3,z5]),(0,[z0,z49,z3,z5,z233,z6]),(0,[z0,z1,z2,z3,z5,z1009]),(0,[z0,z1,z2,z65,z5,z483])],[(0,[z0,z115,z1,z3,z5,z6]),(0,[z26,z0,z184,z1,z2,z3]),(0,[z0,z1,z89,z3,z847,z6]),(0,[z0,z1,z2,z3,z161,z6]),(0,[z0,z1,z2,z120,z5,z192]),(0,[z0,z1,z2,z3,z170,z845])],[(0,[z41,z109,z1,z14,z2,z3]),(0,[z0,z1,z2,z3,z5,z1010])],[(0,[z41,z0,z855,z2,z3,z5]),(0,[z41,z0,z1,z2,z3,z930]),(0,[z434,z0,z49,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1011])]],
   [[(0,[z41,z0,z12,z2,z159,z5]),(0,[z41,z0,z1,z3,z5,z278]),(0,[z123,z1,z68,z2,z3,z6])],[(0,[z0,z1,z2,z3,z5,z1012]),(0,[z0,z1013,z1,z3,z5,z6]),(0,[z41,z1,z191,z2,z3,z5]),(0,[z1,z2,z3,z5,z135,z218]),(0,[z41,z1,z2,z3,z525,z5]),(0,[z1014,z0,z1,z2,z3,z5]),(0,[z0,z1015,z1,z2,z3,z5]),(0,[z121,z1,z2,z3,z198,z72])],[(0,[z365,z1,z2,z86,z3,z5]),(0,[z41,z537,z1,z2,z3,z5]),(0,[z41,z0,z197,z1,z68,z2]),(0,[z0,z1,z3,z847,z5,z6]),(0,[z0,z1,z2,z3,z170,z468]),(1,[z0,z1,z2,z3,z845])],[(0,[z1016,z1,z2,z3,z5,z6]),(0,[z0,z1,z1017,z2,z3,z5]),(0,[z0,z1,z136,z3,z847,z6]),(0,[z0,z1,z730,z2,z74,z6])],[(0,[z0,z1,z2,z1018,z5,z6]),(0,[z0,z1,z3,z5,z278,z6]),(0,[z0,z1019,z1,z2,z5,z6]),(0,[z38,z197,z1,z2,z5,z6])],[(0,[z0,z1,z1020,z3,z5,z6]),(0,[z0,z197,z1,z2,z5,z370])],[(0,[z1,z2,z3,z743,z5,z6]),(0,[z41,z0,z1,z2,z5,z76])],[(0,[z0,z1,z2,z3,z5,z1021]),(0,[z0,z1,z1022,z3,z5,z6]),(0,[z41,z1,z2,z3,z5,z141]),(0,[z26,z1,z2,z3,z5,z166])]],
   [[(1,[z741,z2,z3,z5,z6]),(0,[z0,z1023,z1,z2,z3,z5])],[(0,[z0,z296,z316,z1,z2,z3]),(0,[z41,z0,z70,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z1024]),(0,[z125,z488,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z726,z6]),(0,[z0,z50,z3,z5,z119,z301]),(0,[z0,z1,z2,z73,z74,z370]),(0,[z165,z123,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1025]),(0,[z0,z1,z2,z803,z5,z6]),(0,[z1026,z1,z2,z3,z5,z6])],[(0,[z48,z1,z84,z3,z5,z231]),(0,[z0,z1,z2,z3,z5,z87]),(0,[z0,z1027,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z1028,z6]),(0,[z0,z1,z1029,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1030])],[(0,[z62,z41,z1,z2,z86,z5]),(0,[z0,z93,z1,z2,z3,z5]),(0,[z125,z280,z1,z2,z75,z6]),(0,[z41,z280,z1,z2,z5,z6]),(0,[z41,z1,z2,z3,z5,z218])],[(0,[z0,z1,z1031,z2,z3,z6]),(0,[z41,z280,z1,z2,z75,z5]),(0,[z41,z0,z1,z879,z3,z5]),(0,[z0,z50,z134,z2,z3,z5])],[(0,[z0,z153,z8,z1,z3,z5]),(0,[z243,z201,z58,z3,z5,z6]),(0,[z243,z1,z7,z58,z3,z5]),(0,[z0,z1,z2,z1032,z5,z6]),(0,[z0,z280,z1,z2,z5,z218]),(0,[z0,z162,z3,z5,z6,z486]),(0,[z0,z1,z1033,z2,z3,z6]),(0,[z0,z2,z3,z5,z6,z1034])],[(0,[z0,z1,z2,z3,z5,z1035]),(0,[z0,z1,z2,z3,z5,z711]),(0,[z320,z0,z1,z187,z3,z5]),(0,[z0,z1,z2,z3,z5,z1036])]],
   [[(0,[z0,z1,z2,z3,z5,z1037]),(0,[z0,z1,z2,z269,z5,z145]),(0,[z0,z263,z14,z89,z3,z6]),(0,[z0,z1,z68,z730,z2,z6])],[(0,[z83,z26,z116,z2,z3,z5]),(0,[z1038,z1,z2,z3,z5,z6])],[(0,[z0,z2,z1039,z3,z5,z6]),(0,[z0,z1040,z1,z2,z3,z5]),(0,[z0,z197,z1,z68,z2,z6])],[(0,[z83,z116,z2,z3,z5,z6]),(0,[z41,z0,z1,z2,z3,z1041]),(0,[z41,z0,z1,z833,z3,z5]),(0,[z26,z0,z263,z2,z3,z5]),(0,[z0,z253,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z370]),(0,[z0,z1,z1042,z2,z3,z5])],[(0,[z0,z1,z191,z2,z3,z332])],[(0,[z0,z1,z2,z518,z74,z6]),(0,[z109,z1,z95,z2,z3,z6])],[(0,[z41,z0,z918,z1,z3,z5]),(0,[z0,z1,z2,z3,z5,z1043])],[(0,[z126,z41,z1,z2,z3,z5]),(0,[z41,z0,z1,z103,z3,z5])]],
   [[(0,[z0,z1044,z1,z2,z5,z6]),(1,[z0,z813,z3,z5,z6])],[(0,[z0,z1,z1045,z2,z3,z5]),(0,[z0,z283,z115,z1,z5,z6]),(0,[z248,z0,z1,z274,z3,z5]),(0,[z26,z0,z111,z162,z3,z5])],[(0,[z0,z49,z310,z3,z5,z6]),(0,[z0,z1,z2,z3,z889,z6]),(0,[z0,z241,z250,z2,z3,z6]),(0,[z0,z1,z2,z3,z6,z1046])],[(0,[z41,z0,z184,z1,z2,z3]),(0,[z0,z283,z184,z1,z2,z6]),(0,[z0,z220,z60,z2,z5,z6]),(0,[z0,z1,z2,z5,z1047,z6]),(0,[z26,z0,z1,z970,z3,z5]),(0,[z26,z1,z2,z3,z5,z106]),(0,[z0,z1,z3,z5,z6,z893])],[(0,[z0,z1048,z1,z2,z3,z5]),(0,[z0,z1,z1049,z2,z3,z6]),(0,[z0,z1,z2,z1050,z5,z6]),(0,[z369,z0,z1,z2,z74,z6])],[(0,[z0,z1,z1051,z2,z3,z5]),(0,[z0,z1,z364,z220,z2,z6]),(0,[z0,z1,z1052,z3,z5,z6]),(0,[z0,z63,z77,z228,z5,z6])],[(0,[z0,z201,z70,z2,z5,z6]),(0,[z0,z1,z2,z3,z1053,z6])],[(0,[z41,z1,z2,z3,z643,z5]),(0,[z0,z1,z2,z1054,z5,z6])]],
   [[(0,[z0,z1,z1055,z2,z5,z6]),(0,[z41,z171,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1056]),(0,[z0,z1,z2,z5,z74,z370]),(0,[z0,z1,z2,z5,z721,z39])],[(0,[z0,z1,z1057,z3,z5,z6]),(0,[z0,z1,z2,z1008,z5,z6]),(0,[z0,z1,z2,z3,z1058,z6]),(0,[z0,z1,z2,z3,z1041,z6]),(0,[z62,z408,z1,z2,z5,z6]),(0,[z109,z1,z2,z3,z743,z6]),(0,[z0,z1,z2,z3,z5,z1059]),(0,[z0,z12,z34,z3,z5,z6]),(0,[z0,z1,z63,z5,z779,z6]),(0,[z0,z1060,z2,z3,z5,z6]),(0,[z1061,z0,z1,z2,z5,z6])],[(0,[z26,z0,z1,z2,z3,z5]),(0,[z0,z1,z877,z3,z5,z6]),(0,[z26,z0,z1,z191,z2,z3]),(0,[z0,z1,z2,z3,z5,z399]),(0,[z406,z0,z415,z2,z3,z5])],[(0,[z0,z944,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1062]),(0,[z0,z1063,z2,z3,z5,z6])],[(0,[z0,z1,z2,z5,z1064,z6]),(0,[z0,z1,z2,z3,z5,z1065]),(0,[z0,z1,z63,z428,z5,z6]),(0,[z0,z180,z328,z2,z3,z6])],[(0,[z0,z1,z2,z5,z1066,z6]),(0,[z0,z188,z98,z2,z5,z6]),(0,[z0,z1,z2,z3,z394,z5]),(0,[z0,z1,z2,z1067,z5,z6]),(0,[z0,z1,z547,z5,z131,z6])],[(0,[z0,z1,z2,z3,z1068,z6]),(0,[z0,z1069,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1070]),(0,[z0,z1,z2,z3,z149,z39])],[(0,[z20,z21,z2,z3,z5,z454]),(0,[z0,z1,z2,z3,z1071,z6]),(0,[z41,z280,z1,z2,z3,z5]),(0,[z41,z0,z907,z1,z3,z5]),(0,[z0,z144,z1,z2,z161,z39])]],
   [[(0,[z0,z1,z1072,z3,z5,z6]),(0,[z0,z1,z2,z3,z6,z1073]),(0,[z0,z1,z1074,z2,z3,z5])],[(0,[z0,z1,z2,z994,z5,z6]),(0,[z0,z1,z2,z3,z5,z751])],[(0,[z62,z365,z1,z2,z3,z5]),(0,[z41,z0,z1,z2,z3,z975]),(0,[z0,z49,z287,z3,z5,z6]),(0,[z0,z253,z63,z77,z5,z6]),(0,[z0,z1075,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1076]),(0,[z0,z1,z2,z3,z5,z1077]),(0,[z41,z1,z191,z2,z3,z6]),(0,[z26,z0,z1,z2,z5,z76]),(0,[z41,z0,z1,z2,z849,z5]),(0,[z0,z1,z28,z3,z5,z244])],[(0,[z0,z1078,z2,z3,z5,z6])],[(0,[z0,z200,z1,z2,z5,z6]),(0,[z62,z365,z1,z2,z190,z5]),(0,[z26,z1,z2,z315,z3,z5]),(0,[z0,z2,z3,z5,z6,z1079]),(0,[z0,z1,z2,z1080,z5,z6]),(0,[z0,z1,z2,z74,z39,z72])],[(0,[z0,z1,z2,z3,z6,z1081]),(0,[z0,z111,z162,z3,z5,z6]),(0,[z0,z1,z1082,z3,z5,z6])],[(0,[z0,z1,z57,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z1083]),(0,[z0,z1,z2,z439,z5,z145])]],
   [[(0,[z0,z1084,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z845,z72]),(0,[z123,z121,z1,z2,z3,z5])],[(0,[z41,z1,z2,z412,z3,z5]),(0,[z41,z0,z263,z2,z3,z5])],[(0,[z41,z38,z1,z2,z3,z5]),(0,[z41,z26,z1,z2,z3,z5]),(0,[z0,z2,z637,z3,z181,z6]),(0,[z1,z2,z3,z5,z985,z370])],[(0,[z0,z1,z2,z3,z1085,z6]),(0,[z62,z1,z2,z792,z5,z6]),(0,[z0,z162,z410,z3,z5,z6]),(0,[z1086,z0,z1,z2,z3,z5]),(0,[z0,z1087,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z80,z893])],[(0,[z1,z2,z3,z5,z6,z711])],[(0,[z0,z1,z2,z3,z1088,z6]),(0,[z0,z2,z3,z5,z751,z301]),(0,[z0,z1,z2,z3,z5,z1089]),(0,[z123,z1,z2,z3,z170,z5])],[(0,[z0,z1,z2,z3,z5,z1090]),(0,[z0,z1,z1091,z2,z3,z5]),(0,[z0,z1,z79,z187,z3,z5]),(0,[z1092,z0,z1,z2,z3,z5])],[(0,[z20,z21,z2,z3,z5,z6]),(0,[z41,z0,z111,z162,z3,z5]),(0,[z1093,z0,z1,z2,z3,z6]),(0,[z0,z2,z3,z5,z726,z6]),(0,[z0,z502,z3,z5,z80,z6])]],
   [[(0,[z0,z1,z2,z3,z27,z6]),(0,[z0,z1,z14,z17,z3,z6]),(0,[z0,z1094,z1,z2,z3,z5]),(0,[z0,z1095,z2,z3,z5,z6])],[(0,[z83,z184,z116,z2,z3,z6]),(0,[z41,z0,z1,z2,z3,z976]),(0,[z41,z1,z2,z3,z5,z106]),(0,[z0,z180,z2,z3,z726,z6]),(0,[z0,z1,z28,z3,z5,z29])],[(0,[z0,z1,z2,z3,z5,z454]),(0,[z48,z1,z84,z3,z5,z234]),(0,[z26,z1,z2,z3,z5,z307]),(0,[z0,z502,z28,z3,z5,z29]),(0,[z0,z1096,z2,z3,z5,z6])],[(0,[z41,z1,z2,z3,z5,z213]),(0,[z0,z1,z5,z779,z131,z6])],[(0,[z83,z115,z116,z3,z5,z6]),(0,[z0,z1,z2,z5,z1097,z6]),(0,[z26,z0,z2,z3,z5,z147]),(0,[z0,z1098,z1,z2,z3,z5]),(0,[z0,z1099,z2,z3,z5,z6]),(0,[z38,z144,z1,z2,z5,z39])],[(0,[z0,z1,z2,z5,z6,z1100]),(0,[z0,z1,z1101,z3,z5,z6]),(0,[z0,z1,z2,z3,z1102,z5]),(0,[z123,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z67,z74,z6])],[(0,[z0,z1,z2,z3,z5,z231]),(0,[z0,z1,z2,z3,z5,z1103]),(0,[z26,z0,z180,z2,z3,z97])],[(0,[z0,z1,z2,z5,z1104,z6]),(0,[z0,z1,z68,z2,z108,z6]),(0,[z0,z1,z1105,z3,z5,z6]),(0,[z0,z1,z1106,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z721])]],
   [[(0,[z41,z0,z1,z2,z3,z5]),(0,[z41,z0,z1,z191,z2,z3]),(0,[z109,z1,z221,z2,z3,z6]),(1,[z0,z2,z3,z726,z6])],[(0,[z0,z838,z2,z3,z5,z6]),(0,[z26,z0,z1,z63,z77,z5]),(0,[z0,z1,z1107,z3,z5,z6]),(0,[z0,z1108,z1,z2,z3,z5]),(0,[z0,z1,z3,z5,z1109,z6])],[(0,[z0,z1,z2,z1110,z5,z6]),(0,[z41,z0,z1,z1057,z3,z5]),(0,[z0,z1,z2,z3,z1111,z6])],[(0,[z0,z1112,z1,z2,z5,z6]),(0,[z0,z111,z559,z3,z5,z6]),(0,[z0,z1,z2,z1113,z5,z6]),(0,[z0,z1,z1114,z3,z5,z6])],[(0,[z0,z1,z983,z3,z5,z6]),(0,[z0,z2,z1115,z3,z5,z6]),(0,[z1116,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z65,z149,z6]),(0,[z0,z121,z1,z2,z3,z72])],[(0,[z0,z184,z115,z1,z3,z6]),(0,[z0,z1,z2,z1117,z5,z6]),(0,[z0,z1,z2,z1118,z5,z6])],[(0,[z0,z1,z133,z2,z3,z5]),(0,[z0,z1,z2,z3,z1119,z6]),(0,[z0,z1,z2,z3,z1120,z6]),(0,[z0,z1,z1121,z2,z3,z5])],[(0,[z0,z1,z1122,z2,z3,z5]),(0,[z0,z1,z2,z5,z928,z6]),(0,[z0,z1,z2,z3,z5,z893]),(0,[z0,z1123,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z1124,z3,z5,z6]),(0,[z0,z1,z7,z2,z3,z5]),(0,[z0,z813,z194,z3,z5,z6]),(0,[z0,z1,z14,z89,z3,z6])],[(0,[z0,z1,z3,z5,z119,z6]),(0,[z0,z1125,z2,z3,z5,z6]),(0,[z0,z1,z2,z120,z5,z6])],[(0,[z0,z7,z60,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1126]),(0,[z62,z41,z1,z2,z298,z5])],[(0,[z41,z0,z188,z2,z130,z5]),(0,[z0,z502,z2,z3,z5,z6]),(1,[z0,z2,z740,z5,z6]),(0,[z0,z1,z2,z3,z5,z1127]),(1,[z0,z1,z3,z5,z893]),(1,[z0,z1,z2,z149,z39])],[(0,[z0,z1,z2,z5,z6,z1128]),(0,[z0,z12,z426,z2,z5,z6]),(0,[z0,z180,z2,z3,z178,z6]),(0,[z0,z1,z2,z3,z1129,z6]),(0,[z0,z1,z2,z3,z6,z845])],[(0,[z0,z1,z1130,z2,z5,z6]),(0,[z0,z1,z1131,z2,z5,z6]),(0,[z41,z650,z1,z2,z3,z5]),(0,[z0,z111,z3,z5,z657,z6]),(0,[z0,z50,z2,z3,z5,z301]),(0,[z0,z1,z3,z5,z6,z1132])],[(0,[z0,z1,z2,z3,z5,z1133]),(0,[z446,z0,z1,z2,z3,z212]),(0,[z26,z0,z2,z228,z3,z5]),(0,[z0,z2,z3,z5,z6,z751]),(0,[z0,z1,z28,z3,z5,z893])],[(0,[z741,z1,z2,z3,z5,z6]),(0,[z109,z26,z1,z2,z3,z94]),(0,[z125,z1,z2,z3,z75,z218]),(0,[z0,z2,z228,z3,z5,z6]),(0,[z0,z1,z2,z1134,z5,z6]),(0,[z0,z121,z1,z2,z120,z72])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 524) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 524).take 531) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1055).take 144) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1199)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [524, 531, 144] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 109).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 109).take 95).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 204).take 52).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [109, 95, 52] = true :=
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

end PEqualNP.Outside.L_meta_87941

theorem PEqualNP.Outside.L_meta_87941 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264040 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264040 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87941.solve