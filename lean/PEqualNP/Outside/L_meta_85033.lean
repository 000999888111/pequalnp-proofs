import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85033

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
  Nat.testBit (3941132928 * 2 ^ 32 + 3934824960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00083b055c12daa8#64 ++ 0x00010760ab825b55#64 ++ 0xfe787f0ffc3ffffe#64 ++ 0xffcf0fe1ff87ffff#64 : BitVec 256),
   (0x96a385732dc96e62#64 ++ 0x12d470ae65b92dcc#64 ++ 0x9fa787f33fc9fe67#64 ++ 0xb3f4f0fe67f93fcc#64 : BitVec 256),
   (0x4d45d8bc36f1c781#64 ++ 0x49a8bb1786de38f0#64 ++ 0xdfc7f8fc3ff1c787#64 ++ 0x1bf8ff1f87fe38f0#64 : BitVec 256),
   (0x09f000da836c0550#64 ++ 0x013e001b506d80aa#64 ++ 0xfdf800ffc3fe07fb#64 ++ 0xdfbf001ff87fc0ff#64 : BitVec 256),
   (0x33feee0003bfb000#64 ++ 0xc67fddc00077f600#64 ++ 0x17ffff0003fff803#64 ++ 0xe2ffffe0007fff00#64 : BitVec 256),
   (0xe3ff77eff8000000#64 ++ 0x3c7feefdff000000#64 ++ 0x1bfffffffc000004#64 ++ 0x037fffffff800000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z1 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0x19f800ffc3c00001 0x033f001ff8780000

def z2 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z3 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z4 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z5 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z6 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x1bfffffffc000004 0x037fffffff800000

def z7 : W := mkw 0x08b000da814c0550 0x0116001b502980aa 0xe83800ffc00e07f8 0xdd07001ff801c0ff

def z8 : W := mkw 0x215c6a0002369000 0xc42b8d400046d200 0x0058780000360000 0x400b0f000006c000

def z9 : W := mkw 0xb7ffef732ffffe62 0xd6fffdee65ffffcc 0x9ffffff33ffffe67 0xf3fffffe67ffffcc

def z10 : W := mkw 0x0000100410000000 0x0000020082000000 0x1a40780c3c000004 0x03480f0187800000

def z11 : W := mkw 0x414550ac30000000 0x0828aa1586000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z12 : W := mkw 0x0000000000000000 0x0000000000000000 0xfc78000fc03e07fa 0xdf8f0001f807c0ff

def z13 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0x0387f8f03fc1c005 0x0070ff1e07f83800

def z14 : W := mkw 0x414540a820000000 0x0828a81504000000 0x018780f000000000 0x0030f01e00000000

def z15 : W := mkw 0xe3ff7feffc12daa8 0x3c7feffdff825b55 0xfffffffffc3ffffe 0xffffffffff87ffff

def z16 : W := mkw 0x0940009802600500 0x01280013004c00a0 0xddc000fc03f00783 0x1bb8001f807e00f0

def z17 : W := mkw 0xa2ba2743c8000000 0x345744e879000000 0x00380703c0000000 0x000700e078000000

def z18 : W := mkw 0x0950008882240110 0x012a001110448022 0x6058000cc0360198 0x4c0b00019806c033

def z19 : W := mkw 0xe2af776778000000 0x3c55eeecef000000 0x1ba7fff33c000004 0x0374fffe67800000

def z20 : W := mkw 0x12aabf055d9bfaa8 0x025557e0abb37f55 0xffffff0fffffffff 0xffffffe1ffffffff

def z21 : W := mkw 0xf3ffffeffbbfb000 0xfe7ffffdff77f600 0x1ffffffffffff807 0xe3ffffffffffff00

def z22 : W := mkw 0x414d7bad7c12daa8 0x0829af75af825b55 0xfffffffffc3ffffe 0xffffffffff87ffff

def z23 : W := mkw 0x4dfdfbffffffdff9 0x49bfbf7ffffffbff 0xffffffffffffffff 0xffffffffffffffff

def z24 : W := mkw 0x960bbf257c93faaa 0x12c177e4af927f55 0x0207ff003c01f804 0x2040ffe007803f00

def z25 : W := mkw 0xf3ffeeeaa3bfb000 0xfe7ffddd5477f600 0x17fffff003fff803 0xe2fffffe007fff00

def z26 : W := mkw 0x3bfeeeda83ffb550 0xc77fdddb507ff6aa 0xffffffffc3fffffb 0xfffffffff87fffff

def z27 : W := mkw 0x4c0110bc34404781 0x09802217868808f0 0xc80000fc3c000784 0x1900001f878000f0

def z28 : W := mkw 0x0000010148000828 0x0000002029000105 0x20000003c0000078 0x040000007800000f

def z29 : W := mkw 0x33f6c40003ad2000 0xc67ed8800075a400 0x0187800003c00001 0x0030f00000780000

def z30 : W := mkw 0x0401803024c14600 0x00803006049828c0 0x9f8780f03fc1c607 0x13f0f01e07f838c0

def z31 : W := mkw 0x960385212c816a22 0x12c070a425902d44 0x020787003c01f804 0x2040f0e007803f00

def z32 : W := mkw 0xfffffffffffff781 0xfffffffffffffef0 0xdfffffffffffff87 0xfbfffffffffffff0

def z33 : W := mkw 0x0c00881006f1c781 0x4180110200de38f0 0xc400000003f1c783 0x18800000007e38f0

def z34 : W := mkw 0x96a38d732ffffe62 0xd2d471ae65ffffcc 0x9fa787f33ffffe67 0xf3f4f0fe67ffffcc

def z35 : W := mkw 0x320eee0003bfb000 0xc641ddc00077f600 0x0607ff0003fff803 0xe0c0ffe0007fff00

def z36 : W := mkw 0xebff77fffb6c0550 0x3d7feeffff6d80aa 0xfffffffffffe07ff 0xdfffffffffffc0ff

def z37 : W := mkw 0x3bfeee1003ffb550 0xc77fddc2007ff6aa 0xf7ffff0003fffffb 0xfeffffe0007fffff

def z38 : W := mkw 0x0d40889806f1c781 0x41a8111300de38f0 0xddc000fc03f1c783 0x1bb8001f807e38f0

def z39 : W := mkw 0x0144c80002b18000 0x4028990000563000 0x17c7f80003f1c003 0x02f8ff00007e3800

def z40 : W := mkw 0x20182200c0000000 0x2403044018000000 0x00180000c0000000 0x0003000018000000

def z41 : W := mkw 0xeffffffffef1c781 0x7dffffffffde38f0 0xdffffffffff1c787 0x1bfffffffffe38f0

def z42 : W := mkw 0x0008230148000000 0x0001046029000000 0x00380703c0000000 0x000700e078000000

def z43 : W := mkw 0x97f385732fed6e62 0x12fe70ae65fdadcc 0x9fff87f33ffffe67 0xf3fff0fe67ffffcc

def z44 : W := mkw 0x08083bdfdc52dff8 0x0101077bfb8a5bff 0xfe787ffffc3ffffe 0xffcf0fffff87ffff

def z45 : W := mkw 0x080000da80400550 0x0100001b500800aa 0xe80000ffc00007f8 0x1d00001ff80000ff

def z46 : W := mkw 0x320eee000093b000 0xc641ddc000127600 0x0207ff000001f800 0x2040ffe000003f00

def z47 : W := mkw 0x92a2854309892862 0x125450a86131250c 0x17a7870303c9f863 0xa2f4f0e060793f0c

def z48 : W := mkw 0x940181732dc96e62 0x1280302e65b92dcc 0x8c0000f33fc9fe67 0xb180001e67f93fcc

def z49 : W := mkw 0x23fe660000000000 0x047fccc000000000 0x13ffff0000000000 0x027fffe000000000

def z50 : W := mkw 0xc00111eff8000000 0x3800223dff000000 0x080000fffc000004 0x0100001fff800000

def z51 : W := mkw 0x4df5d8feb7fdc7d1 0x49bebb1fd6ffb8fa 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z52 : W := mkw 0x4405d8243491c281 0x4880bb0486923850 0x0207f8003c01c004 0x0040ff0007803800

def z53 : W := mkw 0x01f000ca80000000 0x003e001950000000 0x19f800ffc0000000 0x033f001ff8000000

def z54 : W := mkw 0x0008330558000000 0x00010660ab000000 0xfe787f0ffc3e07fe 0xdfcf0fe1ff87c0ff

def z55 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x038787f03fc1f805 0x2070f0fe07f83f00

def z56 : W := mkw 0x4d4dfbbd7ef3dfa9 0x49a9bf77afde7bf5 0xffffffffffffffff 0xffffffffffffffff

def z57 : W := mkw 0x4df5d8feb7fdc7d1 0x49bebb1fd6ffb8fa 0xfffff8ffffffc7ff 0xdfffff1ffffff8ff

def z58 : W := mkw 0xdfefffff7ffbffeb 0x5bfdffffefff7ffd 0xffffffffffffffff 0xffffffffffffffff

def z59 : W := mkw 0x41f550eeb0000000 0x083eaa1dd6000000 0x1bfff8fffc000004 0x037fff1fff800000

def z60 : W := mkw 0x32aeee00019bb000 0xc655ddc000337600 0x17a7ff0003c9f803 0xa2f4ffe000793f00

def z61 : W := mkw 0xc14551eff8000000 0x3828aa3dff000000 0x1bc7f8fffc000004 0x0378ff1fff800000

def z62 : W := mkw 0xcc0111fffc404781 0x3980223fff8808f0 0xc80000fffc000784 0x1900001fff8000f0

def z63 : W := mkw 0x0008330558021828 0x00010660ab004305 0x3a787f0ffc0e387c 0xe74f0fe1ff81c70f

def z64 : W := mkw 0xb2ba2743c9082862 0x365744e87921050c 0x00380703c0083860 0xa00700e07801070c

def z65 : W := mkw 0x320eee000093b000 0xc641ddc000127600 0x167fff00003ff802 0xe2cfffe00007ff00

def z66 : W := mkw 0x0800009800400500 0x01000013000800a0 0xc80000fc00000780 0x1900001f800000f0

def z67 : W := mkw 0x4c093bbd7c52dfa9 0x09812777af8a5bf5 0xfe787ffffc3ffffe 0xffcf0fffff87ffff

def z68 : W := mkw 0x840101732c404e62 0x1080202e658809cc 0x880000f33c000664 0x1100001e678000cc

def z69 : W := mkw 0x33fee60003af3000 0xc67fdcc00075e600 0x01bf870003ce3801 0xe037f0e00079c700

def z70 : W := mkw 0xe20f77eff8000000 0x3c41eefdff000000 0x0a07fffffc000004 0x0140ffffff800000

def z71 : W := mkw 0xf3ffffeff893b000 0xfe7ffffdff127600 0x1bfffffffc01f804 0x237fffffff803f00

def z72 : W := mkw 0x00b00042810c0050 0x001600085021800a 0x20380003c00e0078 0xc40700007801c00f

def z73 : W := mkw 0x494c7a8c52329189 0x49298f518a465231 0x6058780cc0360198 0x4c0b0f019806c033

def z74 : W := mkw 0x77fffe2437bff281 0xceffffc486f7fe50 0x17ffff003ffff807 0xe2ffffe007ffff00

def z75 : W := mkw 0x9ff384faa3ed2552 0x13fe709f547da4aa 0x018780f003c00001 0x0030f01e00780000

def z76 : W := mkw 0x1c00881007f9efe3 0x4380110200ff3dfc 0xc400000003f9ffe3 0xb8800000007f3ffc

def z77 : W := mkw 0x000018041410c280 0x0000030082821850 0xde40780c3c31c786 0x1bc80f01878638f0

def z78 : W := mkw 0x0008230148021828 0x0001046029004305 0x20380703c00e3878 0xe40700e07801c70f

def z79 : W := mkw 0x96a39d773dd9eee2 0x12d473aee7bb3ddc 0xdfe7ffff3ff9ffe7 0xbbfcffffe7ff3ffc

def z80 : W := mkw 0x4d45d8bc32f18581 0x49a8bb17865e30b0 0x41c7f8fc03f00181 0x0838ff1f807e0030

def z81 : W := mkw 0x295c6a8882369110 0xc52b8d511046d222 0x6058780cc0360198 0x4c0b0f019806c033

def z82 : W := mkw 0x4545d82436b1c281 0x48a8bb0486d63850 0x17c7f8003ff1c007 0x02f8ff0007fe3800

def z83 : W := mkw 0x7fffeeb823ffb501 0xcffffdd7047ff6a0 0x17fffff003fff803 0xe2fffffe007fff00

def z84 : W := mkw 0x9ff385fbafed6f72 0x13fe70bf75fdadee 0xffff87ffffffffff 0xfffff0ffffffffff

def z85 : W := mkw 0xebff77effa240110 0x3d7feefdff448022 0x7bfffffffc36019c 0x4f7fffffff86c033

def z86 : W := mkw 0xf3ff77eff9082862 0x3e7feefdff21050c 0x1bfffffffc083864 0xa37fffffff81070c

def z87 : W := mkw 0xe3ff7feff8129000 0x3c7feffdff025200 0x1ffffffffc3ff806 0xe3ffffffff87ff00

def z88 : W := mkw 0x000833055c025aa8 0x00010660ab804b55 0xe838070ffc0e3ffc 0xfd0700e1ff81c7ff

def z89 : W := mkw 0x760ffe243493f281 0xcec1ffc486927e50 0x0207ff003c01f804 0x2040ffe007803f00

def z90 : W := mkw 0x0000100414004280 0x0000020082800850 0xc800000c3c000784 0x19000001878000f0

def z91 : W := mkw 0x96b38573adcd6e72 0x12d670ae75b9adce 0xbfbf87f3ffcffe7f 0xf7f7f0fe7ff9ffcf

def z92 : W := mkw 0xf3fff7eff9892000 0x3e7ffefdff312400 0x1fffffffffc9f807 0xa3fffffffff93f00

def z93 : W := mkw 0x82a2054308000000 0x105440a861000000 0x0020070300000000 0x000400e060000000

def z94 : W := mkw 0x0000000000000000 0x0000000000000000 0xe4000000003e07fa 0xdc8000000007c0ff

def z95 : W := mkw 0x000001010c004a20 0x0000002021800944 0x9e2007033c09fe66 0xb3c400e067813fcc

def z96 : W := mkw 0x09f83bdfdf7edff8 0x013f077bfbefdbff 0xfff87fffffffffff 0xffff0fffffffffff

def z97 : W := mkw 0xf3fff7effbad2000 0xfe7ffefdff75a400 0x1bffffffffc00005 0x037ffffffff80000

def z98 : W := mkw 0x33fee60003ad2000 0xc67fdcc00075a400 0x13ffff0003c00001 0x027fffe000780000

def z99 : W := mkw 0x33feeeca83bfb000 0xc67fddd95077f600 0x1fffffffc3fff803 0xe3fffffff87fff00

def z100 : W := mkw 0x215c7b055e36daa8 0xc42b8f60abc6db55 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z101 : W := mkw 0x32baae0003bfb000 0xc65755c00077f600 0x0438070003fff803 0xe08700e0007fff00

def z102 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0x018000f003c00001 0x0030001e00780000

def z103 : W := mkw 0x33feff055fbffaa8 0xc67fdfe0abf7ff55 0x17ffff003ffff807 0xe2ffffe007ffff00

def z104 : W := mkw 0xe3ff77effc004aa8 0x3c7feefdff800955 0xfbfffffffc0007fc 0x1f7fffffff8000ff

def z105 : W := mkw 0xe2bf7767f8000000 0x3c57eeecff000000 0x023fff03fc000004 0x0047ffe07f800000

def z106 : W := mkw 0x3bfeee8883bfb110 0xc77fddd11077f622 0x77ffff0cc3fff99b 0xeeffffe1987fff33

def z107 : W := mkw 0x1bf284da83ed2550 0x037e509b507da4aa 0xffff87ffc3fffffb 0xfffff0fff87fffff

def z108 : W := mkw 0xcd45d9ff3ef1cfe3 0x59a8bb3fe7de39fc 0xdfc7f8ff3ff1c7e7 0x1bf8ff1fe7fe38fc

def z109 : W := mkw 0x0409bb357cd3dea8 0x00813766af9a7bd5 0xffffffffffffffff 0xffffffffffffffff

def z110 : W := mkw 0x9ffbbffffffffffa 0x13ff77ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z111 : W := mkw 0x01f00000032c0000 0x003e000000658000 0x0180000003c00001 0x0030000000780000

def z112 : W := mkw 0x19f088da83ffb550 0xc33e111b507ff6aa 0xfdf800ffc3fffffb 0xffbf001ff87fffff

def z113 : W := mkw 0x0df088da87fdc7d1 0x41be111b50ffb8fa 0xfdf800ffc3ffc7fb 0xdfbf001ff87ff8ff

def z114 : W := mkw 0x82a3056328000000 0x105460ac65000000 0x1ba787f33c000004 0x0374f0fe67800000

def z115 : W := mkw 0x96a3847221c92442 0x12d4708e44392488 0x9da780f303c80663 0x93b4f01e607900cc

def z116 : W := mkw 0xdfe7c5fb2fe96f63 0x5bfcf8bf65fd2dec 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z117 : W := mkw 0xe3ff77effb2c0000 0x3c7feefdff658000 0x1ffffffffffe0007 0xc3ffffffffffc000

def z118 : W := mkw 0x494550bc32600500 0x0928aa17864c00a0 0xdfc7f8fc3ff00787 0x1bf8ff1f87fe00f0

def z119 : W := mkw 0xe7fff7fffcc14600 0x3cfffeffff9828c0 0x9fffffffffc1c607 0x13fffffffff838c0

def z120 : W := mkw 0xeffff7fffae10501 0x7dfffeffff5c20a0 0x1bffffffffc00005 0x037ffffffff80000

def z121 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x01dff80003f60001 0x403bff00007ec000

def z122 : W := mkw 0x84a101732d484e62 0x1094202e65a909cc 0x9da000f33fc80667 0x93b4001e67f900cc

def z123 : W := mkw 0x220e660000000000 0x0441ccc000000000 0x0207ff0000000000 0x0040ffe000000000

def z124 : W := mkw 0x23feee0002b18000 0x447fddc000563000 0x17ffff0003f1c003 0x02ffffe0007e3800

def z125 : W := mkw 0x0000000000000000 0x0000000000000000 0x9c20000300080662 0x93840000600100cc

def z126 : W := mkw 0x96a3847221c92442 0x12d4708e44392488 0x018780f003c00001 0x0030f01e00780000

def z127 : W := mkw 0x00a0005201480440 0x0014000a40290088 0x9da000f303c80663 0x93b4001e607900cc

def z128 : W := mkw 0x1400801005c96e62 0x0280100200b92dcc 0x8400000003c9fe63 0xb080000000793fcc

def z129 : W := mkw 0x33feff055fbffaa8 0xc67fdfe0abf7ff55 0xffffff0fffffffff 0xffffffe1ffffffff

def z130 : W := mkw 0x92a2054309082862 0x125440a86121050c 0x0020070300083860 0xa00400e06001070c

def z131 : W := mkw 0xdfe7ddff3ff9efe3 0x5bfcfbbfe7ff3dfc 0xdfe7ffff3ff9ffe7 0xbbfcffffe7ff3ffc

def z132 : W := mkw 0x0950008882240110 0x012a001110448022 0x0000000000000000 0x0000000000000000

def z133 : W := mkw 0x4d55d8bcb6f5c791 0x49aabb1796deb8f2 0xffdff8fcfff7c79f 0x5ffbff1f9ffef8f3

def z134 : W := mkw 0xb2ba2743c90e3000 0xb65744e87921c600 0x00380703c00e3800 0xe00700e07801c700

def z135 : W := mkw 0x0c00801002e10501 0x41801002005c20a0 0x0000000003c00001 0x0000000000780000

def z136 : W := mkw 0x0000100450000088 0x000002008a000011 0x6000000cc0000198 0x0c00000198000033

def z137 : W := mkw 0x000008000412daa8 0x0000010000825b55 0xe4000000003ffffa 0xfc8000000007ffff

def z138 : W := mkw 0x4944588c12308181 0x49288b1182461030 0x4040780c00300180 0x08080f0180060030

def z139 : W := mkw 0x1000880003bfb000 0xc20011000077f600 0x0400000003fff803 0xe0800000007fff00

def z140 : W := mkw 0x00082a0000129000 0x0001054000025200 0x16787f00003ff802 0xe2cf0fe00007ff00

def z141 : W := mkw 0xe3ff67ebe8000000 0x3c7fecfd7d000000 0x01bf87f3c0000000 0x0037f0fe78000000

def z142 : W := mkw 0x0008330558000000 0x00010660ab000000 0x1a787f0ffc000004 0x034f0fe1ff800000

def z143 : W := mkw 0x4d45d8bc37fdc7d1 0x49a8bb1786ffb8fa 0xffc7f8fc3fffc7ff 0xdff8ff1f87fff8ff

def z144 : W := mkw 0x96abbf777ddbfeea 0x12d577eeefbb7fdd 0xffffffffffffffff 0xffffffffffffffff

def z145 : W := mkw 0x7ffffefeb7fff7d1 0xcfffffdfd6fffefa 0xffffffffffffffff 0xffffffffffffffff

def z146 : W := mkw 0x08000010036c0550 0x01000002006d80aa 0xe400000003fe07fb 0xdc800000007fc0ff

def z147 : W := mkw 0xe20f772578000000 0x3c41eee4af000000 0x0207ff003c000004 0x0040ffe007800000

def z148 : W := mkw 0xef4fffbd7ef1c781 0x7de9fff7afde38f0 0xdfc7fffc3ff1c787 0x1bf8ffff87fe38f0

def z149 : W := mkw 0x32ba2600010e3000 0x865744c00021c600 0x00380700000e3800 0xe00700e00001c700

def z150 : W := mkw 0xa3ff676328000000 0x147fecec65000000 0x1bfffff33c000004 0x037ffffe67800000

def z151 : W := mkw 0x315cea0003bfb000 0xc62b9d400077f600 0x0458780003fff803 0xe08b0f00007fff00

def z152 : W := mkw 0x01f000da81480440 0x003e001b50290088 0x9df800ffc3c80663 0x93bf001ff87900cc

def z153 : W := mkw 0x00083a045412daa8 0x000107408a825b55 0xe458780cc03ffffa 0xfc8b0f019807ffff

def z154 : W := mkw 0x0940189c1670c780 0x0128031382ce18f0 0xdfc078fc3ff1c787 0x1bf80f1f87fe38f0

def z155 : W := mkw 0xe3ff76eef0000000 0x3c7feeddde000000 0x01dff8fcc0000000 0x003bff1f98000000

def z156 : W := mkw 0xf3ff77eff90e3000 0xbe7feefdff21c600 0x1bfffffffc0e3804 0xe37fffffff81c700

def z157 : W := mkw 0x9ff385fbafed6f72 0x13fe70bf75fdadee 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z158 : W := mkw 0x01f00000032c0000 0x003e000000658000 0x15f8000003fe0003 0xc2bf0000007fc000

def z159 : W := mkw 0x96a385632d896a62 0x12d470ac65b12d4c 0x022787033c09f864 0xa044f0e067813f0c

def z160 : W := mkw 0x0545c83026f1c600 0x40a8b90604de38c0 0x9fc7f8f03ff1c607 0x13f8ff1e07fe38c0

def z161 : W := mkw 0x4df5c0faa3ed0551 0x49beb81f547da0aa 0x018780f003c00001 0x0030f01e00780000

def z162 : W := mkw 0xf3ffff257bbfb000 0xfe7fffe4af77f600 0x17ffff003ffff807 0xe2ffffe007ffff00

def z163 : W := mkw 0x1144c80003bfb000 0xc22899000077f600 0x17c7f80003fff803 0xe2f8ff00007fff00

def z164 : W := mkw 0x0940009802600500 0x01280013004c00a0 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z165 : W := mkw 0x0c08bb155ef3dfa9 0x41811762abde7bf5 0xfe787f0fffffffff 0xffcf0fe1ffffffff

def z166 : W := mkw 0x96a3847225c96e62 0x12d4708e44b92dcc 0x858780f003c9fe63 0xb0b0f01e00793fcc

def z167 : W := mkw 0x23fe66ca80000000 0x047fccd950000000 0x1bffffffc0000000 0x037ffffff8000000

def z168 : W := mkw 0x0401003024404600 0x00802006048808c0 0x880000f03c000604 0x1100001e078000c0

def z169 : W := mkw 0x23fe7f055c12daa8 0x047fcfe0ab825b55 0xffffff0ffc3ffffe 0xffffffe1ff87ffff

def z170 : W := mkw 0x960385312dc96e62 0x12c070a625b92dcc 0x860787003fc9fe67 0xb0c0f0e007f93fcc

def z171 : W := mkw 0xdff7ddffbffdeff3 0x5bfefbbff7ffbdfe 0xffffffffffffffff 0xffffffffffffffff

def z172 : W := mkw 0xc3e755ef38000000 0x187ceabde7000000 0x1be7ffff3c000004 0x037cffffe7800000

def z173 : W := mkw 0xf60ff7257c816a22 0x3ec1fee4af902d44 0x0207ff003c01f804 0x2040ffe007803f00

def z174 : W := mkw 0xebf744faa36c0550 0x3d7ee89f546d80aa 0xfdff80ffc3fe07fb 0xdfbff01ff87fc0ff

def z175 : W := mkw 0x4c05d8bc34d1c781 0x4980bb17869a38f0 0xca07f8fc3c01c784 0x1940ff1f878038f0

def z176 : W := mkw 0x014cfb055eb3daa8 0x40299f60abd67b55 0xffffff0fffffffff 0xffffffe1ffffffff

def z177 : W := mkw 0x3206c40000812000 0xc640d88000102400 0x0007800000000000 0x0000f00000000000

def z178 : W := mkw 0x0000010108000000 0x0000002021000000 0x1a2007033c000004 0x034400e067800000

def z179 : W := mkw 0x33f6cc0003bfb000 0xc67ed9800077f600 0x0587800003fff803 0xe0b0f000007fff00

def z180 : W := mkw 0x12a2840001892000 0x0254508000312400 0x17a7870003c9f803 0xa2f4f0e000793f00

def z181 : W := mkw 0x16a3843025c96600 0x02d4708604b92cc0 0x9fa787f03fc9fe07 0xb3f4f0fe07f93fc0

def z182 : W := mkw 0x1400881007fffe62 0xc280110200ffffcc 0x8400000003fffe63 0xf0800000007fffcc

def z183 : W := mkw 0x615d72acf0000000 0x2c2bae559e000000 0x1bdff8fcfc000004 0x037bff1f9f800000

def z184 : W := mkw 0x3bf6c4da83ed2550 0xc77ed89b507da4aa 0xfdff80ffc3fe07fb 0xdfbff01ff87fc0ff

def z185 : W := mkw 0x1008aa0003bfb000 0xc20115400077f600 0x16787f0003fff803 0xe2cf0fe0007fff00

def z186 : W := mkw 0x6ffffebc36f1c781 0x4dffffd786de38f0 0xdffffffc3ff1c787 0x1bffffff87fe38f0

def z187 : W := mkw 0x32baa600018f3000 0x865754c00031e600 0x17bf870003cff803 0xe2f7f0e00079ff00

def z188 : W := mkw 0x09f00098036c0500 0x013e0013006d80a0 0xddf800fc03fe0783 0xdbbf001f807fc0f0

def z189 : W := mkw 0x08b00052836c0550 0x0116000a506d80aa 0xe4380003c3fe07fb 0xdc870000787fc0ff

def z190 : W := mkw 0x33fee60001892000 0x067fdcc000312400 0x17ffff0003c9f803 0xa2ffffe000793f00

def z191 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0x02007f003c01f804 0x20400fe007803f00

def z192 : W := mkw 0x4d4110bc36604781 0x09a8221786cc08f0 0xddc000fc3ff00787 0x1bb8001f87fe00f0

def z193 : W := mkw 0x615c7a8cd2369000 0xec2b8f519a46d200 0x0058780cc0360000 0x400b0f019806c000

def z194 : W := mkw 0x000011055c004aa8 0x00000220ab800955 0xe800000ffc0007fc 0x1d000001ff8000ff

def z195 : W := mkw 0x00082b010c12da20 0x0001056021825b44 0x9e787f033c3ffe66 0xf3cf0fe06787ffcc

def z196 : W := mkw 0x00000000032c0000 0x0000000000658000 0x0400000003fe0003 0xc0800000007fc000

def z197 : W := mkw 0x33fa2600032e3000 0x867f44c00065c600 0x15f8070003fe3803 0xe2bf00e0007fc700

def z198 : W := mkw 0xf7fff7effc816a22 0x3efffefdff902d44 0x1bfffffffc01f804 0x237fffffff803f00

def z199 : W := mkw 0x37ffee3027fff600 0xc6fffdc604fffec0 0x9ffffff03ffffe07 0xf3fffffe07ffffc0

def z200 : W := mkw 0x7ffffebc37fff781 0xcfffffd786fffef0 0xdffffffc3fffff87 0xfbffffff87fffff0

def z201 : W := mkw 0x2018220000061000 0x840304400000c200 0x0018000000060000 0x400300000000c000

def z202 : W := mkw 0x09f000ca82240110 0x013e001950448022 0x79f800ffc0360198 0x4f3f001ff806c033

def z203 : W := mkw 0x33f6cc0003bda000 0xc67ed9800077b400 0x17c7f80003f1c003 0x02f8ff00007e3800

def z204 : W := mkw 0x4944408802200101 0x4928881100440020 0x0000000000000000 0x0000000000000000

def z205 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0x62587f0cfc37f99c 0x6c4b0fe19f86ff33

def z206 : W := mkw 0xb2ba2743090e3862 0x965744e86121c70c 0x00380703000e3860 0xe00700e06001c70c

def z207 : W := mkw 0x215c620000000000 0x042b8c4000000000 0x0058780000000000 0x000b0f0000000000

def z208 : W := mkw 0x4d45c0b822e10501 0x49a8b817045c20a0 0x018780f003c00001 0x0030f01e00780000

def z209 : W := mkw 0x00083a0450129088 0x000107408a025211 0x6058780cc0360198 0x4c0b0f019806c033

def z210 : W := mkw 0x4401102434004281 0x0880220486800850 0x000000003c000004 0x0000000007800000

def z211 : W := mkw 0xcc0111ff3c404fe3 0x1980223fe78809fc 0xc80000ff3c0007e4 0x1900001fe78000fc

def z212 : W := mkw 0x92aa3f475d1afaea 0x125547e8eba35f5d 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z213 : W := mkw 0x695c728cd2240110 0x2d2b8e519a448022 0x6058780cc0360198 0x4c0b0f019806c033

def z214 : W := mkw 0xe3fe77cfd8000000 0x3c7fcef9fb000000 0x00787f0fc0000000 0x000f0fe1f8000000

def z215 : W := mkw 0x01f000ca80000000 0x003e001950000000 0x018000f000000000 0x0030001e00000000

def z216 : W := mkw 0x1400881005dbfeea 0x0280110200bb7fdd 0xe400000003fffffb 0xfc800000007fffff

def z217 : W := mkw 0x4df5d8bc37fdc781 0x49bebb1786ffb8f0 0xdffff8fc3fffc787 0xdbffff1f87fff8f0

def z218 : W := mkw 0x615c728cd0000000 0x2c2b8e519a000000 0x0058780cc0000000 0x000b0f0198000000

def z219 : W := mkw 0x08000810077edff8 0x0100010200efdbff 0xe400000003fffffb 0xfc800000007fffff

def z220 : W := mkw 0x040181312cc14e20 0x00803026259829c4 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z221 : W := mkw 0xe3f754eeb0000000 0x3c7eea9dd6000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z222 : W := mkw 0x0800001002600500 0x01000002004c00a0 0xc400000003f00783 0x18800000007e00f0

def z223 : W := mkw 0x014cea0002b39000 0x40299d4000567200 0x17ffff0003fff803 0xe2ffffe0007fff00

def z224 : W := mkw 0x09f823dbcb6e1d78 0x013f047b796dc3af 0xfdf807ffc3fe3ffb 0xffbf00fff87fc7ff

def z225 : W := mkw 0x0d4180b826e14700 0x01a8301704dc28e0 0xdfc780fc3ff1c787 0x1bf8f01f87fe38f0

def z226 : W := mkw 0x16a2841005c96e62 0x02d4508200b92dcc 0x97a7870003c9fe63 0xb2f4f0e000793fcc

def z227 : W := mkw 0x14a0805205c96e62 0x0294100a40b92dcc 0x9da000f303c9fe63 0xb3b4001e60793fcc

def z228 : W := mkw 0x4145d8ac32b18000 0x4828bb1586563000 0x1fc7f8fc3ff1c007 0x03f8ff1f87fe3800

def z229 : W := mkw 0x92a3056329082862 0x125460ac6521050c 0x1ba787f33c083864 0xa374f0fe6781070c

def z230 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0x61d800fcc3f60199 0x4c3b001f987ec033

def z231 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0x1a787f0ffc01f804 0x234f0fe1ff803f00

def z232 : W := mkw 0xeff7c4faa2e10501 0x7dfef89f545c20a0 0x018780f003c00001 0x0030f01e00780000

def z233 : W := mkw 0x3bfeeeda83ffb550 0xc77fdddb507ff6aa 0x17fffff003fff803 0xe2fffffe007fff00

def z234 : W := mkw 0x33fefe0417bff280 0xc67fdfc082f7fe50 0xdfffff0c3fffff87 0xfbffffe187fffff0

def z235 : W := mkw 0xa3fe6743c8000000 0x347fcce879000000 0x13ffff03c0000000 0x027fffe078000000

def z236 : W := mkw 0xe207442020000000 0x3c40e88404000000 0x0007800000000000 0x0000f00000000000

def z237 : W := mkw 0x0000080000108000 0x0000010000021000 0x164078000031c002 0x02c80f0000063800

def z238 : W := mkw 0x01f4c80003bd8000 0x403e99000077b000 0x17fff80003ffc003 0xc2ffff00007ff800

def z239 : W := mkw 0x09e000da03680540 0x013c001b406d00a8 0xdde000ff03f807e3 0x9bbc001fe07f00fc

def z240 : W := mkw 0x23f6440000000000 0x047ec88000000000 0x0187800000000000 0x0030f00000000000

def z241 : W := mkw 0x414d73ad78000000 0x0829ae75af000000 0x1bfffffffc000004 0x037fffffff800000

def z242 : W := mkw 0x96a385212d896a22 0x12d470a425b12d44 0x17a787003fc9f807 0xa2f4f0e007f93f00

def z243 : W := mkw 0x4954588c92348191 0x492a8b1192469032 0x6058780cc0360198 0x4c0b0f019806c033

def z244 : W := mkw 0x09f018de977cc7d0 0x013e031bd2ef98fa 0xfff878ffffffc7ff 0xdfff0f1ffffff8ff

def z245 : W := mkw 0x12aaae00019bb000 0x025555c000337600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z246 : W := mkw 0x4d45c0b826e14701 0x49a8b81704dc28e0 0x9f8780f03fc1c607 0x13f0f01e07f838c0

def z247 : W := mkw 0x440dfb257c93daa9 0x4881bf64af927b55 0xfe7fff0ffc3ffffe 0xffcfffe1ff87ffff

def z248 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0xffff87ffffffffff 0xfffff0ffffffffff

def z249 : W := mkw 0x00b00000010c0000 0x0016000000218000 0x00380000000e0000 0xc00700000001c000

def z250 : W := mkw 0x33feee5203ffb440 0xc67fddca407ff688 0x9ffffff303fffe63 0xf3fffffe607fffcc

def z251 : W := mkw 0xeffffffffef3dfa9 0x7dffffffffde7bf5 0xffffffffffffffff 0xffffffffffffffff

def z252 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0xddc000fc03f00783 0x1bb8001f807e00f0

def z253 : W := mkw 0x92a205430d086a62 0x125440a861a10d4c 0x9e2007033c09fe66 0xb3c400e067813fcc

def z254 : W := mkw 0x335eee0002b7b000 0xc66bddc00056f600 0x025fff000037f800 0x604bffe00006ff00

def z255 : W := mkw 0x0800008880000110 0x0100001110000022 0x6000000cc0000198 0x0c00000198000033

def z256 : W := mkw 0x000008000412daa8 0x0000010000825b55 0x000000000001f800 0x2000000000003f00

def z257 : W := mkw 0x0150008880000000 0x002a001110000000 0x0058000cc0000000 0x000b000198000000

def z258 : W := mkw 0x13e6cc0003b9a000 0x427cd98000773400 0x17e7ff0003f9f803 0xa2fcffe0007f3f00

def z259 : W := mkw 0x00082b014c12daa8 0x0001056029825b55 0xe4380703c03ffffa 0xfc8700e07807ffff

def z260 : W := mkw 0x09400098036c0550 0x01280013006d80aa 0xfdc000fc03fe07fb 0xdfb8001f807fc0ff

def z261 : W := mkw 0x000018041412daa8 0x0000030082825b55 0xfe40780c3c3ffffe 0xffc80f018787ffff

def z262 : W := mkw 0xe20f7f257c12daa8 0x3c41efe4af825b55 0xfe7fff0ffc3ffffe 0xffcfffe1ff87ffff

def z263 : W := mkw 0xe3ff66eaa0000000 0x3c7fecdd54000000 0x13fffff000000000 0x027ffffe00000000

def z264 : W := mkw 0x4405d83434d1c681 0x4880bb06869a38d0 0x9f87f8f03fc1c607 0x13f0ff1e07f838c0

def z265 : W := mkw 0x4405d8243491c281 0x4880bb0486923850 0xde47f80c3c31c786 0x1bc8ff01878638f0

def z266 : W := mkw 0x4c0111bd7c404fa9 0x09802237af8809f5 0xe80000fffc0007fc 0x1d00001fff8000ff

def z267 : W := mkw 0x0c00881006f3dfa9 0x4180110200de7bf5 0xe400000003fffffb 0xfc800000007fffff

def z268 : W := mkw 0x4d45d8bc36f3dfa9 0x49a8bb1786de7bf5 0xffc7f8fc3fffffff 0xfff8ff1f87ffffff

def z269 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0xde407f0c3c31ff86 0x3bc80fe187863ff0

def z270 : W := mkw 0x00083a041412d280 0x0001074082825a50 0xde787f0c3c3fff86 0xfbcf0fe18787fff0

def z271 : W := mkw 0x1c00881007fff781 0xc380110200fffef0 0xc400000003ffff83 0xf8800000007ffff0

def z272 : W := mkw 0x23fe6e0002369000 0xc47fcdc00046d200 0x13ffff0000360000 0x427fffe00006c000

def z273 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x0387ff0003c1f801 0x2070ffe000783f00

def z274 : W := mkw 0x09f82ada837e9550 0x013f055b506fd2aa 0xfff87fffc3fffffb 0xffff0ffff87fffff

def z275 : W := mkw 0x5fe7dcbc37f9e781 0x4bfcfb9786ff3cf0 0xdfe7fffc3ff9ff87 0xbbfcffff87ff3ff0

def z276 : W := mkw 0x494558ac32308181 0x4928ab1586461030 0x5bc7f8fc3c300184 0x0b78ff1f87860030

def z277 : W := mkw 0x4d4558bc3670c781 0x49a8ab1786ce18f0 0xc84078fc3c300784 0x19080f1f878600f0

def z278 : W := mkw 0x3bfeffdfdffffff8 0xc77fdffbfbffffff 0xffffffffffffffff 0xffffffffffffffff

def z279 : W := mkw 0xc001112578000000 0x38002224af000000 0x000000003c000004 0x0000000007800000

def z280 : W := mkw 0x1000800003ad2000 0xc20010000075a400 0x0000000003c00001 0x0000000000780000

def z281 : W := mkw 0x0944c89802f18500 0x41289913005e30a0 0xdfc7f8fc03f1c783 0x1bf8ff1f807e38f0

def z282 : W := mkw 0x0000004280000050 0x000000085000000a 0x20000003c0000078 0x040000007800000f

def z283 : W := mkw 0x8001016328000000 0x1000202c65000000 0x080000f33c000004 0x0100001e67800000

def z284 : W := mkw 0x9ea38d732ff9efe3 0x53d471ae65ff3dfc 0xdfa787f33ff9ffe7 0xbbf4f0fe67ff3ffc

def z285 : W := mkw 0x0008330558000000 0x00010660ab000000 0x02007f003c000004 0x00400fe007800000

def z286 : W := mkw 0x4d45c8b822f18501 0x49a8b917045e30a0 0x17c7f8f003f1c003 0x02f8ff1e007e3800

def z287 : W := mkw 0x1800881003ffb550 0xc3001102007ff6aa 0xe400000003fffffb 0xfc800000007fffff

def z288 : W := mkw 0x84093b777c52deea 0x1081276eef8a5bdd 0xfe787ffffc3ffffe 0xffcf0fffff87ffff

def z289 : W := mkw 0xdf47ddbd3ef1efa3 0x5be8fbb7a7de3df4 0xdfc7fffc3ff1ff87 0x3bf8ffff87fe3ff0

def z290 : W := mkw 0x000008000410c280 0x0000010000821850 0xc40000000031c782 0x18800000000638f0

def z291 : W := mkw 0x01f82a00033e9000 0x003f05400067d200 0x17f87f0003fff803 0xe2ff0fe0007fff00

def z292 : W := mkw 0xe20f772578000000 0x3c41eee4af000000 0x1a7fff0ffc000004 0x034fffe1ff800000

def z293 : W := mkw 0x92aa2743490a386a 0x125544e86921470d 0x20380703c00e3878 0xe40700e07801c70f

def z294 : W := mkw 0xdfe7dcfe37f9e7c3 0x5bfcfb9fc6ff3cf8 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z295 : W := mkw 0x4d45d0bc32e10501 0x49a8ba17865c20a0 0x1bc7f8fc3fc00005 0x0378ff1f87f80000

def z296 : W := mkw 0x0008220000000000 0x0001044000000000 0x12787f0000000000 0x024f0fe000000000

def z297 : W := mkw 0x215c6a0002369000 0xc42b8d400046d200 0x16787f00003ff802 0xe2cf0fe00007ff00

def z298 : W := mkw 0x13f2840003ad2000 0x027e50800075a400 0x17ff870003fff803 0xe2fff0e0007fff00

def z299 : W := mkw 0x095000da82640550 0x012a001b504c80aa 0xe85800ffc03607f8 0x5d0b001ff806c0ff

def z300 : W := mkw 0xa3fa27cbc8000000 0x347f44f979000000 0x19f807ffc0000000 0x033f00fff8000000

def z301 : W := mkw 0x4df5d8feb6f1c781 0x49bebb1fd6de38f0 0xdffff8fffff1c787 0x1bffff1ffffe38f0

def z302 : W := mkw 0x97f385fbadc96e62 0x12fe70bf75b92dcc 0x9fff87ffffc9fe67 0xb3fff0fffff93fcc

def z303 : W := mkw 0x11f0880003bfb000 0xc23e11000077f600 0x15f8000003fff803 0xe2bf0000007fff00

def z304 : W := mkw 0x000823014c025a28 0x0001046029804b45 0xbe380703fc0ffe7e 0xf7c700e07f81ffcf

def z305 : W := mkw 0x0144400000000000 0x0028880000000000 0x13c7f80000000000 0x0278ff0000000000

def z306 : W := mkw 0x1400801001c92442 0x0280100200392488 0x0000000003c00001 0x0000000000780000

def z307 : W := mkw 0xb6afef732ddbfe62 0xd6d5fdee65bb7fcc 0x9fa7fff33fc9fe67 0xb3f4fffe67f93fcc

def z308 : W := mkw 0x92a2044201082042 0x1254408840210408 0x0000000000000000 0x0000000000000000

def z309 : W := mkw 0x00083a0450129088 0x000107408a025211 0xfc78780fc03e07fa 0xdf8f0f01f807c0ff

def z310 : W := mkw 0x00083a0450129088 0x000107408a025211 0x76787f0cc03ff99a 0xeecf0fe19807ff33

def z311 : W := mkw 0xe3ff77eff8021828 0x3c7feefdff004305 0x3bfffffffc0e387c 0xe77fffffff81c70f

def z312 : W := mkw 0xb7ffe7732dc96e62 0x16fffcee65b92dcc 0x9ffffff33fc9fe67 0xb3fffffe67f93fcc

def z313 : W := mkw 0x9ea385732fed6f72 0x13d470ae65fdadee 0xffa787f33fffffff 0xfff4f0fe67ffffff

def z314 : W := mkw 0x09f000da80400550 0x013e001b500800aa 0xf9f800ffc00007f8 0x1f3f001ff80000ff

def z315 : W := mkw 0xe3ff7feffc12daa8 0x3c7feffdff825b55 0x1bfffffffc01f804 0x237fffffff803f00

def z316 : W := mkw 0x00000000010c0050 0x000000000021800a 0x20000000000e0078 0xc40000000001c00f

def z317 : W := mkw 0x09f000ca832c0150 0x013e00195065802a 0x6078000fc03e01f8 0xcc0f0001f807c03f

def z318 : W := mkw 0x000019051c10caa0 0x00000320a3821954 0xde607f0f3c39ffe6 0xbbcc0fe1e7873ffc

def z319 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x898780f33fc00665 0x1130f01e67f800cc

def z320 : W := mkw 0x4c0118bc3450c781 0x09802317868a18f0 0xde4078fc3c31c786 0x1bc80f1f878638f0

def z321 : W := mkw 0x4545d0bc34c14600 0x08a8ba17869828c0 0x9fc7f8fc3fc1c607 0x13f8ff1f87f838c0

def z322 : W := mkw 0x96a395777dc96eea 0x12d472aeefb92ddd 0xffa787ffffc9ffff 0xbff4f0fffff93fff

def z323 : W := mkw 0x840101732c404e62 0x1080202e658809cc 0x9e2007f33c09fe66 0xb3c400fe67813fcc

def z324 : W := mkw 0xeffffffffffdc7d1 0x7dffffffffffb8fa 0xffffffffffffc7ff 0xdffffffffffff8ff

def z325 : W := mkw 0x0c00001004404781 0x01800002008808f0 0xc000000000000780 0x18000000000000f0

def z326 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0x15f800f003fe0003 0xc2bf001e007fc000

def z327 : W := mkw 0x4c05d83436f1c781 0x4980bb0686de38f0 0xc607f8003ff1c787 0x18c0ff0007fe38f0

def z328 : W := mkw 0x63ff76ac30000000 0x0c7feed586000000 0x1bfffffc3c000004 0x037fffff87800000

def z329 : W := mkw 0x0000000000000000 0x0000000000000000 0x6058000cc0360198 0x4c0b00019806c033

def z330 : W := mkw 0x440dfb257c93daa9 0x4881bf64af927b55 0x0207ff003c01f804 0x2040ffe007803f00

def z331 : W := mkw 0x0000080002369000 0xc00001000046d200 0x0000000000360000 0x400000000006c000

def z332 : W := mkw 0x49f550feb36c0550 0x093eaa1fd66d80aa 0xfffff8fffffe07ff 0xdfffff1fffffc0ff

def z333 : W := mkw 0x33fe6600010e3000 0x867fccc00021c600 0x13ffff00000e3800 0xe27fffe00001c700

def z334 : W := mkw 0xf7f7c4faa1c92442 0x3efef89f54392488 0x018780f003c00001 0x0030f01e00780000

def z335 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z336 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0xffffff0fc3fffffb 0xffffffe1f87fffff

def z337 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x0387fff03c000004 0x0070fffe07800000

def z338 : W := mkw 0x4d45c0b822e10501 0x49a8b817045c20a0 0xddc780fc03f00783 0x1bb8f01f807e00f0

def z339 : W := mkw 0x08000010036c0550 0x01000002006d80aa 0x0000000003c00001 0x0000000000780000

def z340 : W := mkw 0x0401983434d1c680 0x00803306869a38d0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z341 : W := mkw 0x080000da836c0550 0x0100001b506d80aa 0xec0000ffc3fe07fb 0xdd80001ff87fc0ff

def z342 : W := mkw 0x12a2840001892000 0x0254508000312400 0x0187800003c00001 0x0030f00000780000

def z343 : W := mkw 0x200c6a0000129000 0xc4018d4000025200 0x0000780000000000 0x00000f0000000000

def z344 : W := mkw 0x4144508c10000000 0x08288a1182000000 0x0040780c00000000 0x00080f0180000000

def z345 : W := mkw 0x0950009882640510 0x012a0013104c80a2 0xfdd800fcc3f6079b 0x5fbb001f987ec0f3

def z346 : W := mkw 0x96abb7777dc96e62 0x12d576eeefb92dcc 0x9fffffffffc9fe67 0xb3fffffffff93fcc

def z347 : W := mkw 0x334eee0002b3b000 0xc669ddc000567600 0x17c7ff0003f1f803 0x22f8ffe0007e3f00

def z348 : W := mkw 0x600c720450000000 0x2c018e408a000000 0x0000780000000000 0x00000f0000000000

def z349 : W := mkw 0xd6a395fffdc96e62 0x3ad472bfffb92dcc 0x9fa787ffffc9fe67 0xb3f4f0fffff93fcc

def z350 : W := mkw 0xf7fff7fffdc96e62 0x3efffeffffb92dcc 0x9fffffffffc9fe67 0xb3fffffffff93fcc

def z351 : W := mkw 0x0940008802200100 0x0128001100440020 0x4040000c00300180 0x0808000180060030

def z352 : W := mkw 0x0c00881007fdc7d1 0x4180110200ffb8fa 0xe400000003ffc7fb 0xdc800000007ff8ff

def z353 : W := mkw 0x4005502430000000 0x0800aa0486000000 0x0207f8003c000004 0x0040ff0007800000

def z354 : W := mkw 0x0140008800000000 0x0028001100000000 0x19c000fc00000000 0x0338001f80000000

def z355 : W := mkw 0x01f000ca810c0050 0x003e00195021800a 0x39f800ffc00e0078 0xc73f001ff801c00f

def z356 : W := mkw 0x0000110558000000 0x00000220ab000000 0x0800000ffc000004 0x01000001ff800000

def z357 : W := mkw 0x01f83b055f3edaa8 0x003f0760abe7db55 0xfff87f0fffffffff 0xffff0fe1ffffffff

def z358 : W := mkw 0x4405c02020810001 0x4880b80404102000 0x0007800000000000 0x0000f00000000000

def z359 : W := mkw 0xf7fffffffddbfeea 0x3effffffffbb7fdd 0xffffffffffffffff 0xffffffffffffffff

def z360 : W := mkw 0x23fe6e0000129000 0x047fcdc000025200 0x17ffff00003ff802 0xe2ffffe00007ff00

def z361 : W := mkw 0x08a000da81480550 0x0114001b502900aa 0xfda000ffc3c807fb 0x9fb4001ff87900ff

def z362 : W := mkw 0x0000000000000000 0x0000000000000000 0x1878000fc0000000 0x030f0001f8000000

def z363 : W := mkw 0x000000ca80000000 0x0000001950000000 0x080000ffc0000000 0x0100001ff8000000

def z364 : W := mkw 0x12a2845201c92440 0x0254508a40392488 0x9fa787f303c9fe63 0xb3f4f0fe60793fcc

def z365 : W := mkw 0xfbfffffffbffb550 0xff7fffffff7ff6aa 0xffffffffffffffff 0xffffffffffffffff

def z366 : W := mkw 0x09f00088832c0110 0x013e001110658022 0x75f8000cc3fe019b 0xcebf0001987fc033

def z367 : W := mkw 0x1000800001892000 0x0200100000312400 0x0400000003c9f803 0xa080000000793f00

def z368 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xfffff8ffffffc7ff 0xdfffff1ffffff8ff

def z369 : W := mkw 0xe3f744eaa0000000 0x3c7ee89d54000000 0x018780f000000000 0x0030f01e00000000

def z370 : W := mkw 0x320a260000023000 0x864144c000004600 0x0000070000003800 0x200000e000000700

def z371 : W := mkw 0x09583b8dde36dbb8 0x012b0771bbc6db77 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z372 : W := mkw 0x4944589c12708581 0x49288b13824e10b0 0xddc078fc03f00783 0x1bb80f1f807e00f0

def z373 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0xea007f0ffc01fffc 0x3d400fe1ff803fff

def z374 : W := mkw 0x8000014308000862 0x100000286100010c 0x0000000300000060 0x000000006000000c

def z375 : W := mkw 0x49f458de937c85d1 0x493e8b1bd26f90ba 0xfdf878ffc3fe07fb 0xdfbf0f1ff87fc0ff

def z376 : W := mkw 0x4c0110feb44047d1 0x0980221fd68808fa 0xe80000fffc0007fc 0x1d00001fff8000ff

def z377 : W := mkw 0x33f6c40003ad2000 0xc67ed8800075a400 0x17a7870003c9f803 0xa2f4f0e000793f00

def z378 : W := mkw 0x01f00052036c0440 0x003e000a406d8088 0x9df800f303fe0663 0xd3bf001e607fc0cc

def z379 : W := mkw 0x4004580410108081 0x48008b0082021010 0x0000780000000000 0x00000f0000000000

def z380 : W := mkw 0x8401007220400442 0x1080200e44080088 0x000000f000000000 0x0000001e00000000

def z381 : W := mkw 0x0000000000021828 0x0000000000004305 0x20000000000e3878 0xe40000000001c70f

def z382 : W := mkw 0x82ab376778000000 0x105566ecef000000 0x1bfffffffc000004 0x037fffffff800000

def z383 : W := mkw 0x615c738dd8000000 0x2c2b8e71bb000000 0x1a787f0ffc000004 0x034f0fe1ff800000

def z384 : W := mkw 0x00a0004200000000 0x0014000840000000 0x19a000f300000000 0x0334001e60000000

def z385 : W := mkw 0x0000080000129088 0x0000010000025211 0x6000000000360198 0x4c0000000006c033

def z386 : W := mkw 0xe2bb37eff8000000 0x3c5766fdff000000 0x083807fffc000004 0x010700ffff800000

def z387 : W := mkw 0x2154400002240000 0xc42a880000448000 0x0000000000000000 0x0000000000000000

def z388 : W := mkw 0xb3feef43cbbfb000 0xf67fdde87977f600 0x17ffff03c3fff803 0xe2ffffe0787fff00

def z389 : W := mkw 0x69fc72ded36c0550 0x2d3f8e5bda6d80aa 0xfdf878ffc3fe07fb 0xdfbf0f1ff87fc0ff

def z390 : W := mkw 0x0008230148021828 0x0001046029004305 0x0000070000003800 0x200000e000000700

def z391 : W := mkw 0x0008220000021000 0x0001044000004200 0x00380700000e3800 0xe00700e00001c700

def z392 : W := mkw 0x0008230148021828 0x0001046029004305 0xfc78070fc03e3ffa 0xff8f00e1f807c7ff

def z393 : W := mkw 0x4de5d8fe37f9c7c1 0x49bcbb1fc6ff38f8 0xdfe7f8ff3ff9c7e7 0x9bfcff1fe7ff38fc

def z394 : W := mkw 0xb60fef212c93fa22 0xd6c1fde425927f44 0x0207ff003c01f804 0x2040ffe007803f00

def z395 : W := mkw 0x4c0198bc36f1c781 0x4980331786de38f0 0xcc0000fc3ff1c787 0x1980001f87fe38f0

def z396 : W := mkw 0x1401803025c96e62 0x0280300604b92dcc 0x9f8780f03fc9fe67 0xb3f0f01e07f93fcc

def z397 : W := mkw 0x4c0100b820400501 0x09802017040800a0 0x000000f000000000 0x0000001e00000000

def z398 : W := mkw 0xd7e7d5ff3dc96e62 0x1afcfabfe7b92dcc 0x9fe7ffff3fc9fe67 0xb3fcffffe7f93fcc

def z399 : W := mkw 0x040088000491c281 0x4080110000923850 0x000000000001c000 0x0000000000003800

def z400 : W := mkw 0x01f00000032c0000 0x003e000000658000 0xfdf8000fc3fe07fb 0xdfbf0001f87fc0ff

def z401 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0xe58000f003fe07fb 0xdcb0001e007fc0ff

def z402 : W := mkw 0x33feee0007bffaa8 0xc67fddc000f7ff55 0xf7ffff0003fffffb 0xfeffffe0007fffff

def z403 : W := mkw 0x400110ac30000000 0x0800221586000000 0x080000fc3c000004 0x0100001f87800000

def z404 : W := mkw 0xa2bb2763e8000000 0x345764ec7d000000 0x1bbf87f3fc000004 0x0377f0fe7f800000

def z405 : W := mkw 0x00a0005201480440 0x0014000a40290088 0x018000f003c00001 0x0030001e00780000

def z406 : W := mkw 0x33fefe0453bfb088 0xc67fdfc08a77f611 0x77ffff0cc3fff99b 0xeeffffe1987fff33

def z407 : W := mkw 0xe3ff77eff90c0050 0x3c7feefdff21800a 0x3bfffffffc0e007c 0xc77fffffff81c00f

def z408 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0xe858780ffc3607fc 0x5d0b0f01ff86c0ff

def z409 : W := mkw 0xc40111fffc404e62 0x3880223fff8809cc 0x880000fffc000664 0x1100001fff8000cc

def z410 : W := mkw 0x37feee1007fffe62 0xc6ffddc200ffffcc 0x97ffff0003fffe63 0xf2ffffe0007fffcc

def z411 : W := mkw 0x97e7cd732ff9ee62 0x52fcf9ae65ff3dcc 0x9fe7fff33ff9fe67 0xb3fcfffe67ff3fcc

def z412 : W := mkw 0xa2b2044280000000 0x3456408850000000 0x0000000000000000 0x0000000000000000

def z413 : W := mkw 0xabfa27dbcb6c0550 0x357f44fb796d80aa 0xfdf807ffc3fe07fb 0xdfbf00fff87fc0ff

def z414 : W := mkw 0x0c01883026f1c781 0x4180310604de38f0 0xdf8780f03ff1c787 0x1bf0f01e07fe38f0

def z415 : W := mkw 0x000011055c004aa8 0x00000220ab800955 0xfe20070ffc09fffe 0xbfc400e1ff813fff

def z416 : W := mkw 0x0950008882240110 0x012a001110448022 0xfc78000fc03e07fa 0xdf8f0001f807c0ff

def z417 : W := mkw 0x12a28c0003bfb000 0xc25451800077f600 0x17a7870003fff803 0xe2f4f0e0007fff00

def z418 : W := mkw 0x080000da80400550 0x0100001b500800aa 0x000000f000000000 0x0000001e00000000

def z419 : W := mkw 0x73fffeac33bfb000 0xce7fffd58677f600 0x1ffffffc3ffff807 0xe3ffffff87ffff00

def z420 : W := mkw 0x3ffeee1007fff781 0xc7ffddc200fffef0 0xd7ffff0003ffff83 0xfaffffe0007ffff0

def z421 : W := mkw 0xf7fff7fff9c92442 0x3efffeffff392488 0x1bffffffffc00005 0x037ffffffff80000

def z422 : W := mkw 0x0800080002308181 0x4100010000461030 0x4000000000300180 0x0800000000060030

def z423 : W := mkw 0x4d45d8ac36b1c381 0x49a8bb1586d63870 0x4247f80c3c31c184 0x0848ff0187863830

def z424 : W := mkw 0x4d4dfabc36f3d781 0x49a9bf5786de7af0 0xdffffffc3fffff87 0xfbffffff87fffff0

def z425 : W := mkw 0x0000010108000820 0x0000002021000104 0x0020070300083860 0xa00400e06001070c

def z426 : W := mkw 0x01f83bcfdc12daa8 0x003f0779fb825b55 0xfff87ffffc3ffffe 0xffff0fffff87ffff

def z427 : W := mkw 0x695c7a8c12369181 0xcd2b8f518246d230 0x4058780c00360180 0x480b0f018006c030

def z428 : W := mkw 0xa2ba3f47dc12daa8 0x345747e8fb825b55 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z429 : W := mkw 0x96a3847225c96642 0x12d4708e44b92cc8 0x9f8780f03fc1c607 0x13f0f01e07f838c0

def z430 : W := mkw 0xebff77fff8400550 0x3d7feeffff0800aa 0xfbfffffffc0007fc 0x1f7fffffff8000ff

def z431 : W := mkw 0x09500098836c0550 0x012a0013106d80aa 0xe458000cc3fe07fb 0xdc8b0001987fc0ff

def z432 : W := mkw 0x4d4dfbbd7ef1c781 0x49a9bf77afde38f0 0xdffffffffff1c787 0x1bfffffffffe38f0

def z433 : W := mkw 0x9202050108002822 0x124040a021000504 0x0000070000003800 0x200000e000000700

def z434 : W := mkw 0x00a0005201480440 0x0014000a40290088 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z435 : W := mkw 0x0008320450000000 0x000106408a000000 0x0058780cc0000000 0x000b0f0198000000

def z436 : W := mkw 0x000011055c004aa8 0x00000220ab800955 0x000000003c000004 0x0000000007800000

def z437 : W := mkw 0x000011055c004aa8 0x00000220ab800955 0xfc78000ffc3e07fe 0xdf8f0001ff87c0ff

def z438 : W := mkw 0x22ba260000000000 0x045744c000000000 0x0038070000000000 0x000700e000000000

def z439 : W := mkw 0xa2ba3747d8000000 0x345746e8fb000000 0x1a787f0ffc000004 0x034f0fe1ff800000

def z440 : W := mkw 0x09483b9d5e72dfa8 0x01290773abce5bf5 0xfff87fffffffffff 0xffff0fffffffffff

def z441 : W := mkw 0xf6aff7777dc96e62 0x3ed5feeeefb92dcc 0x9fa7fff33fc9fe67 0xb3f4fffe67f93fcc

def z442 : W := mkw 0x32ba3f055d1efaa8 0x865747e0aba3df55 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z443 : W := mkw 0xb7ffef212fbffa22 0xd6fffde425f7ff44 0x17ffff003ffff807 0xe2ffffe007ffff00

def z444 : W := mkw 0x0000880002b18000 0x4000110000563000 0x0400000003f1c003 0x00800000007e3800

def z445 : W := mkw 0x4df110feb76c47d1 0x09be221fd6ed88fa 0xfdf800fffffe07ff 0xdfbf001fffffc0ff

def z446 : W := mkw 0x96a285530dc96e62 0x12d450aa61b92dcc 0x8420070303c9fe63 0xb08400e060793fcc

def z447 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0xfffffffffc3e07fe 0xdfffffffff87c0ff

def z448 : W := mkw 0x0150000002240000 0x002a000000448000 0x0058000000360000 0x400b00000006c000

def z449 : W := mkw 0x82ab3f677c12daa8 0x105567ecef825b55 0xfffffffffc3ffffe 0xffffffffff87ffff

def z450 : W := mkw 0x615c7b8ddc12daa8 0x2c2b8f71bb825b55 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z451 : W := mkw 0x4d4dfabc76f3d789 0x49a9bf578ede7af1 0xffdff8fcfff7c79f 0x5ffbff1f9ffef8f3

def z452 : W := mkw 0xb7ffee7223ffb442 0xd6fffdce447ff688 0x17fffff003fff803 0xe2fffffe007fff00

def z453 : W := mkw 0xe3f744eaa0000000 0x3c7ee89d54000000 0x19ff80ffc0000000 0x033ff01ff8000000

def z454 : W := mkw 0x00b00052814c0450 0x0016000a5029808a 0xbdb800f3c3ce067b 0xd7b7001e7879c0cf

def z455 : W := mkw 0x0400801004c14600 0x00801002009828c0 0x8400000003c1c603 0x10800000007838c0

def z456 : W := mkw 0x0000000000000000 0x0000000000000000 0xe800000fc00007f8 0x1d000001f80000ff

def z457 : W := mkw 0xe3ff7feff8129088 0x3c7feffdff025211 0x7bfffffffc36019c 0x4f7fffffff86c033

def z458 : W := mkw 0x09f008da877edff8 0x013e011b50efdbff 0xfdf800ffc3fffffb 0xffbf001ff87fffff

def z459 : W := mkw 0x0004c80000918000 0x4000990000123000 0x0207f8000001c000 0x0040ff0000003800

def z460 : W := mkw 0x00a0004201080040 0x0014000840210008 0x0020000300080060 0x800400006001000c

def z461 : W := mkw 0xd6a7dd773dd9eee3 0x5ad4fbaee7bb3ddc 0x9fa7fff33fc9fe67 0xb3f4fffe67f93fcc

def z462 : W := mkw 0x33feee000093b000 0xc67fddc000127600 0x13ffff000001f800 0x227fffe000003f00

def z463 : W := mkw 0x01f000ca80000000 0x003e001950000000 0xfdf800ffc03e07fa 0xdfbf001ff807c0ff

def z464 : W := mkw 0x01f0000000000000 0x003e000000000000 0x11f8000000000000 0x023f000000000000

def z465 : W := mkw 0x10000000010e3000 0x820000000021c600 0x00000000000e3800 0xe00000000001c700

def z466 : W := mkw 0x9fe385fb2fe96f62 0x13fc70bf65fd2dec 0xdfe787ff3ff9ffe7 0xbbfcf0ffe7ff3ffc

def z467 : W := mkw 0xe34f77ad78000000 0x3c69eef5af000000 0x1bc7fffc3c000004 0x0378ffff87800000

def z468 : W := mkw 0x00b00042810c0050 0x001600085021800a 0x0000000000000000 0x0000000000000000

def z469 : W := mkw 0x0000000004004200 0x0000000000800840 0x9e0000003c01c606 0x13c00000078038c0

def z470 : W := mkw 0xe3ff77effc004a20 0x3c7feefdff800944 0x9ffffffffc09fe66 0xb3ffffffff813fcc

def z471 : W := mkw 0xa2ba2743c90c0050 0x345744e87921800a 0x20380703c00e0078 0xc40700e07801c00f

def z472 : W := mkw 0x840181732cc14e62 0x1080302e659829cc 0x9f8780f33fc1c667 0x13f0f01e67f838cc

def z473 : W := mkw 0x00083a0450129088 0x000107408a025211 0x0000780000000000 0x00000f0000000000

def z474 : W := mkw 0x00083b0558129000 0x00010760ab025200 0x1e787f0ffc3ff806 0xe3cf0fe1ff87ff00

def z475 : W := mkw 0x09f001db8f6c4f70 0x013e003b71ed89ee 0xfff807ffffffffff 0xffff00ffffffffff

def z476 : W := mkw 0x960385732cc16e62 0x12c070ae65982dcc 0x8a0787f33c01fe64 0x3140f0fe67803fcc

def z477 : W := mkw 0x82a305632c004a20 0x105460ac65800944 0x9fa787f33c09fe66 0xb3f4f0fe67813fcc

def z478 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0x22387f03fc0ff87c 0xe4470fe07f81ff0f

def z479 : W := mkw 0x09f000da82600500 0x013e001b504c00a0 0xddf800ffc3f00783 0x1bbf001ff87e00f0

def z480 : W := mkw 0x000018041410c280 0x0000030082821850 0xfe78780ffc3fc7fe 0xdfcf0f01ff87f8ff

def z481 : W := mkw 0x4944d88c12b18181 0x49289b1182563030 0x57c7f80c03f1c183 0x0af8ff01807e3830

def z482 : W := mkw 0xcd45d9fffef1c781 0x79a8bb3fffde38f0 0xdfc7f8fffff1c787 0x1bf8ff1ffffe38f0

def z483 : W := mkw 0x09f83aded37e95d8 0x013f075bda6fd2bb 0xfdf878ffc3fe07fb 0xdfbf0f1ff87fc0ff

def z484 : W := mkw 0xfffffffffff9efe3 0x7fffffffffff3dfc 0xdffffffffff9ffe7 0xbbffffffffff3ffc

def z485 : W := mkw 0x4d44d89c16f1c781 0x49a89b1382de38f0 0xc440780c03f1c783 0x18880f01807e38f0

def z486 : W := mkw 0x0144c00002a10000 0x4028980000542000 0x0187800003c00001 0x0030f00000780000

def z487 : W := mkw 0xb7f7c47223ed2442 0xd6fef88e447da488 0x018780f003c00001 0x0030f01e00780000

def z488 : W := mkw 0x32ba2701490e3828 0x865744e02921c705 0x20380703c00e3878 0xe40700e07801c70f

def z489 : W := mkw 0x9ea385fbadc96f72 0x13d470bf75b92dee 0xffa787ffffc9ffff 0xbff4f0fffff93fff

def z490 : W := mkw 0xc1f111eff8000000 0x383e223dff000000 0x19f800fffc000004 0x033f001fff800000

def z491 : W := mkw 0x1400800004816a22 0x0280100000902d44 0x000000000001f800 0x2000000000003f00

def z492 : W := mkw 0xe3ff77fff9480440 0x3c7feeffff290088 0x9fffffffffc80667 0x93fffffffff900cc

def z493 : W := mkw 0x0000080000129000 0x0000010000025200 0x04000000003ff802 0xe08000000007ff00

def z494 : W := mkw 0x4d45d9bd3ef1cfa1 0x49a8bb37a7de39f4 0xdfe7ffff3ff9ffe7 0xbbfcffffe7ff3ffc

def z495 : W := mkw 0x615c7a8cd0129088 0x2c2b8f519a025211 0x6058780cc0360198 0x4c0b0f019806c033

def z496 : W := mkw 0x00a0000001080000 0x0014000000210000 0x15a0000003c80003 0x82b4000000790000

def z497 : W := mkw 0x9bf205db8b6c2d72 0x137e40bb716d85ae 0xfdf807ffc3fe3ffb 0xffbf00fff87fc7ff

def z498 : W := mkw 0x0001002020000000 0x0000200404000000 0x1b8780f03c000004 0x0370f01e07800000

def z499 : W := mkw 0x96a3857329c92c62 0x12d470ae6539258c 0x01a787f303c83861 0xa034f0fe6079070c

def z500 : W := mkw 0x23fe6600032c0000 0x047fccc000658000 0x17ffff0003fe0003 0xc2ffffe0007fc000

def z501 : W := mkw 0x01f00042832c0050 0x003e00085065800a 0x35f80003c3fe007b 0xc6bf0000787fc00f

def z502 : W := mkw 0x09f833dfdb6c0550 0x013f067bfb6d80aa 0xfff87ffffffe07ff 0xdfff0fffffffc0ff

def z503 : W := mkw 0x32beee00019fb000 0xc657ddc00033f600 0x023fff00000ff800 0xe047ffe00001ff00

def z504 : W := mkw 0x0000005200400440 0x0000000a40080088 0x880000f300000660 0x1100001e600000cc

def z505 : W := mkw 0x33feee4283bfb050 0xc67fddc85077f60a 0x37ffff03c3fff87b 0xe6ffffe0787fff0f

def z506 : W := mkw 0x0000001000400400 0x0000000200080080 0x9d8000f003c00603 0x13b0001e007800c0

def z507 : W := mkw 0xe15d73eff8000000 0x3c2bae7dff000000 0x085878fffc000004 0x010b0f1fff800000

def z508 : W := mkw 0x01f833cfd8000000 0x003f0679fb000000 0x1bf87ffffc000004 0x037f0fffff800000

def z509 : W := mkw 0xe3f755eff8000000 0x3c7eeabdff000000 0x098780fffc000004 0x0130f01fff800000

def z510 : W := mkw 0xb7ffff777ffffeea 0xd6ffffeeefffffdd 0xffffffffffffffff 0xffffffffffffffff

def z511 : W := mkw 0x0000000004004a20 0x0000000000800944 0x840000000009fe62 0xb080000000013fcc

def z512 : W := mkw 0x0c00981416f1c781 0x4180130282de38f0 0xde40780c3ff1c787 0x1bc80f0187fe38f0

def z513 : W := mkw 0x140081110dc96e62 0x0280102221b92dcc 0x9e2007033fc9fe67 0xb3c400e067f93fcc

def z514 : W := mkw 0x92a3856329892000 0x125470ac65312400 0x1fa787f33fc9f807 0xa3f4f0fe67f93f00

def z515 : W := mkw 0x4d4550bc34404781 0x09a8aa17868808f0 0xdbc7f8fc3c000784 0x1b78ff1f878000f0

def z516 : W := mkw 0x33fe6e00033eb000 0xc67fcdc00067d600 0x00787f00003e3800 0xe00f0fe00007c700

def z517 : W := mkw 0x414558ac3410c280 0x0828ab1586821850 0xdfc7f8fc3c31c786 0x1bf8ff1f878638f0

def z518 : W := mkw 0xb3feef430bbfb862 0xd67fdde86177f70c 0x17ffff0303fff863 0xe2ffffe0607fff0c

def z519 : W := mkw 0x9ff384faa3ed2552 0x13fe709f547da4aa 0xfdff80ffc3fe07fb 0xdfbff01ff87fc0ff

def z520 : W := mkw 0x960385312cc16e22 0x12c070a625982dc4 0x9f8787f03fc1fe07 0x33f0f0fe07f83fc0

def z521 : W := mkw 0x0d44c81006f1c781 0x41a8990200de38f0 0xd7c7f80003f1c783 0x1af8ff00007e38f0

def z522 : W := mkw 0x00083b0558129088 0x00010760ab025211 0x7a787f0ffc36019c 0x4f4f0fe1ff86c033

def z523 : W := mkw 0x96abaf732ddbfe62 0x12d575ee65bb7fcc 0x9ffffff33ffffe67 0xf3fffffe67ffffcc

def z524 : W := mkw 0xc80111fff8400550 0x3900223fff0800aa 0xe80000fffc0007fc 0x1d00001fff8000ff

def z525 : W := mkw 0x86a305732c404e62 0x10d460ae658809cc 0x9ba787f33c000664 0x1374f0fe678000cc

def z526 : W := mkw 0x2bfe66da836c0550 0x057fccdb506d80aa 0xffffffffc3fe07fb 0xdffffffff87fc0ff

def z527 : W := mkw 0x29fc6ada837e9550 0xc53f8d5b506fd2aa 0xfdf878ffc3fe07fb 0xdfbf0f1ff87fc0ff

def z528 : W := mkw 0xe20f7f257c12daa8 0x3c41efe4af825b55 0x0207ff003c01f804 0x2040ffe007803f00

def z529 : W := mkw 0x00b0004280000000 0x0016000850000000 0x00380003c0000000 0x0007000078000000

def z530 : W := mkw 0x695c7a8cd2308181 0x6d2b8f519a461030 0x4058780cc0300180 0x080b0f0198060030

def z531 : W := mkw 0x08a00052036c0550 0x0114000a406d80aa 0xfda000f303fe07fb 0xdfb4001e607fc0ff

def z532 : W := mkw 0x73fefe8cd3bfb000 0xee7fdfd19a77f600 0x17ffff0cc3fff803 0xe2ffffe1987fff00

def z533 : W := mkw 0x6154408880000000 0x2c2a881110000000 0x0000000000000000 0x0000000000000000

def z534 : W := mkw 0x82a3046220000000 0x1054608c44000000 0x018780f000000000 0x0030f01e00000000

def z535 : W := mkw 0x8203052128000000 0x104060a425000000 0x020787003c000004 0x0040f0e007800000

def z536 : W := mkw 0x96a385632c816a22 0x12d470ac65902d44 0x1ba787f33c01f804 0x2374f0fe67803f00

def z537 : W := mkw 0x000833055c004aa8 0x00010660ab800955 0xfa787f0ffc0007fc 0x1f4f0fe1ff8000ff

def z538 : W := mkw 0x61fc72ced0000000 0x2c3f8e59da000000 0x19f878ffc0000000 0x033f0f1ff8000000

def z539 : W := mkw 0xd607dd253c91eaa3 0x5ac0fba4a7923d54 0x0207ff003c01f804 0x2040ffe007803f00

def z540 : W := mkw 0x4d45d9bd7ef1cfa9 0x49a8bb37afde39f5 0xffc7f8fffff1c7ff 0x1ff8ff1ffffe38ff

def z541 : W := mkw 0x8c0101fbac404f72 0x1180203f758809ee 0xe80000fffc0007fc 0x1d00001fff8000ff

def z542 : W := mkw 0x094000da82600550 0x0128001b504c00aa 0xfdc000ffc3f007fb 0x1fb8001ff87e00ff

def z543 : W := mkw 0xdea395ff3dc96fe3 0x1bd472bfe7b92dfc 0xdfa787ff3fc9ffe7 0xbbf4f0ffe7f93ffc

def z544 : W := mkw 0x12a285010d896a20 0x025450a021b12d44 0x9fa787033fc9fe67 0xb3f4f0e067f93fcc

def z545 : W := mkw 0x3bf6c4da83ed2550 0xc77ed89b507da4aa 0x018780f003c00001 0x0030f01e00780000

def z546 : W := mkw 0x33f6c40003ad2000 0xc67ed8800075a400 0x15ff800003fe0003 0xc2bff000007fc000

def z547 : W := mkw 0xb7f7c5732fed6e62 0xd6fef8ae65fdadcc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z548 : W := mkw 0x0010000080040010 0x0002000010008002 0x20180000c0060018 0x440300001800c003

def z549 : W := mkw 0x0000000000000000 0x0000000000000000 0xdc40000c00300782 0x1b880001800600f0

def z550 : W := mkw 0x23fe770558000000 0x047fcee0ab000000 0x1bffff0ffc000004 0x037fffe1ff800000

def z551 : W := mkw 0x0000000004004aa8 0x0000000000800955 0xe0000000000007f8 0x1c000000000000ff

def z552 : W := mkw 0x000001010c004a20 0x0000002021800944 0xfe78070ffc3ffffe 0xffcf00e1ff87ffff

def z553 : W := mkw 0xe60fff257c91c281 0x7cc1ffe4af923850 0x0207ff003c01c004 0x0040ffe007803800

def z554 : W := mkw 0x00083b05581298a8 0x00010760ab025315 0x60787f0fc03e39f8 0xec0f0fe1f807c73f

def z555 : W := mkw 0xcfe7ddff3ef1c781 0x59fcfbbfe7de38f0 0xdfe7ffff3ff1c787 0x1bfcffffe7fe38f0

def z556 : W := mkw 0x840111777c404eea 0x1080222eef8809dd 0xe80000fffc0007fc 0x1d00001fff8000ff

def z557 : W := mkw 0x08000010036c0550 0x01000002006d80aa 0xfc78000fc3fe07fb 0xdf8f0001f87fc0ff

def z558 : W := mkw 0x83f305eba8000000 0x107e60bd75000000 0x1bff87fffc000004 0x037ff0ffff800000

def z559 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0x16787f003c3ff806 0xe2cf0fe00787ff00

def z560 : W := mkw 0x3bfeee9803ffb500 0xc77fddd3007ff6a0 0xdffffffc03ffff83 0xfbffffff807ffff0

def z561 : W := mkw 0xb6bba773edc96e62 0x36d774ee7db92dcc 0x9fbf87f3ffc9fe67 0xb3f7f0fe7ff93fcc

def z562 : W := mkw 0x4d45d0bc36e14781 0x49a8ba1786dc28f0 0xc98780fc3fc00785 0x1930f01f87f800f0

def z563 : W := mkw 0x1000880007bffaa8 0xc200110000f7ff55 0xe400000003fffffb 0xfc800000007fffff

def z564 : W := mkw 0x92a2055309482c62 0x125440aa6129058c 0x9da007f303c83e63 0xb3b400fe607907cc

def z565 : W := mkw 0x960bbf257c93faaa 0x12c177e4af927f55 0xfe7fff0ffc3ffffe 0xffcfffe1ff87ffff

def z566 : W := mkw 0xe7ff77fffc404e62 0x3cffeeffff8809cc 0x9bfffffffc000664 0x137fffffff8000cc

def z567 : W := mkw 0x8bf305fbab6c0550 0x117e60bf756d80aa 0xffff87fffffe07ff 0xdffff0ffffffc0ff

def z568 : W := mkw 0xe7ffffeffc91c281 0x7cfffffdff923850 0x1bfffffffc01c004 0x037fffffff803800

def z569 : W := mkw 0x80000143c8000000 0x3000002879000000 0x00000003c0000000 0x0000000078000000

def z570 : W := mkw 0x0df180faa7ed4750 0x01be301f54fda8ea 0xffff80ffffffc7ff 0xdffff01ffffff8ff

def z571 : W := mkw 0x00a83b575d5adee8 0x0015076aebab5bdd 0xfff87fffffffffff 0xffff0fffffffffff

def z572 : W := mkw 0x4800108c10000181 0x0900021182000030 0x4000000c00000180 0x0800000180000030

def z573 : W := mkw 0xc00100eaa0000000 0x3800201d54000000 0x000000f000000000 0x0000001e00000000

def z574 : W := mkw 0x92b20543890c2872 0x125640a87121850e 0x20380703c00e3878 0xe40700e07801c70f

def z575 : W := mkw 0x215c7a0452369088 0xc42b8f408a46d211 0x6058780cc0360198 0x4c0b0f019806c033

def z576 : W := mkw 0xf20fff257893b000 0xfe41ffe4af127600 0x0207ff003c01f804 0x2040ffe007803f00

def z577 : W := mkw 0x0000000000000000 0x0000000000000000 0x20380003c00e0078 0xc40700007801c00f

def z578 : W := mkw 0x96abbf777ddbfeea 0x12d577eeefbb7fdd 0x9fa7fff33fc9fe67 0xb3f4fffe67f93fcc

def z579 : W := mkw 0x0144d80416b1c280 0x40289b0082d63850 0xdfc7f80c3ff1c787 0x1bf8ff0187fe38f0

def z580 : W := mkw 0xeff7dcfeb6f1c781 0x7dfefb9fd6de38f0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z581 : W := mkw 0x215cea0002b79000 0xc42b9d400056f200 0x17dff80003f7c003 0x42fbff00007ef800

def z582 : W := mkw 0xc9f111fffb6c0550 0x393e223fff6d80aa 0xfdf800fffffe07ff 0xdfbf001fffffc0ff

def z583 : W := mkw 0x32ba2e00011eb000 0x865745c00023d600 0x16787f00003ff802 0xe2cf0fe00007ff00

def z584 : W := mkw 0x00082a0000129000 0x0001054000025200 0x02007f000001f800 0x20400fe000003f00

def z585 : W := mkw 0x00082a0000129000 0x0001054000025200 0xfe787f0fc03ffffa 0xffcf0fe1f807ffff

def z586 : W := mkw 0x4d4dfbbd7ef3dfa9 0x49a9bf77afde7bf5 0xdfc7fffc3ff1ff87 0x3bf8ffff87fe3ff0

def z587 : W := mkw 0x1202840000812000 0x0240508000102400 0x020787000001f800 0x2040f0e000003f00

def z588 : W := mkw 0x000009010c12daa8 0x0000012021825b55 0xfe2007033c3ffffe 0xffc400e06787ffff

def z589 : W := mkw 0xebff77fffb6c0550 0x3d7feeffff6d80aa 0x1bffffffffc00005 0x037ffffffff80000

def z590 : W := mkw 0xe3ff7feffc10c280 0x3c7feffdff821850 0xdffffffffc31c786 0x1bffffffff8638f0

def z591 : W := mkw 0xe3f745eba8000000 0x3c7ee8bd75000000 0x1ba787f33c000004 0x0374f0fe67800000

def z592 : W := mkw 0x100088000093b000 0xc200110000127600 0x000000000001f800 0x2000000000003f00

def z593 : W := mkw 0x09f4c8da83fd8550 0x413e991b507fb0aa 0xfffff8ffc3ffc7fb 0xdfffff1ff87ff8ff

def z594 : W := mkw 0xc0093beffc12daa8 0x3801277dff825b55 0xfe787ffffc3ffffe 0xffcf0fffff87ffff

def z595 : W := mkw 0x960385212c816a22 0x12c070a425902d44 0x9e2787033c09fe66 0xb3c4f0e067813fcc

def z596 : W := mkw 0x96a3847221c92442 0x12d4708e44392488 0x17a787f003c9f803 0xa2f4f0fe00793f00

def z597 : W := mkw 0x4df5c0faa3ed0551 0x49beb81f547da0aa 0xfdff80ffc3fe07fb 0xdfbff01ff87fc0ff

def z598 : W := mkw 0xebff7feffa308181 0x7d7feffdff461030 0x5bfffffffc300184 0x0b7fffffff860030

def z599 : W := mkw 0x0401803020c10400 0x0080300604182080 0x018780f003c00001 0x0030f01e00780000

def z600 : W := mkw 0xfffff7ffffed6f72 0x3ffffefffffdadee 0xffffffffffffffff 0xffffffffffffffff

def z601 : W := mkw 0x4c0190bc34c14781 0x09803217869828f0 0xdf8780fc3fc1c787 0x1bf0f01f87f838f0

def z602 : W := mkw 0x1000000001082862 0x020000000021050c 0x0000000000083860 0xa00000000001070c

def z603 : W := mkw 0x320eff055c93faa8 0xc641dfe0ab927f55 0x0207ff003c01f804 0x2040ffe007803f00

def z604 : W := mkw 0x494c7b8d5e32dba9 0x49298f71abc65b75 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z605 : W := mkw 0x63fe768cd0000000 0x2c7fced19a000000 0x13ffff0cc0000000 0x027fffe198000000

def z606 : W := mkw 0x0800000002240110 0x0100000000448022 0x6000000000360198 0x4c0000000006c033

def z607 : W := mkw 0x0000800000810000 0x0000100000102000 0x1787800003c1c003 0x02f0f00000783800

def z608 : W := mkw 0x00083a045412d288 0x000107408a825a51 0xfe58780cfc37c79e 0x5fcb0f019f86f8f3

def z609 : W := mkw 0x4000108cd0000000 0x280002119a000000 0x0000000cc0000000 0x0000000198000000

def z610 : W := mkw 0xe3ff7feffa369000 0xfc7feffdff46d200 0x1bfffffffc360004 0x437fffffff86c000

def z611 : W := mkw 0x080011dfdc404ff8 0x0100023bfb8809ff 0xe80000fffc0007fc 0x1d00001fff8000ff

def z612 : W := mkw 0xe3ff772578000000 0x3c7feee4af000000 0x13ffff003c000004 0x027fffe007800000

def z613 : W := mkw 0x320eff055c93faa8 0xc641dfe0ab927f55 0xfe7fff0ffc3ffffe 0xffcfffe1ff87ffff

def z614 : W := mkw 0x6d5dfabc36f7d781 0xcdabbf5786defaf0 0xdfdff8fc3ff7c787 0x5bfbff1f87fef8f0

def z615 : W := mkw 0x09f00010036c0550 0x013e0002006d80aa 0xf5f8000003fe07fb 0xdebf0000007fc0ff

def z616 : W := mkw 0xc00933eff8000000 0x3801267dff000000 0x1a787ffffc000004 0x034f0fffff800000

def z617 : W := mkw 0xe35f77adf8000000 0x3c6beef5bf000000 0x025fff0cfc000004 0x004bffe19f800000

def z618 : W := mkw 0xc2a315eff8000000 0x385462bdff000000 0x1ba787fffc000004 0x0374f0ffff800000

def z619 : W := mkw 0x00082a0000129000 0x0001054000025200 0x0058780000360000 0x400b0f000006c000

def z620 : W := mkw 0x04a1807225c94640 0x0094300e44b928c8 0x9fa780f33fc9c667 0x93f4f01e67f938cc

def z621 : W := mkw 0x4944588c1630c381 0x49288b1182c61870 0xde40780c3c31c786 0x1bc80f01878638f0

def z622 : W := mkw 0x0000000000000000 0x0000000000000000 0x162007000009f802 0xa2c400e000013f00

def z623 : W := mkw 0xc00111effc004aa8 0x3800223dff800955 0xe80000fffc0007fc 0x1d00001fff8000ff

def z624 : W := mkw 0x7fffffbd7fffffa9 0xcffffff7affffff5 0xffffffffffffffff 0xffffffffffffffff

def z625 : W := mkw 0x080000da80400550 0x0100001b500800aa 0xfc7800ffc03e07fa 0xdf8f001ff807c0ff

def z626 : W := mkw 0x96a305732d486e62 0x12d460ae65a90dcc 0x882007f33c083e64 0xb10400fe678107cc

def z627 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0xe98000ffc3c007f9 0x1d30001ff87800ff

def z628 : W := mkw 0x6d5dfabcf6f1c781 0x6dabbf579ede38f0 0xdfdff8fcfff1c787 0x1bfbff1f9ffe38f0

def z629 : W := mkw 0x02a2040000000000 0x0054408000000000 0x13a7870000000000 0x0274f0e000000000

def z630 : W := mkw 0x0400001004404e62 0x00800002008809cc 0x8000000000000660 0x10000000000000cc

def z631 : W := mkw 0x9603842020812002 0x12c0708404102400 0x0007800000000000 0x0000f00000000000

def z632 : W := mkw 0x000018041410c280 0x0000030082821850 0x020078003c01c004 0x00400f0007803800

def z633 : W := mkw 0x7ff7dcbc37fde781 0xcffefb9786ffbcf0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z634 : W := mkw 0x1c00801007ed6f72 0x0380100200fdadee 0xe400000003fffffb 0xfc800000007fffff

def z635 : W := mkw 0x4545d8ac3491c281 0x48a8bb1586923850 0x1bc7f8fc3c01c004 0x0378ff1f87803800

def z636 : W := mkw 0x000019055c10caa8 0x00000320ab821955 0xfe40780ffc31c7fe 0x1fc80f01ff8638ff

def z637 : W := mkw 0x840101212c004a22 0x1080202425800944 0x000000003c000004 0x0000000007800000

def z638 : W := mkw 0x00b83b47dd1edaf8 0x00170768fba3db5f 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z639 : W := mkw 0x000833055c004a20 0x00010660ab800944 0x9e787f0ffc09fe66 0xb3cf0fe1ff813fcc

def z640 : W := mkw 0xebff77fffa600500 0x3d7feeffff4c00a0 0xdffffffffff00787 0x1bfffffffffe00f0

def z641 : W := mkw 0x0144480002308000 0x4028890000461000 0x0040780000300000 0x00080f0000060000

def z642 : W := mkw 0xefff77fffc404781 0x3dffeeffff8808f0 0xdbfffffffc000784 0x1b7fffffff8000f0

def z643 : W := mkw 0x00083b055c10c280 0x00010760ab821850 0xde787f0ffc31c786 0x1bcf0fe1ff8638f0

def z644 : W := mkw 0x5d45d8bc37f9efe3 0x4ba8bb1786ff3dfc 0xdfc7f8fc3ff9ffe7 0xbbf8ff1f87ff3ffc

def z645 : W := mkw 0xf7f7c5fbadc96e62 0x3efef8bf75b92dcc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z646 : W := mkw 0x0000001001480440 0x0000000200290088 0x8400000003c80663 0x90800000007900cc

def z647 : W := mkw 0x7f4ffebc36f3f781 0xcfe9ffd786de7ef0 0xdfc7fffc3ff1ff87 0x3bf8ffff87fe3ff0

def z648 : W := mkw 0xf7fffffffffffe62 0xfeffffffffffffcc 0x9ffffffffffffe67 0xf3ffffffffffffcc

def z649 : W := mkw 0x32b20400010c2000 0x8656408000218400 0x0000000000000000 0x0000000000000000

def z650 : W := mkw 0x21fc6a00033e9000 0xc43f8d400067d200 0x15f8780003fe0003 0xc2bf0f00007fc000

def z651 : W := mkw 0xb6bba7732dcf7e62 0x96d774ee65b9efcc 0x9fbf87f33fcffe67 0xf3f7f0fe67f9ffcc

def z652 : W := mkw 0x0000000000000000 0x0000000000000000 0x14780000003e0002 0xc28f00000007c000

def z653 : W := mkw 0x96a38d732ddbfeea 0x12d471ae65bb7fdd 0xffa787f33fffffff 0xfff4f0fe67ffffff

def z654 : W := mkw 0x82a3057329480440 0x105460ae65290088 0x9fa787f33fc80667 0x93f4f0fe67f900cc

def z655 : W := mkw 0xffffffff3fffffe3 0xdfffffffe7fffffc 0xdfffffff3fffffe7 0xfbffffffe7fffffc

def z656 : W := mkw 0x00a001530d484e60 0x0014002a61a909cc 0x9fa007f33fc9fe67 0xb3f400fe67f93fcc

def z657 : W := mkw 0xbfffeffbafffff72 0xd7fffdff75ffffee 0xffffffffffffffff 0xffffffffffffffff

def z658 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0xe6007f003c3ffffe 0xfcc00fe00787ffff

def z659 : W := mkw 0x08083b155f7edff8 0x01010762abefdbff 0xfe787f0fffffffff 0xffcf0fe1ffffffff

def z660 : W := mkw 0x09f011dfdf6c4ff8 0x013e023bfbed89ff 0xfdf800fffffe07ff 0xdfbf001fffffc0ff

def z661 : W := mkw 0x12a2040001082000 0x0254408000210400 0x0020070000083800 0xa00400e000010700

def z662 : W := mkw 0x1df080da87ed6f72 0x03be101b50fdadee 0xfdf800ffc3fffffb 0xffbf001ff87fffff

def z663 : W := mkw 0xebf744faa36c0550 0x3d7ee89f546d80aa 0x018780f003c00001 0x0030f01e00780000

def z664 : W := mkw 0x0140000002200000 0x0028000000440000 0x15c0000003f00003 0x02b80000007e0000

def z665 : W := mkw 0x32ba2642810e3050 0x865744c85021c60a 0x20380703c00e3878 0xe40700e07801c70f

def z666 : W := mkw 0x5d45d8bc37fff781 0xcba8bb1786fffef0 0xdfc7f8fc3fffff87 0xfbf8ff1f87fffff0

def z667 : W := mkw 0x00082a000412daa8 0x0001054000825b55 0xf6787f00003ffffa 0xfecf0fe00007ffff

def z668 : W := mkw 0x8df101fbaf6c4f72 0x11be203f75ed89ee 0xfdf800fffffe07ff 0xdfbf001fffffc0ff

def z669 : W := mkw 0xa2ba2743c8021828 0x345744e879004305 0x20380703c00e3878 0xe40700e07801c70f

def z670 : W := mkw 0xebff7fffff7edff8 0x3d7fefffffefdbff 0xffffffffffffffff 0xffffffffffffffff

def z671 : W := mkw 0x00083b055c12daa8 0x00010760ab825b55 0x9e207f033c09fe66 0xb3c40fe067813fcc

def z672 : W := mkw 0x1008bb055fbffaa8 0xc2011760abf7ff55 0xfe787f0fffffffff 0xffcf0fe1ffffffff

def z673 : W := mkw 0x09583a8cd2369198 0x012b07519a46d233 0x6058780cc0360198 0x4c0b0f019806c033

def z674 : W := mkw 0x00b00042810c0050 0x001600085021800a 0xfc78000fc03e07fa 0xdf8f0001f807c0ff

def z675 : W := mkw 0x0800001000400550 0x01000002000800aa 0xe0000000000007f8 0x1c000000000000ff

def z676 : W := mkw 0xf3f7c4eaa3ad2000 0xfe7ef89d5475a400 0x018780f003c00001 0x0030f01e00780000

def z677 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0x21b800f3c3ce0079 0xc437001e7879c00f

def z678 : W := mkw 0x33feef014bbfb828 0xc67fdde02977f705 0x37ffff03c3fff87b 0xe6ffffe0787fff0f

def z679 : W := mkw 0x96aba7736dcb7e6a 0x12d574ee6db96fcd 0xbfbf87f3ffcffe7f 0xf7f7f0fe7ff9ffcf

def z680 : W := mkw 0x0008220040021008 0x0001044008004201 0x20180000c0060018 0x440300001800c003

def z681 : W := mkw 0x4d45d8feb6f1c7d1 0x49a8bb1fd6de38fa 0xffc7f8fffff1c7ff 0x1ff8ff1ffffe38ff

def z682 : W := mkw 0x0401802024814200 0x0080300404902840 0x020780003c01c004 0x0040f00007803800

def z683 : W := mkw 0xf3ffffefffbffaa8 0xfe7ffffdfff7ff55 0xffffffffffffffff 0xffffffffffffffff

def z684 : W := mkw 0x7ff7c4b823ed2501 0xcffef897047da4a0 0x018780f003c00001 0x0030f01e00780000

def z685 : W := mkw 0x00082b0148129828 0x0001056029025305 0x36787f03c03ff87a 0xe6cf0fe07807ff0f

def z686 : W := mkw 0x1408bb155ddbfeea 0x02811762abbb7fdd 0xfe787f0fffffffff 0xffcf0fe1ffffffff

def z687 : W := mkw 0x000001010c004a20 0x0000002021800944 0x020007003c01f804 0x204000e007803f00

def z688 : W := mkw 0x000001010c004a20 0x0000002021800944 0x880000033c000664 0x11000000678000cc

def z689 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0x9da000f303c80663 0x93b4001e607900cc

def z690 : W := mkw 0x0000180410108080 0x0000030082021010 0x4040780c00300180 0x08080f0180060030

def z691 : W := mkw 0x96a3857329c92442 0x12d470ae65392488 0x1ba787f33fc00005 0x0374f0fe67f80000

def z692 : W := mkw 0x3bfa26da836e3550 0x877f44db506dc6aa 0xfdf807ffc3fe3ffb 0xffbf00fff87fc7ff

def z693 : W := mkw 0x00b82343c90e1878 0x001704687921c30f 0x20380703c00e3878 0xe40700e07801c70f

def z694 : W := mkw 0x0940009802600500 0x01280013004c00a0 0x018000f003c00001 0x0030001e00780000

def z695 : W := mkw 0x33feef010fbffa20 0xc67fdde021f7ff44 0x9fffff033ffffe67 0xf3ffffe067ffffcc

def z696 : W := mkw 0x01f000ca832c0000 0x003e001950658000 0x1df800ffc3fe0003 0xc3bf001ff87fc000

def z697 : W := mkw 0x86a385732cc14600 0x10d470ae659828c0 0x9fa787f33fc1c607 0x13f4f0fe67f838c0

def z698 : W := mkw 0xb3ffef632bbfb000 0xd67ffdec6577f600 0x1ffffff33ffff807 0xe3fffffe67ffff00

def z699 : W := mkw 0x33feff055bbfb000 0xc67fdfe0ab77f600 0x1fffff0ffffff807 0xe3ffffe1ffffff00

def z700 : W := mkw 0xa20a270148000000 0x344144e029000000 0x0000070000000000 0x000000e000000000

def z701 : W := mkw 0x000019055c12daa8 0x00000320ab825b55 0xec00000ffc3ffffe 0xfd800001ff87ffff

def z702 : W := mkw 0x4d45c8b826f1c781 0x49a8b91704de38f0 0xc58780f003f1c783 0x18b0f01e007e38f0

def z703 : W := mkw 0x000008000412daa8 0x0000010000825b55 0xfc78000fc03ffffa 0xff8f0001f807ffff

def z704 : W := mkw 0x7bfefe8c13bfb181 0xcf7fdfd18277f630 0x57ffff0c03fff983 0xeaffffe1807fff30

def z705 : W := mkw 0xe3ffffeffab18000 0x7c7ffffdff563000 0x1ffffffffff1c007 0x03fffffffffe3800

def z706 : W := mkw 0xdfe7c4fa23e92543 0x5bfcf89f447d24a8 0x018780f003c00001 0x0030f01e00780000

def z707 : W := mkw 0x09f00098036c0500 0x013e0013006d80a0 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z708 : W := mkw 0x33feee4203bfb040 0xc67fddc84077f608 0x17ffff0303fff863 0xe2ffffe0607fff0c

def z709 : W := mkw 0x41f550eeb10c0050 0x083eaa1dd621800a 0x3bfff8fffc0e007c 0xc77fff1fff81c00f

def z710 : W := mkw 0x83e7456328000000 0x107ce8ac65000000 0x1be7fff33c000004 0x037cfffe67800000

def z711 : W := mkw 0x1c00881007fbffeb 0x4380110200ff7ffd 0xe400000003fffffb 0xfc800000007fffff

def z712 : W := mkw 0x840111777c404e62 0x1080222eef8809cc 0x880000fffc000664 0x1100001fff8000cc

def z713 : W := mkw 0x96a38573edc96e62 0x32d470ae7db92dcc 0x9fa787f3ffc9fe67 0xb3f4f0fe7ff93fcc

def z714 : W := mkw 0xe3ff77eff9080000 0x3c7feefdff210000 0x1fffffffffc80007 0x83fffffffff90000

def z715 : W := mkw 0x3a0eeeda80d3b550 0xc741dddb501a76aa 0xea07ffffc001fff8 0x3d40fffff8003fff

def z716 : W := mkw 0x0cb0885287fdc7d1 0x4196110a50ffb8fa 0xe4380003c3ffc7fb 0xdc870000787ff8ff

def z717 : W := mkw 0x4c05d83436f1c781 0x4980bb0686de38f0 0xdf87f8f03ff1c787 0x1bf0ff1e07fe38f0

def z718 : W := mkw 0xd00199effbbfb000 0xfa00333dff77f600 0x0c0000fffffff807 0xe180001fffffff00

def z719 : W := mkw 0x13e6cc0003bfb000 0xc27cd9800077f600 0x17e7ff0003fff803 0xe2fcffe0007fff00

def z720 : W := mkw 0xe34f77ad78000000 0x3c69eef5af000000 0x1bfffffffc000004 0x037fffffff800000

def z721 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xc787f8f03ff1c787 0x18f0ff1e07fe38f0

def z722 : W := mkw 0xe34754ac30000000 0x3c68ea9586000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z723 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0xfff807ffc3fffffb 0xffff00fff87fffff

def z724 : W := mkw 0x33feee4203bfb000 0xc67fddc84077f600 0x1ffffff303fff803 0xe3fffffe607fff00

def z725 : W := mkw 0x4d45d0bc34c14781 0x09a8ba17869828f0 0xdfc7f8fc3fc1c787 0x1bf8ff1f87f838f0

def z726 : W := mkw 0x320eee000093b000 0xc641ddc000127600 0x1787ff0003c1f803 0x22f0ffe000783f00

def z727 : W := mkw 0x414550ac30000000 0x0828aa1586000000 0x0387f8f03c000004 0x0070ff1e07800000

def z728 : W := mkw 0x414550ac30000000 0x0828aa1586000000 0xfffff8fffc3e07fe 0xdfffff1fff87c0ff

def z729 : W := mkw 0x615d72ac30000000 0x0c2bae5586000000 0x1bdff8fc3c000004 0x037bff1f87800000

def z730 : W := mkw 0xe3ff77eff8021828 0x3c7feefdff004305 0x1bfffffffc003804 0x237fffffff800700

def z731 : W := mkw 0xebff77effa240110 0x3d7feefdff448022 0x1bfffffffc000004 0x037fffffff800000

def z732 : W := mkw 0x615c7a8cd2369088 0xec2b8f519a46d211 0x6058780cc0360198 0x4c0b0f019806c033

def z733 : W := mkw 0xe3ff77ad78000000 0x3c7feef5af000000 0x1bfffffc3c000004 0x037fffff87800000

def z734 : W := mkw 0x320eee00019bb000 0xc641ddc000337600 0x0607ff0003c9f803 0xa0c0ffe000793f00

def z735 : W := mkw 0x4d4de3b96ae31d29 0x49a9bc772d5c63a5 0x21bf87f3c3ce3879 0xe437f0fe7879c70f

def z736 : W := mkw 0x3bfeee8883bfb110 0xc77fddd11077f622 0xffffff0fc3fffffb 0xffffffe1f87fffff

def z737 : W := mkw 0x0c00881007ffdff9 0x4180110200fffbff 0xe400000003fffffb 0xfc800000007fffff

def z738 : W := mkw 0x92a3857329c92440 0x125470ae65392488 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z739 : W := mkw 0x0145c82022b18000 0x4028b90404563000 0x1fc7f8f03ff1c007 0x03f8ff1e07fe3800

def z740 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0xbfbf87f3ffcffe7f 0xf7f7f0fe7ff9ffcf

def z741 : W := mkw 0xc40111777c404e62 0x3880222eef8809cc 0x880000f33c000664 0x1100001e678000cc

def z742 : W := mkw 0x33feee8803bfb000 0xc67fddd10077f600 0x1ffffffc03fff803 0xe3ffffff807fff00

def z743 : W := mkw 0xc80111fffc404ff8 0x3900223fff8809ff 0xe80000fffc0007fc 0x1d00001fff8000ff

def z744 : W := mkw 0x33feee0003bfb088 0xc67fddc00077f611 0x77ffff0003fff99b 0xeeffffe0007fff33

def z745 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0xf7ffff0003fffffb 0xfeffffe0007fffff

def z746 : W := mkw 0x414551ad78000000 0x0828aa35af000000 0x1bc7f8fffc000004 0x0378ff1fff800000

def z747 : W := mkw 0x96a385732dc96eea 0x12d470ae65b92ddd 0xffa787f33fc9ffff 0xbff4f0fe67f93fff

def z748 : W := mkw 0x12a28c000199a000 0x0254518000333400 0x17e7ff0003f9f803 0xa2fcffe0007f3f00

def z749 : W := mkw 0x12aaae0003bfb000 0xc25555c00077f600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z750 : W := mkw 0xb2ba2743c9082000 0x365744e879210400 0x00380703c0083800 0xa00700e078010700

def z751 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0xfbfffffffc0007fc 0x1f7fffffff8000ff

def z752 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x9f8787f03fc1fe07 0x33f0f0fe07f83fc0

def z753 : W := mkw 0x494558bc32708581 0x4928ab17864e10b0 0xdfc7f8fc3ff00787 0x1bf8ff1f87fe00f0

def z754 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x1fffff0fc3fff803 0xe3ffffe1f87fff00

def z755 : W := mkw 0x4d45d8bc36f1c7d1 0x49a8bb1786de38fa 0xffc7f8fc3ff1c7ff 0x1ff8ff1f87fe38ff

def z756 : W := mkw 0x16a3843025c96e62 0x02d4708604b92dcc 0x9fa787f03fc9fe67 0xb3f4f0fe07f93fcc

def z757 : W := mkw 0x01f00052036c0440 0x003e000a406d8088 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z758 : W := mkw 0x494558bc3670c780 0x0928ab1786ce18f0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z759 : W := mkw 0xe3f74ceaa412daa8 0x3c7ee99d54825b55 0xe58780f0003ffffa 0xfcb0f01e0007ffff

def z760 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x1ffffffffc3e0006 0xc3ffffffff87c000

def z761 : W := mkw 0xe20f77eff8000000 0x3c41eefdff000000 0x0207fff03c000004 0x0040fffe07800000

def z762 : W := mkw 0xb60fff257c93faaa 0xd6c1ffe4af927f55 0x0207ff003c01f804 0x2040ffe007803f00

def z763 : W := mkw 0x08a00052036c0550 0x0114000a406d80aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z764 : W := mkw 0x0d45c8b826f1c700 0x41a8b91704de38e0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z765 : W := mkw 0x4005502430000000 0x0800aa0486000000 0x1b87f8f03c000004 0x0370ff1e07800000

def z766 : W := mkw 0xcc0111ff7c404feb 0x1980223fef8809fd 0xe80000fffc0007fc 0x1d00001fff8000ff

def z767 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x03bffff3fc000004 0x0077fffe7f800000

def z768 : W := mkw 0x96b38573adc96e62 0x12d670ae75b92dcc 0x9fbf87f3ffc9fe67 0xb3f7f0fe7ff93fcc

def z769 : W := mkw 0x32aeee00019bb000 0xc655ddc000337600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z770 : W := mkw 0x96a385732cc16e22 0x12d470ae65982dc4 0x9fa787f33fc1fe07 0x33f4f0fe67f83fc0

def z771 : W := mkw 0xe3ff77eff8021008 0x3c7feefdff004201 0x3bfffffffc06001c 0x477fffffff80c003

def z772 : W := mkw 0x41e550ee30000000 0x083caa1dc6000000 0x1be7f8ff3c000004 0x037cff1fe7800000

def z773 : W := mkw 0x41f550eeb0000000 0x083eaa1dd6000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z774 : W := mkw 0x7ebb36bc354e7781 0x8fd766d786a9cef0 0xc83807fc3c0e3f84 0xf90700ff8781c7f0

def z775 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0xffa787ffffc9ffff 0xbff4f0fffff93fff

def z776 : W := mkw 0xea0f77357b6c0550 0x3d41eee6af6d80aa 0xe607ff003ffe07ff 0xdcc0ffe007ffc0ff

def z777 : W := mkw 0x295c7a8cd2369198 0xc52b8f519a46d233 0x6058780cc0360198 0x4c0b0f019806c033

def z778 : W := mkw 0xe2bf7767f8000000 0x3c57eeecff000000 0x1bbffff3fc000004 0x0377fffe7f800000

def z779 : W := mkw 0x9ea28d530ff9efe3 0x53d451aa61ff3dfc 0xc420070303f9ffe3 0xb88400e0607f3ffc

def z780 : W := mkw 0x86a385732cc14e20 0x10d470ae659829c4 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z781 : W := mkw 0x44b5d866b59dc2d1 0x4896bb0cd6b3b85a 0x223ff803fc0fc07c 0xc447ff007f81f80f

def z782 : W := mkw 0x695c7a8cd2369198 0x2d2b8f519a46d233 0x6058780cc0360198 0x4c0b0f019806c033

def z783 : W := mkw 0xe3ff77eff90c0050 0x3c7feefdff21800a 0x1bfffffffc000004 0x037fffffff800000

def z784 : W := mkw 0x4145d8ac36b1c280 0x4828bb1586d63850 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z785 : W := mkw 0x5d45d8bc36f3f781 0xcba8bb1786de7ef0 0xdfc7f8fc3ff1ff87 0x3bf8ff1f87fe3ff0

def z786 : W := mkw 0xdbe65dcf1b38a9e3 0x5b7ccbb9e367153c 0x40607f0f003839e0 0xa80c0fe1e007073c

def z787 : W := mkw 0x414550ac32200000 0x0828aa1586440000 0x1fc7f8fc3ff00007 0x03f8ff1f87fe0000

def z788 : W := mkw 0x414550eeb0000000 0x0828aa1dd6000000 0x1bc7f8fffc000004 0x0378ff1fff800000

def z789 : W := mkw 0xc1f551eff8000000 0x383eaa3dff000000 0x1bfff8fffc000004 0x037fff1fff800000

def z790 : W := mkw 0x0000001000400400 0x0000000200080080 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z791 : W := mkw 0x334eee0003bfb000 0xc669ddc00077f600 0x17c7ff0003fff803 0xe2f8ffe0007fff00

def z792 : W := mkw 0xc34755ad38000000 0x1868eab5a7000000 0x1bc7fffc3c000004 0x0378ffff87800000

def z793 : W := mkw 0xcc0111bd3c404fa3 0x19802237a78809f4 0xc80000fc3c000784 0x1900001f878000f0

def z794 : W := mkw 0xf3ff77eff9082000 0x3e7feefdff210400 0x1bfffffffc083804 0xa37fffffff810700

def z795 : W := mkw 0x0c08ab114ef3dfa9 0x4181156229de7bf5 0xe4380703c3fffffb 0xfc8700e0787fffff

def z796 : W := mkw 0x4545d83436f1c681 0x48a8bb0686de38d0 0x9fc7f8f03ff1c607 0x13f8ff1e07fe38c0

def z797 : W := mkw 0x9f5385a9aea56b32 0x13ea70b535d4ad66 0x625f870cfc37f99c 0x6c4bf0e19f86ff33

def z798 : W := mkw 0x92a3856329892862 0x125470ac6531250c 0x1fa787f33fc9f867 0xa3f4f0fe67f93f0c

def z799 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x13ffff0003c1f801 0x227fffe000783f00

def z800 : W := mkw 0x4d45d8bc36f3d781 0x49a8bb1786de7af0 0xdfc7f8fc3fffff87 0xfbf8ff1f87fffff0

def z801 : W := mkw 0x82a3156738000000 0x105462ace7000000 0x1be7ffff3c000004 0x037cffffe7800000

def z802 : W := mkw 0x96b385732dcd6e62 0x12d670ae65b9adcc 0x9fbf87f33fcffe67 0xf3f7f0fe67f9ffcc

def z803 : W := mkw 0xf3ff77eff8002822 0x3e7feefdff000504 0x1bfffffffc003804 0x237fffffff800700

def z804 : W := mkw 0xf3ff77eff90e3862 0xbe7feefdff21c70c 0x1bfffffffc0e3864 0xe37fffffff81c70c

def z805 : W := mkw 0x09f000da836c0550 0x013e001b506d80aa 0xe9d800ffc3f607f9 0x5d3b001ff87ec0ff

def z806 : W := mkw 0xe3ff77effa240000 0xfc7feefdff448000 0x1bfffffffc000004 0x037fffffff800000

def z807 : W := mkw 0xcc0111ffbc404ff3 0x1980223ff78809fe 0xe80000fffc0007fc 0x1d00001fff8000ff

def z808 : W := mkw 0x0d50889886f5c791 0x41aa111310deb8f2 0xe458000cc3f7c79b 0x5c8b0001987ef8f3

def z809 : W := mkw 0xe3ff77eff8000862 0x3c7feefdff00010c 0x1bfffffffc000064 0x037fffffff80000c

def z810 : W := mkw 0x4d45d8bc36f5c791 0x49a8bb1786deb8f2 0xffc7f8fc3ff7c79f 0x5ff8ff1f87fef8f3

def z811 : W := mkw 0x0401903434c14600 0x00803206869828c0 0x9fc7f8fc3fc1c607 0x13f8ff1f87f838c0

def z812 : W := mkw 0x1c00881006f3f781 0xc380110200de7ef0 0xc400000003f1ff83 0x38800000007e3ff0

def z813 : W := mkw 0x12a6cc000199a000 0x4254d98000333400 0x17a7ff0003c9f803 0xa2f4ffe000793f00

def z814 : W := mkw 0x0400881006f1c600 0x4080110200de38c0 0x8400000003f1c603 0x10800000007e38c0

def z815 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xdffff8fffff1c787 0x1bffff1ffffe38f0

def z816 : W := mkw 0xe2af776778000000 0x3c55eeecef000000 0x1bfffffffc000004 0x037fffffff800000

def z817 : W := mkw 0x4545d8bc34d1c680 0x08a8bb17869a38d0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z818 : W := mkw 0x5d45d8bc36f1efa3 0x4ba8bb1786de3df4 0xdfc7f8fc3ff1ff87 0x3bf8ff1f87fe3ff0

def z819 : W := mkw 0x840181732cc14e62 0x1080302e659829cc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z820 : W := mkw 0x4d55d8bcb6f1c781 0x49aabb1796de38f0 0xdfdff8fcfff1c787 0x1bfbff1f9ffe38f0

def z821 : W := mkw 0x33feee00c3bfb000 0xe67fddc01877f600 0x17ffff00c3fff803 0xe2ffffe0187fff00

def z822 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x17a7ff0003c9f803 0xa2f4ffe000793f00

def z823 : W := mkw 0x495c7a8cd2369199 0x492b8f519a46d233 0x6058780cc0360198 0x4c0b0f019806c033

def z824 : W := mkw 0x96aaaf534ddbfeea 0x12d555ea69bb7fdd 0xe4380703c3fffffb 0xfc8700e0787fffff

def z825 : W := mkw 0xe3ef77ef78000000 0x3c7deefdef000000 0x1be7ffff3c000004 0x037cffffe7800000

def z826 : W := mkw 0x08b000da836c0550 0x0116001b506d80aa 0xec3800ffc3fe07fb 0xdd87001ff87fc0ff

def z827 : W := mkw 0x32ba2743c90e3878 0x865744e87921c70f 0x20380703c00e3878 0xe40700e07801c70f

def z828 : W := mkw 0xb6b385732dcd6e62 0x96d670ae65b9adcc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z829 : W := mkw 0xb2aa274349082862 0x365544e86921050c 0x0020070300083860 0xa00400e06001070c

def z830 : W := mkw 0xa55d6b732e76de62 0xd4abad6e65cedbcc 0x885878f33c360664 0x510b0f1e6786c0cc

def z831 : W := mkw 0xaebaaf53cef1c781 0x75d755ea79de38f0 0xc4380703c3f1c783 0x188700e0787e38f0

def z832 : W := mkw 0x335eee0003bfb000 0xc66bddc00077f600 0x065fff0003fff803 0xe0cbffe0007fff00

def z833 : W := mkw 0x495550acb2240110 0x092aaa1596448022 0x7bdff8fcfc36019c 0x4f7bff1f9f86c033

def z834 : W := mkw 0x095000da836c0550 0x012a001b506d80aa 0xec5800ffc3fe07fb 0xdd8b001ff87fc0ff

def z835 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xdfe7fffc3ff9ff87 0xbbfcffff87ff3ff0

def z836 : W := mkw 0x09e000da03680540 0x013c001b406d00a8 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z837 : W := mkw 0x215cea0002b79000 0xc42b9d400056f200 0x17ffff0003fff803 0xe2ffffe0007fff00

def z838 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0xdffffffffc300786 0x1bffffffff8600f0

def z839 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0xffa787f33fffffff 0xfff4f0fe67ffffff

def z840 : W := mkw 0x82ab276328000000 0x105564ec65000000 0x1bfffff33c000004 0x037ffffe67800000

def z841 : W := mkw 0x33feee0043bfb008 0xc67fddc00877f601 0x37ffff00c3fff81b 0xe6ffffe0187fff03

def z842 : W := mkw 0x49f440da836c0551 0x493e881b506d80aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z843 : W := mkw 0x96abbe7671dbb4ca 0x12d577cece3b7699 0x61dff8fcc3f60199 0x4c3bff1f987ec033

def z844 : W := mkw 0x4d45d8bc36f3d789 0x49a8bb1786de7af1 0xffc7f8fc3ff7c79f 0x5ff8ff1f87fef8f3

def z845 : W := mkw 0xe3ff67eba8000000 0x3c7fecfd75000000 0x1bfffff33c000004 0x037ffffe67800000

def z846 : W := mkw 0x96a385732dc96600 0x12d470ae65b92cc0 0x9fa787f33fc9fe07 0xb3f4f0fe67f93fc0

def z847 : W := mkw 0xe20f772578000000 0x3c41eee4af000000 0x1b87fff03c000004 0x0370fffe07800000

def z848 : W := mkw 0x760fff257c93faa9 0xcec1ffe4af927f55 0x0207ff003c01f804 0x2040ffe007803f00

def z849 : W := mkw 0x61fd72eef0000000 0x2c3fae5dde000000 0x1bfff8fffc000004 0x037fff1fff800000

def z850 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x13fffff03c000004 0x027ffffe07800000

def z851 : W := mkw 0x01fcea0003bf9000 0x403f9d400077f200 0x17ffff0003fff803 0xe2ffffe0007fff00

def z852 : W := mkw 0xb2ba2743c90c2872 0x365744e87921850e 0x20380703c00e3878 0xe40700e07801c70f

def z853 : W := mkw 0x73ff76ac310e3000 0x8e7feed58621c600 0x1bfffffc3c0e3804 0xe37fffff8781c700

def z854 : W := mkw 0xb2ba2743490e386a 0x965744e86921c70d 0x20380703c00e3878 0xe40700e07801c70f

def z855 : W := mkw 0x1bf204da836c2550 0x037e409b506d84aa 0xfdf807ffc3fe3ffb 0xffbf00fff87fc7ff

def z856 : W := mkw 0x4405d83434d1c681 0x4880bb06869a38d0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z857 : W := mkw 0x23fe6e00033e9000 0x047fcdc00067d200 0x17ffff0003fff803 0xe2ffffe0007fff00

def z858 : W := mkw 0x09f000da82600500 0x013e001b504c00a0 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z859 : W := mkw 0x0400881004d1c681 0x40801102009a38d0 0x8400000003c1c603 0x10800000007838c0

def z860 : W := mkw 0x33feeeca83bfb000 0xc67fddd95077f600 0x17fffff003fff803 0xe2fffffe007fff00

def z861 : W := mkw 0x0df0881007fdc781 0x41be110200ffb8f0 0xd5f8000003ffc783 0xdabf0000007ff8f0

def z862 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xc9c7f8fc3ff00785 0x1938ff1f87fe00f0

def z863 : W := mkw 0xb3feee4283bfb000 0xf67fddc85077f600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z864 : W := mkw 0x0d4198bc36f1c780 0x01a8331786de38f0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z865 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x03a787f33fc9f865 0xa074f0fe67f93f0c

def z866 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x7bfffffffc36019c 0x4f7fffffff86c033

def z867 : W := mkw 0x4d45d8bc76f1c789 0x49a8bb178ede38f1 0xffc7f8fcfff1c79f 0x1ff8ff1f9ffe38f3

def z868 : W := mkw 0x32aeee00019bb000 0xc655ddc000337600 0x0387ff0003c1f801 0x2070ffe000783f00

def z869 : W := mkw 0xb2ba274309082862 0x165744e86121050c 0x0038070300083860 0xa00700e06001070c

def z870 : W := mkw 0x0c00881006f3d781 0x4180110200de7af0 0xc400000003ffff83 0xf8800000007ffff0

def z871 : W := mkw 0xb2aa2743090a3862 0x965544e86121470c 0x0020070300083860 0xa00400e06001070c

def z872 : W := mkw 0xa2ba2743c90e1878 0x345744e87921c30f 0x20380703c00e3878 0xe40700e07801c70f

def z873 : W := mkw 0xe3ff77effb2c0000 0x3c7feefdff658000 0xfffffffffffe07ff 0xdfffffffffffc0ff

def z874 : W := mkw 0x1400881007fff600 0xc280110200fffec0 0x8400000003fffe03 0xf0800000007fffc0

def z875 : W := mkw 0x494c7a8c52329189 0x49298f518a465231 0x4040780c00300180 0x08080f0180060030

def z876 : W := mkw 0xe3ff77eff90c0000 0x3c7feefdff218000 0x1bfffffffc0e0004 0xc37fffffff81c000

def z877 : W := mkw 0x92a385632d896a20 0x125470ac65b12d44 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z878 : W := mkw 0x040181312cc14e20 0x00803026259829c4 0x9f8787f03fc1fe07 0x33f0f0fe07f83fc0

def z879 : W := mkw 0x414d73ad78000000 0x0829ae75af000000 0x1bc7fffc3c000004 0x0378ffff87800000

def z880 : W := mkw 0x63f754ac30000000 0x0c7eea9586000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z881 : W := mkw 0x7bfeee8803bfb101 0xcf7fddd10077f620 0x17ffff0003fff803 0xe2ffffe0007fff00

def z882 : W := mkw 0x695c7a8cd2369181 0xed2b8f519a46d230 0x4058780cc0360180 0x480b0f019806c030

def z883 : W := mkw 0xebff77eff8000181 0x3d7feefdff000030 0x5bfffffffc000184 0x0b7fffffff800030

def z884 : W := mkw 0x12a3842021892000 0x0254708404312400 0x1fa787f03fc9f807 0xa3f4f0fe07f93f00

def z885 : W := mkw 0x755cf29cd5c96e62 0x2eab9e539ab92dcc 0x8458780cc3c9fe63 0xb08b0f0198793fcc

def z886 : W := mkw 0x33feee8883bfb000 0xc67fddd11077f600 0x17ffff0cc3fff803 0xe2ffffe1987fff00

def z887 : W := mkw 0x494550ac32200100 0x0928aa1586440020 0x5bc7f8fc3c300184 0x0b78ff1f87860030

def z888 : W := mkw 0x32beee0003bfb000 0xc657ddc00077f600 0x063fff0003fff803 0xe0c7ffe0007fff00

def z889 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x37ffff03c3fff87b 0xe6ffffe0787fff0f

def z890 : W := mkw 0x414d72ac30000000 0x0829ae5586000000 0x1bfffffc3c000004 0x037fffff87800000

def z891 : W := mkw 0x4c0111bd3c404fa1 0x09802237a78809f4 0xc80000ff3c0007e4 0x1900001fe78000fc

def z892 : W := mkw 0xc40111fffc404eea 0x3880223fff8809dd 0xe80000fffc0007fc 0x1d00001fff8000ff

def z893 : W := mkw 0x414d72ac70000000 0x0829ae558e000000 0x1bdff8fcfc000004 0x037bff1f9f800000

def z894 : W := mkw 0x095000da82640550 0x012a001b504c80aa 0xfdd800ffc3f607fb 0x5fbb001ff87ec0ff

def z895 : W := mkw 0x0145402020000000 0x0028a80404000000 0x1bc7f8f03c000004 0x0378ff1e07800000

def z896 : W := mkw 0xa2ba2743c90c0000 0x345744e879218000 0x00380703c00e0000 0xc00700e07801c000

def z897 : W := mkw 0x96a385312dc96e22 0x12d470a625b92dc4 0x9fa787f03fc9fe07 0xb3f4f0fe07f93fc0

def z898 : W := mkw 0x09f83bdfdf7edff8 0x013f077bfbefdbff 0x03807ff03fc1f805 0x20700ffe07f83f00

def z899 : W := mkw 0xe3ff77eff8061000 0xbc7feefdff00c200 0x1bfffffffc060004 0x437fffffff80c000

def z900 : W := mkw 0x1400881005d9eee2 0x0280110200bb3ddc 0xc400000003f9ffe3 0xb8800000007f3ffc

def z901 : W := mkw 0xebff77effa200101 0x7d7feefdff440020 0x1bfffffffc000004 0x037fffffff800000

def z902 : W := mkw 0x63ff76eeb0000000 0x0c7feeddd6000000 0x1bfffffffc000004 0x037fffffff800000

def z903 : W := mkw 0xb2ba2743890e3872 0x965744e87121c70e 0x20380703c00e3878 0xe40700e07801c70f

def z904 : W := mkw 0x615d73adf8000000 0x2c2bae75bf000000 0x1bfffffffc000004 0x037fffffff800000

def z905 : W := mkw 0xa3ff67eba8000000 0x147fecfd75000000 0x1bfffffffc000004 0x037fffffff800000

def z906 : W := mkw 0x9ea385732dc96fe3 0x13d470ae65b92dfc 0xdfa787f33fc9ffe7 0xbbf4f0fe67f93ffc

def z907 : W := mkw 0x96a385632d896a22 0x12d470ac65b12d44 0x1fa787f33fc9f807 0xa3f4f0fe67f93f00

def z908 : W := mkw 0x320eee0003bfb000 0xc641ddc00077f600 0x167fff0003fff803 0xe2cfffe0007fff00

def z909 : W := mkw 0xe2af77eff8000000 0x3c55eefdff000000 0x1ba7fffffc000004 0x0374ffffff800000

def z910 : W := mkw 0x1400881005dbfe62 0xc280110200bb7fcc 0x8400000003c9fe63 0xb080000000793fcc

def z911 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0x1bc7f8fc3fc1c005 0x0378ff1f87f83800

def z912 : W := mkw 0x4d45d0bc36e14781 0x49a8ba1786dc28f0 0xdbc7f8fc3fc00785 0x1b78ff1f87f800f0

def z913 : W := mkw 0x13f6cc0003bda000 0x427ed9800077b400 0x17ffff0003fff803 0xe2ffffe0007fff00

def z914 : W := mkw 0x0c00881006f7d781 0xc180110200defaf0 0xc400000003f7c783 0x58800000007ef8f0

def z915 : W := mkw 0x33f6d5055fad6aa8 0xc67edaa0abf5ad55 0xe987800fffc007fd 0x1d30f001fff800ff

def z916 : W := mkw 0x0c00881006f1cfa1 0x4180110200de39f4 0xc400000003f9ffe3 0xb8800000007f3ffc

def z917 : W := mkw 0x695c7a8cd2369110 0xed2b8f519a46d222 0x6058780cc0360198 0x4c0b0f019806c033

def z918 : W := mkw 0x320eee0002b3b000 0xc641ddc000567600 0x0607ff0003f1f803 0x20c0ffe0007e3f00

def z919 : W := mkw 0xc2a7556738000000 0x1854eaace7000000 0x1ba7fff33c000004 0x0374fffe67800000

def z920 : W := mkw 0x080000da836c0550 0x0100001b506d80aa 0xfc7800ffc3fe07fb 0xdf8f001ff87fc0ff

def z921 : W := mkw 0x4c05d8bc34d1c781 0x4980bb17869a38f0 0xdf87f8fc3fc1c787 0x1bf0ff1f87f838f0

def z922 : W := mkw 0x4945d8ac32b18181 0x4928bb1586563030 0x5fc7f8fc3ff1c187 0x0bf8ff1f87fe3830

def z923 : W := mkw 0x0c01983436f1c781 0x4180330686de38f0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z924 : W := mkw 0x13e6c40001892000 0x027cd88000312400 0x17e7ff0003c9f803 0xa2fcffe000793f00

def z925 : W := mkw 0x12a285530dc96e60 0x025450aa61b92dcc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z926 : W := mkw 0x1400881005dbfeea 0x0280110200bb7fdd 0x8400000003c9fe63 0xb080000000793fcc

def z927 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x1ba787f33fc1f805 0x2374f0fe67f83f00

def z928 : W := mkw 0x4c0111fffc404ff9 0x0980223fff8809ff 0xe80000fffc0007fc 0x1d00001fff8000ff

def z929 : W := mkw 0x0401803024c14600 0x00803006049828c0 0x9fa787f03fc9fe07 0xb3f4f0fe07f93fc0

def z930 : W := mkw 0xb6b38573adc96e62 0x36d670ae75b92dcc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z931 : W := mkw 0x9ea385732dc96f72 0x13d470ae65b92dee 0xffa787f33fc9ffff 0xbff4f0fe67f93fff

def z932 : W := mkw 0xe3ff77effa200000 0x3c7feefdff440000 0x1ffffffffff00007 0x03fffffffffe0000

def z933 : W := mkw 0xe15d73eff8000000 0x3c2bae7dff000000 0x1bdff8fffc000004 0x037bff1fff800000

def z934 : W := mkw 0xf3ff77effb2e3000 0xbe7feefdff65c600 0x1ffffffffffe3807 0xe3ffffffffffc700

def z935 : W := mkw 0xe3ff76eef0000000 0x3c7feeddde000000 0x1bdff8fcfc000004 0x037bff1f9f800000

def z936 : W := mkw 0x29f440da836c0550 0xc53e881b506d80aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z937 : W := mkw 0x4d45d0bc36e14701 0x49a8ba1786dc28e0 0x9fc7f8fc3fc1c607 0x13f8ff1f87f838c0

def z938 : W := mkw 0x96a385732dcd6e72 0x12d470ae65b9adce 0xbfa787f33fcffe7f 0xf7f4f0fe67f9ffcf

def z939 : W := mkw 0x33feee00019bb000 0xc67fddc000337600 0x17ffff0003c9f803 0xa2ffffe000793f00

def z940 : W := mkw 0xe3ff77eff9080040 0x3c7feefdff210008 0x1bfffffffc080064 0x837fffffff81000c

def z941 : W := mkw 0x1603843024c16600 0x02c0708604982cc0 0x9f8787f03fc1fe07 0x33f0f0fe07f83fc0

def z942 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x1ffffffffc09f806 0xa3ffffffff813f00

def z943 : W := mkw 0x140181312dc96e62 0x0280302625b92dcc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z944 : W := mkw 0xf3ff77eff90a386a 0x3e7feefdff21470d 0x3bfffffffc0e387c 0xe77fffffff81c70f

def z945 : W := mkw 0x615c7a8c12369000 0xcc2b8f518246d200 0x0058780c00360000 0x400b0f018006c000

def z946 : W := mkw 0x0d40881006f1c781 0x41a8110200de38f0 0xd5c0000003f1c783 0x1ab80000007e38f0

def z947 : W := mkw 0x1c00881006f1efa3 0x4380110200de3df4 0xc400000003f1ff83 0x38800000007e3ff0

def z948 : W := mkw 0x4d55d8bcb6f5c791 0x49aabb1796deb8f2 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z949 : W := mkw 0xe3ff77eff8000828 0x3c7feefdff000105 0x3bfffffffc00007c 0x077fffffff80000f

def z950 : W := mkw 0x33eeee0003bbb000 0xc67dddc000777600 0x17e7ff0003f9f803 0xa2fcffe0007f3f00

def z951 : W := mkw 0x09f440da836c0550 0x013e881b506d80aa 0xfffff8ffc3fe07fb 0xdfffff1ff87fc0ff

def z952 : W := mkw 0xf3ff77eff90e3828 0xbe7feefdff21c705 0x3bfffffffc0e387c 0xe77fffffff81c70f

def z953 : W := mkw 0xb2ba2743c90a386a 0x365744e87921470d 0x20380703c00e3878 0xe40700e07801c70f

def z954 : W := mkw 0x400550ac30000000 0x0800aa1586000000 0x0a07f8fc3c000004 0x0140ff1f87800000

def z955 : W := mkw 0xf3ff77eff8023000 0xbe7feefdff004600 0x1bfffffffc003804 0x237fffffff800700

def z956 : W := mkw 0x1400881007f9ee62 0x4280110200ff3dcc 0x8400000003f9fe63 0xb0800000007f3fcc

def z957 : W := mkw 0xe3ff77ef38000000 0x1c7feefde7000000 0x1bffffff3c000004 0x037fffffe7800000

def z958 : W := mkw 0x414550acf0000000 0x2828aa159e000000 0x1bc7f8fcfc000004 0x0378ff1f9f800000

def z959 : W := mkw 0x33feeeca83bfb050 0xc67fddd95077f60a 0x3fffffffc3fff87b 0xe7fffffff87fff0f

def z960 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x8b8787f33fc1fe65 0x3170f0fe67f83fcc

def z961 : W := mkw 0x1400881005dbfe62 0x0280110200bb7fcc 0x8400000003fffe63 0xf0800000007fffcc

def z962 : W := mkw 0x4d45d8bcb6f1c791 0x49a8bb1796de38f2 0xffc7f8fcfff1c79f 0x1ff8ff1f9ffe38f3

def z963 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x03dfff0003f7f801 0x607bffe0007eff00

def z964 : W := mkw 0x96b38573adcd6e72 0x12d670ae75b9adce 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z965 : W := mkw 0x9bf204da836c2552 0x137e409b506d84aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z966 : W := mkw 0x114cea0003bfb000 0xc2299d400077f600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z967 : W := mkw 0x040111357c404ea8 0x00802226af8809d5 0xe80000fffc0007fc 0x1d00001fff8000ff

def z968 : W := mkw 0xfff7c4faa3ed2552 0x3ffef89f547da4aa 0x018780f003c00001 0x0030f01e00780000

def z969 : W := mkw 0x4d45d8bc36f3dfa9 0x49a8bb1786de7bf5 0xdfc7f8fc3ff1ff87 0x3bf8ff1f87fe3ff0

def z970 : W := mkw 0x335eee0002b7b000 0xc66bddc00056f600 0x17dfff0003f7f803 0x62fbffe0007eff00

def z971 : W := mkw 0x23fe77cfd8000000 0x047fcef9fb000000 0x1bfffffffc000004 0x037fffffff800000

def z972 : W := mkw 0xe3f755eff8000000 0x3c7eeabdff000000 0x1bc7f8fffc000004 0x0378ff1fff800000

def z973 : W := mkw 0x1c00881007f9e781 0x4380110200ff3cf0 0xc400000003f9ff83 0xb8800000007f3ff0

def z974 : W := mkw 0xd3e755ef39082862 0x1a7ceabde721050c 0x1be7ffff3c083864 0xa37cffffe781070c

def z975 : W := mkw 0x0401983434d1c680 0x00803306869a38d0 0x9f87f8f03fc1c607 0x13f0ff1e07f838c0

def z976 : W := mkw 0xe60fff257c93daa9 0x7cc1ffe4af927b55 0x0207ff003c01f804 0x2040ffe007803f00

def z977 : W := mkw 0xe34f77ad78000000 0x3c69eef5af000000 0x0387fff03c000004 0x0070fffe07800000

def z978 : W := mkw 0x4d45d0bc32e10501 0x49a8ba17865c20a0 0x0387f8f03fc00005 0x0070ff1e07f80000

def z979 : W := mkw 0x04a181732dc94e60 0x0094302e65b929cc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z980 : W := mkw 0xc14d73eff8000000 0x3829ae7dff000000 0x1bfffffffc000004 0x037fffffff800000

def z981 : W := mkw 0xc14550eeb0000000 0x3828aa1dd6000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z982 : W := mkw 0xb2ba2743c90c2000 0xb65744e879218400 0x00380703c0000000 0x000700e078000000

def z983 : W := mkw 0x0409bb257c93daa8 0x00813764af927b55 0x0207ff003c01f804 0x2040ffe007803f00

def z984 : W := mkw 0xa2bb3767f8000000 0x345766ecff000000 0x1bfffffffc000004 0x037fffffff800000

def z985 : W := mkw 0x33feee0002b3b000 0xc67fddc000567600 0x17ffff0003f1f803 0x22ffffe0007e3f00

def z986 : W := mkw 0x0c00881006f1c781 0x4180110200de38f0 0x0000000003c1c001 0x0000000000783800

def z987 : W := mkw 0x82ab376778000000 0x105566ecef000000 0x1ba7fff33c000004 0x0374fffe67800000

def z988 : W := mkw 0x92ab3767790a386a 0x125566ecef21470d 0x3bfffffffc0e387c 0xe77fffffff81c70f

def z989 : W := mkw 0x1c00881007ffff72 0xc380110200ffffee 0xe400000003fffffb 0xfc800000007fffff

def z990 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x0787ff0003fff803 0xe0f0ffe0007fff00

def z991 : W := mkw 0x0c00881004d1c781 0x41801102009a38f0 0xc00000000001c780 0x18000000000038f0

def z992 : W := mkw 0xf60fff257c93faaa 0x3ec1ffe4af927f55 0x0207ff003c01f804 0x2040ffe007803f00

def z993 : W := mkw 0x3bfeee8803bfb100 0xc77fddd10077f620 0x57ffff0c03fff983 0xeaffffe1807fff30

def z994 : W := mkw 0x43e754ac30000000 0x087cea9586000000 0x1be7fffc3c000004 0x037cffff87800000

def z995 : W := mkw 0x0c00881006f1cfe3 0x4180110200de39fc 0xc400000003f1c7e3 0x18800000007e38fc

def z996 : W := mkw 0x494550ac30000181 0x0928aa1586000030 0x5bc7f8fc3c000184 0x0b78ff1f87800030

def z997 : W := mkw 0xe2bf77eff8000000 0x3c57eefdff000000 0x0a3ffffffc000004 0x0147ffffff800000

def z998 : W := mkw 0xc14551ad78000000 0x3828aa35af000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z999 : W := mkw 0x1346cc0002b1a000 0x4268d98000563400 0x17c7ff0003f1f803 0x22f8ffe0007e3f00

def z1000 : W := mkw 0x4145d0ac30810000 0x0828ba1586102000 0x1fc7f8fc3fc1c007 0x03f8ff1f87f83800

def z1001 : W := mkw 0x4d44c89806f1c781 0x49a8991300de38f0 0xc400000003f1c783 0x18800000007e38f0

def z1002 : W := mkw 0xdff7c4faa3ed2553 0x5bfef89f547da4aa 0x018780f003c00001 0x0030f01e00780000

def z1003 : W := mkw 0x41fd73eff8000000 0x083fae7dff000000 0x1bfffffffc000004 0x037fffffff800000

def z1004 : W := mkw 0x494550bc32600500 0x0928aa17864c00a0 0x1bc7f8fc3fc00005 0x0378ff1f87f80000

def z1005 : W := mkw 0x6d55d8bcb6f1c781 0x6daabb1796de38f0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z1006 : W := mkw 0x96a385736dc96e6a 0x12d470ae6db92dcd 0xbfa787f3ffc9fe7f 0xb7f4f0fe7ff93fcf

def z1007 : W := mkw 0x1c00881007fde781 0xc380110200ffbcf0 0xc400000003f1c783 0x18800000007e38f0

def z1008 : W := mkw 0xe3ff77eff8021000 0x3c7feefdff004200 0x1bfffffffc0e3804 0xe37fffffff81c700

def z1009 : W := mkw 0x320eee0003bfb000 0xc641ddc00077f600 0x0207ff0003c1f801 0x2040ffe000783f00

def z1010 : W := mkw 0x0c00881007f9c7c1 0x4180110200ff38f8 0xc400000003f9c7e3 0x98800000007f38fc

def z1011 : W := mkw 0xc3e755eff8000000 0x387ceabdff000000 0x1be7fffffc000004 0x037cffffff800000

def z1012 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0x9f87f8f03fc1c607 0x13f0ff1e07f838c0

def z1013 : W := mkw 0x0c00881006f3dfa9 0x4180110200de7bf5 0xc400000003f1ff83 0x38800000007e3ff0

def z1014 : W := mkw 0x6d55d8bc36f5c781 0xcdaabb1786deb8f0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z1015 : W := mkw 0x1400881005d9eee3 0x4280110200bb3ddc 0x8400000003c9fe63 0xb080000000793fcc

def z1016 : W := mkw 0x3bfeee0003bfb181 0xc77fddc00077f630 0x57ffff0003fff983 0xeaffffe0007fff30

def z1017 : W := mkw 0x695c7a8c52369189 0xcd2b8f518a46d231 0x6058780cc0360198 0x4c0b0f019806c033

def z1018 : W := mkw 0xe20f776778000000 0x3c41eeecef000000 0x0a07fff33c000004 0x0140fffe67800000

def z1019 : W := mkw 0x4d45d8bc32f18501 0x49a8bb17865e30a0 0x1fc7f8fc3ff1c007 0x03f8ff1f87fe3800

def z1020 : W := mkw 0x12aaae00019bb000 0x025555c000337600 0x17a7ff0003c9f803 0xa2f4ffe000793f00

def z1021 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xffc7f8fc3fffc7ff 0xdff8ff1f87fff8ff

def z1022 : W := mkw 0x4145d0ac32a10000 0x4828ba1586542000 0x1bc7f8fc3fc00005 0x0378ff1f87f80000

def z1023 : W := mkw 0x4545d8bc36f1c600 0x48a8bb1786de38c0 0x9fc7f8fc3ff1c607 0x13f8ff1f87fe38c0

def z1024 : W := mkw 0x0545c03024c14600 0x00a8b806049828c0 0x9fc7f8f03fc1c607 0x13f8ff1e07f838c0

def z1025 : W := mkw 0x33feee4283bfb050 0xc67fddc85077f60a 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1026 : W := mkw 0xc2ab37eff8000000 0x385566fdff000000 0x1bfffffffc000004 0x037fffffff800000

def z1027 : W := mkw 0xc40111773c404ee3 0x1880222ee78809dc 0x880000f33c000664 0x1100001e678000cc

def z1028 : W := mkw 0xcc0111fffc404fe3 0x3980223fff8809fc 0xc80000fffc0007e4 0x1900001fff8000fc

def z1029 : W := mkw 0x23feee0002b39000 0x447fddc000567200 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1030 : W := mkw 0x960385732cc16e62 0x12c070ae65982dcc 0x9f8787f33fc1fe67 0x33f0f0fe67f83fcc

def z1031 : W := mkw 0x694c7a8c12329181 0xcd298f5182465230 0x4040780c00300180 0x08080f0180060030

def z1032 : W := mkw 0x1c00881007f9e7c3 0x4380110200ff3cf8 0xc400000003f1c783 0x18800000007e38f0

def z1033 : W := mkw 0x0144c80002b18000 0x4028990000563000 0x17e7ff0003f9f803 0xa2fcffe0007f3f00

def z1034 : W := mkw 0x96a38573adc96e72 0x12d470ae75b92dce 0xbfa787f3ffc9fe7f 0xb7f4f0fe7ff93fcf

def z1035 : W := mkw 0x000019051c10caa0 0x00000320a3821954 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z1036 : W := mkw 0xbff7c4faa3ed2552 0xd7fef89f547da4aa 0x018780f003c00001 0x0030f01e00780000

def z1037 : W := mkw 0xe3ff77effb2c0000 0x3c7feefdff658000 0x1bffffffffc00005 0x037ffffffff80000

def z1038 : W := mkw 0xebff77effb2c0110 0x3d7feefdff658022 0x7ffffffffffe019f 0xcfffffffffffc033

def z1039 : W := mkw 0xa2ba2743c90c0050 0x345744e87921800a 0x00380703c0000000 0x000700e078000000

def z1040 : W := mkw 0xb2ba2743c90e3050 0xb65744e87921c60a 0x20380703c00e3878 0xe40700e07801c70f

def z1041 : W := mkw 0x0008aa0000939000 0x0001154000127200 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1042 : W := mkw 0xe3ff77eff90e1878 0x3c7feefdff21c30f 0x3bfffffffc0e387c 0xe77fffffff81c70f

def z1043 : W := mkw 0x840111777c404eea 0x1080222eef8809dd 0x880000f33c000664 0x1100001e678000cc

def z1044 : W := mkw 0x0400881004d1c680 0x00801102009a38d0 0xc400000003f1c783 0x18800000007e38f0

def z1045 : W := mkw 0x695c7a8c92369191 0xcd2b8f519246d232 0x6058780cc0360198 0x4c0b0f019806c033

def z1046 : W := mkw 0x32aee60001892000 0x0655dcc000312400 0x17a7ff0003c9f803 0xa2f4ffe000793f00

def z1047 : W := mkw 0x0c00881007fdc7d1 0x4180110200ffb8fa 0xc400000003f1c783 0x18800000007e38f0

def z1048 : W := mkw 0x63ff77ad78000000 0x0c7feef5af000000 0x1bfffffffc000004 0x037fffffff800000

def z1049 : W := mkw 0x2bf644da836c0550 0x057ec89b506d80aa 0xfdff80ffc3fe07fb 0xdfbff01ff87fc0ff

def z1050 : W := mkw 0xe2af776778000000 0x3c55eeecef000000 0x0387fff03c000004 0x0070fffe07800000

def z1051 : W := mkw 0x4545d0bc30c10400 0x08a8ba1786182080 0x1bc7f8fc3fc00005 0x0378ff1f87f80000

def z1052 : W := mkw 0x0c00881006f1c781 0x4180110200de38f0 0xe400000003ffc7fb 0xdc800000007ff8ff

def z1053 : W := mkw 0x334eee0002b3b000 0xc669ddc000567600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1054 : W := mkw 0xb3feee4203bfb042 0xd67fddc84077f608 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1055 : W := mkw 0x0c00881007fdc781 0x4180110200ffb8f0 0xc400000003ffc783 0xd8800000007ff8f0

def z1056 : W := mkw 0xe35f77adf8000000 0x3c6beef5bf000000 0x1bdffffcfc000004 0x037bffff9f800000

def z1057 : W := mkw 0xe20f77eff8000000 0x3c41eefdff000000 0x1a7ffffffc000004 0x034fffffff800000

def z1058 : W := mkw 0x3bfeee8883bfb110 0xc77fddd11077f622 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1059 : W := mkw 0xcc0111fffc404f72 0x3980223fff8809ee 0xe80000fffc0007fc 0x1d00001fff8000ff

def z1060 : W := mkw 0x4c00989c16f1c781 0x4980131382de38f0 0xc400000c03f1c783 0x18800001807e38f0

def z1061 : W := mkw 0x0c00881006f1c781 0x4180110200de38f0 0xdc40000c03f1c783 0x1b880001807e38f0

def z1062 : W := mkw 0x0c00881006f1c7d1 0x4180110200de38fa 0xe400000003f1c7fb 0x1c800000007e38ff

def z1063 : W := mkw 0xebff77eff8000110 0x3d7feefdff000022 0x7bfffffffc00019c 0x0f7fffffff800033

def z1064 : W := mkw 0x92aa2743090a3862 0x125544e86121470c 0x00380703000e3860 0xe00700e06001c70c

def z1065 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xcb87f8fc3fc1c785 0x1970ff1f87f838f0

def z1066 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x9fffff0303fffe63 0xf3ffffe0607fffcc

def z1067 : W := mkw 0xe3f754eeb0000000 0x3c7eea9dd6000000 0x1bfff8fffc000004 0x037fff1fff800000

def z1068 : W := mkw 0x73feee8883bfb000 0xee7fddd11077f600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1069 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x03bfff0003cff801 0xe077ffe00079ff00

def z1070 : W := mkw 0xe3ff77eff8000088 0x3c7feefdff000011 0x7bfffffffc00019c 0x0f7fffffff800033

def z1071 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x0b87fffffc000004 0x0170ffffff800000

def z1072 : W := mkw 0x3bfeeeca83bfb150 0xc77fddd95077f62a 0x77ffff0fc3fff9fb 0xeeffffe1f87fff3f

def z1073 : W := mkw 0x96b38573adcd6e72 0x12d670ae75b9adce 0xffff87ffffffffff 0xfffff0ffffffffff

def z1074 : W := mkw 0x1800881007fffff8 0xc300110200ffffff 0xe400000003fffffb 0xfc800000007fffff

def z1075 : W := mkw 0x01f000ca832c0000 0x003e001950658000 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1076 : W := mkw 0xe3ff77effa240000 0x3c7feefdff448000 0x1bfffffffc360004 0x437fffffff86c000

def z1077 : W := mkw 0xebff77effa200100 0x3d7feefdff440020 0x5bfffffffc300184 0x0b7fffffff860030

def z1078 : W := mkw 0x0944d89c16f1c780 0x41289b1382de38f0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z1079 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x09dff8fffc000004 0x013bff1fff800000

def z1080 : W := mkw 0x96a3847225c96642 0x12d4708e44b92cc8 0x9fa787f03fc9fe07 0xb3f4f0fe07f93fc0

def z1081 : W := mkw 0x33fee600018f3000 0x867fdcc00031e600 0x17ffff0003cff803 0xe2ffffe00079ff00

def z1082 : W := mkw 0x3bfeeeca83bfb110 0xc77fddd95077f622 0x7fffffffc3fff99b 0xeffffffff87fff33

def z1083 : W := mkw 0x41f550ac332c0000 0x083eaa1586658000 0x1ffff8fc3ffe0007 0xc3ffff1f87ffc000

def z1084 : W := mkw 0x1c00881007fff7d1 0xc380110200fffefa 0xe400000003fffffb 0xfc800000007fffff

def z1085 : W := mkw 0x0001102430000000 0x0000220486000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z1086 : W := mkw 0x840111773c404ee2 0x1080222ee78809dc 0xc80000ff3c0007e4 0x1900001fe78000fc

def z1087 : W := mkw 0x414d73ad78021828 0x0829ae75af004305 0x3bfffffffc0e387c 0xe77fffffff81c70f

def z1088 : W := mkw 0xc40111ff3c404e62 0x1880223fe78809cc 0x880000ff3c000664 0x1100001fe78000cc

def z1089 : W := mkw 0x33fee60003ad2000 0xc67fdcc00075a400 0x17ffff0003c9f803 0xa2ffffe000793f00

def z1090 : W := mkw 0x92aa274349082862 0x125544e86921050c 0x00380703c0083860 0xa00700e07801070c

def z1091 : W := mkw 0xe3ff776778000000 0x3c7feeecef000000 0x1bfffff33c000004 0x037ffffe67800000

def z1092 : W := mkw 0x4945d8bc32f18500 0x4928bb17865e30a0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z1093 : W := mkw 0x63ff76acf0000000 0x2c7feed59e000000 0x1bfffffcfc000004 0x037fffff9f800000

def z1094 : W := mkw 0xf3ff77eff9082042 0x3e7feefdff210408 0x1bfffffffc000004 0x037fffffff800000

def z1095 : W := mkw 0xebff77effa240110 0x3d7feefdff448022 0xfffffffffc3e07fe 0xdfffffffff87c0ff

def z1096 : W := mkw 0xe3ff77eff8021828 0x3c7feefdff004305 0xfffffffffc3e3ffe 0xffffffffff87c7ff

def z1097 : W := mkw 0x0d40889806f1c781 0x41a8111300de38f0 0xc440000c03f1c783 0x18880001807e38f0

def z1098 : W := mkw 0x0d45c83026f1c781 0x41a8b90604de38f0 0xdfc7f8f03ff1c787 0x1bf8ff1e07fe38f0

def z1099 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0x17c7f8f03ff1c007 0x02f8ff1e07fe3800

def z1100 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x9fff87ffffc9fe67 0xb3fff0fffff93fcc

def z1101 : W := mkw 0x16a385312dc96e20 0x02d470a625b92dc4 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z1102 : W := mkw 0xcc0111fffc404fa9 0x3980223fff8809f5 0xe80000fffc0007fc 0x1d00001fff8000ff

def z1103 : W := mkw 0x960385312cc16e22 0x12c070a625982dc4 0x038787f03fc1f805 0x2070f0fe07f83f00

def z1104 : W := mkw 0x414550ac30000000 0x0828aa1586000000 0xdfc7f8fc3c300786 0x1bf8ff1f878600f0

def z1105 : W := mkw 0x13faae0003bfb000 0x027f55c00077f600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1106 : W := mkw 0x3bf204da836c2550 0x877e409b506d84aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1107 : W := mkw 0x4d55d8bcb6f5c791 0x49aabb1796deb8f2 0xfffff8ffffffc7ff 0xdfffff1ffffff8ff

def z1108 : W := mkw 0x1400881007fffeea 0xc280110200ffffdd 0xe400000003fffffb 0xfc800000007fffff

def z1109 : W := mkw 0x09400098036c0550 0x01280013006d80aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1110 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x77ffff0cc3fff99b 0xeeffffe1987fff33

def z1111 : W := mkw 0x4c0198bc34d1c781 0x09803317869a38f0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z1112 : W := mkw 0x695c7a8cd2329189 0x6d2b8f519a465231 0x6058780cc0360198 0x4c0b0f019806c033

def z1113 : W := mkw 0x0009332578000000 0x00012664af000000 0x1bfffffffc000004 0x037fffffff800000

def z1114 : W := mkw 0x23ff662020000000 0x047fecc404000000 0x1bfffff03c000004 0x037ffffe07800000

def z1115 : W := mkw 0x000833055c004a20 0x00010660ab800944 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z1116 : W := mkw 0x4d45d8bc36f1cfe3 0x49a8bb1786de39fc 0xdfc7f8fc3ff1c7e7 0x1bf8ff1f87fe38fc

def z1117 : W := mkw 0x0c00881006f5c791 0x4180110200deb8f2 0xe400000003f7c79b 0x5c800000007ef8f3

def z1118 : W := mkw 0x0545d83436f1c680 0x40a8bb0686de38d0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z1119 : W := mkw 0xb3ff6763290e3862 0x967fecec6521c70c 0x1bfffff33c0e3864 0xe37ffffe6781c70c

def z1120 : W := mkw 0x4d45d8bc32f18581 0x49a8bb17865e30b0 0x5bc7f8fc3ff00185 0x0b78ff1f87fe0030

def z1121 : W := mkw 0xf3ff77eff90c2872 0x3e7feefdff21850e 0x3bfffffffc0e387c 0xe77fffffff81c70f

def z1122 : W := mkw 0x4d45d8bc36f3dfa9 0x49a8bb1786de7bf5 0xfffff8ffffffffff 0xffffff1fffffffff

def z1123 : W := mkw 0x615550acb0000000 0x2c2aaa1596000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z1124 : W := mkw 0xe3ff77eff8000050 0x3c7feefdff00000a 0x3bfffffffc00007c 0x077fffffff80000f

def z1125 : W := mkw 0x33feee0003b9a000 0x467fddc000773400 0x17ffff0003f9f803 0xa2ffffe0007f3f00

def z1126 : W := mkw 0x33feee00019bb000 0x067fddc000337600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1127 : W := mkw 0x7ff7c4faa3ed2551 0xcffef89f547da4aa 0x018780f003c00001 0x0030f01e00780000

def z1128 : W := mkw 0x83fb37eff8000000 0x107f66fdff000000 0x1bfffffffc000004 0x037fffffff800000

def z1129 : W := mkw 0xb2ba2743c9082042 0x365744e879210408 0x00380703c0000000 0x000700e078000000

def z1130 : W := mkw 0xf3ff77eff90e3050 0xbe7feefdff21c60a 0x3bfffffffc0e387c 0xe77fffffff81c70f

def z1131 : W := mkw 0x0950009882640510 0x012a0013104c80a2 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1132 : W := mkw 0x41f550ac30000000 0x083eaa1586000000 0x1bfff8fc3c000004 0x037fff1f87800000

def z1133 : W := mkw 0x0405c83024d1c600 0x4080b906049a38c0 0x9f87f8f03fc1c607 0x13f0ff1e07f838c0

def z1134 : W := mkw 0xc3f755efb8000000 0x187eeabdf7000000 0x1bfffffffc000004 0x037fffffff800000

def z1135 : W := mkw 0x4545d8bc34d1c681 0x48a8bb17869a38d0 0x9fc7f8fc3fc1c607 0x13f8ff1f87f838c0

def z1136 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x03dffffcfc000004 0x007bffff9f800000

def z1137 : W := mkw 0x014cea0002b39000 0x40299d4000567200 0x17c7ff0003f1f803 0x22f8ffe0007e3f00

def z1138 : W := mkw 0x0bf204da836c0550 0x017e409b506d80aa 0xffff87ffc3fe07fb 0xdffff0fff87fc0ff

def z1139 : W := mkw 0x1c00881007fffffa 0x0380110200ffffff 0xe400000003fffffb 0xfc800000007fffff

def z1140 : W := mkw 0x82a305732d484e60 0x105460ae65a909cc 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z1141 : W := mkw 0xfbf7c4faa3ed2550 0xff7ef89f547da4aa 0x018780f003c00001 0x0030f01e00780000

def z1142 : W := mkw 0x634f76ac30000000 0x0c69eed586000000 0x1bc7fffc3c000004 0x0378ffff87800000

def z1143 : W := mkw 0x4d45d8bc36f7d781 0xc9a8bb1786defaf0 0xdfc7f8fc3ff7c787 0x5bf8ff1f87fef8f0

def z1144 : W := mkw 0xe34f77eff8000000 0x3c69eefdff000000 0x1bc7fffffc000004 0x0378ffffff800000

def z1145 : W := mkw 0x414550ac30000000 0x0828aa1586000000 0x1bfff8fffc000004 0x037fff1fff800000

def z1146 : W := mkw 0x33fee60003ad2000 0x067fdcc00075a400 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1147 : W := mkw 0xe3f755efb8000000 0x3c7eeabdf7000000 0x1be7ffff3c000004 0x037cffffe7800000

def z1148 : W := mkw 0x414551ad38000000 0x0828aa35a7000000 0x1be7ffff3c000004 0x037cffffe7800000

def z1149 : W := mkw 0xa2ba2743c9080040 0x345744e879210008 0x00380703c0080060 0x800700e07801000c

def z1150 : W := mkw 0x4d45d8bc36f1cfa1 0x49a8bb1786de39f4 0xdfc7f8fc3ff9ffe7 0xbbf8ff1f87ff3ffc

def z1151 : W := mkw 0x12aaa60001892000 0x025554c000312400 0x17ffff0003c9f803 0xa2ffffe000793f00

def z1152 : W := mkw 0x3bfeee0003bfb110 0xc77fddc00077f622 0x77ffff0003fff99b 0xeeffffe0007fff33

def z1153 : W := mkw 0x1c00881007ffffe3 0xc380110200fffffc 0xc400000003ffffe3 0xf8800000007ffffc

def z1154 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x1bc7fffc3c000004 0x0378ffff87800000

def z1155 : W := mkw 0xa3ff776778000000 0x147feeecef000000 0x1bfffffffc000004 0x037fffffff800000

def z1156 : W := mkw 0x960385312dc96e62 0x12c070a625b92dcc 0x9f8787f03fc9fe67 0xb3f0f0fe07f93fcc

def z1157 : W := mkw 0x415550acb0000000 0x082aaa1596000000 0x1bdff8fcfc000004 0x037bff1f9f800000

def z1158 : W := mkw 0x4d45d0bc32e10501 0x49a8ba17865c20a0 0xdfc7f8fc3ff00787 0x1bf8ff1f87fe00f0

def z1159 : W := mkw 0xe3ff77eff90c0050 0x3c7feefdff21800a 0xfffffffffc3e07fe 0xdfffffffff87c0ff

def z1160 : W := mkw 0x00b00052814c0450 0x0016000a5029808a 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1161 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0xdfffff0c03ffff83 0xfbffffe1807ffff0

def z1162 : W := mkw 0x13eeee0003bbb000 0x427dddc000777600 0x17ffff0003fff803 0xe2ffffe0007fff00

def z1163 : W := mkw 0x334eee0002b3b000 0xc669ddc000567600 0x0387ff0003c1f801 0x2070ffe000783f00

def z1164 : W := mkw 0x00082b010c12da20 0x0001056021825b44 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z1165 : W := mkw 0x4d45d8bcf6f1c781 0x69a8bb179ede38f0 0xdfc7f8fcfff1c787 0x1bf8ff1f9ffe38f0

def z1166 : W := mkw 0x96a3857329c92442 0x12d470ae65392488 0x1fa787f33fc9f807 0xa3f4f0fe67f93f00

def z1167 : W := mkw 0x0c00881006f3d789 0x4180110200de7af1 0xe400000003f7c79b 0x5c800000007ef8f3

def z1168 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x9fff87f33ffffe67 0xf3fff0fe67ffffcc

def z1169 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xdfe7f8ff3ff9c7e7 0x9bfcff1fe7ff38fc

def z1170 : W := mkw 0xf20fff257c93faa8 0xfe41ffe4af927f55 0x0207ff003c01f804 0x2040ffe007803f00

def z1171 : W := mkw 0x69f440da836c0550 0x2d3e881b506d80aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1172 : W := mkw 0x4d45d0bc36e14700 0x09a8ba1786dc28e0 0xdfc7f8fc3ff1c787 0x1bf8ff1f87fe38f0

def z1173 : W := mkw 0xe3f754eeb0000000 0x3c7eea9dd6000000 0x0387f8f03c000004 0x0070ff1e07800000

def z1174 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0x43c7f8fc3ff1c185 0x0878ff1f87fe3830

def z1175 : W := mkw 0x960385312cc16e22 0x12c070a625982dc4 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z1176 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xffc7f8fffff1c7ff 0x1ff8ff1ffffe38ff

def z1177 : W := mkw 0xe3ff77eff8000820 0x3c7feefdff000104 0x1bfffffffc083864 0xa37fffffff81070c

def z1178 : W := mkw 0x00083b0558129000 0x00010760ab025200 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z1179 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x9ffffffffc080666 0x93ffffffff8100cc

def z1180 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x1ba7fff33c000004 0x0374fffe67800000

def z1181 : W := mkw 0x4d45d8bc36f1cfa9 0x49a8bb1786de39f5 0xffc7f8fc3ff1c7ff 0x1ff8ff1f87fe38ff

def z1182 : W := mkw 0x32beee00019fb000 0xc657ddc00033f600 0x17bfff0003cff803 0xe2f7ffe00079ff00

def z1183 : W := mkw 0xa3ff6763e8000000 0x347fecec7d000000 0x1bfffff3fc000004 0x037ffffe7f800000

def z1184 : W := mkw 0x0400881004d3dea8 0x00801102009a7bd5 0xe400000003fffffb 0xfc800000007fffff

def z1185 : W := mkw 0x33feee0083bfb010 0xc67fddc01077f602 0x37ffff00c3fff81b 0xe6ffffe0187fff03

def z1186 : W := mkw 0xb2ba2743c90e3828 0xb65744e87921c705 0x20380703c00e3878 0xe40700e07801c70f

def z1187 : W := mkw 0x00083a041412d280 0x0001074082825a50 0xfe787f0ffc3ffffe 0xffcf0fe1ff87ffff

def z1188 : W := mkw 0xe20f77ad78000000 0x3c41eef5af000000 0x0a07fffc3c000004 0x0140ffff87800000

def z1189 : W := mkw 0x32aeee0003bfb000 0xc655ddc00077f600 0x17a7ff0003fff803 0xe2f4ffe0007fff00

def z1190 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0xdfe787ff3ff9ffe7 0xbbfcf0ffe7ff3ffc

def z1191 : W := mkw 0x494550ac32200101 0x4928aa1586440020 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z1192 : W := mkw 0x4405d03434c14600 0x0880ba06869828c0 0x9f87f8f03fc1c607 0x13f0ff1e07f838c0

def z1193 : W := mkw 0x92ba2743c90e387a 0x125744e87921c70f 0x20380703c00e3878 0xe40700e07801c70f

def z1194 : W := mkw 0x0c00881006f1cfa9 0x4180110200de39f5 0xe400000003f1c7fb 0x1c800000007e38ff

def z1195 : W := mkw 0x33feee4283bfb000 0xc67fddc85077f600 0x17ffff03c3fff803 0xe2ffffe0787fff00

def z1196 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x17a787f03fc9f807 0xa2f4f0fe07f93f00

def z1197 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xdffff8fc3fffc787 0xdbffff1f87fff8f0

def z1198 : W := mkw 0x4405d83434d1c681 0x4880bb06869a38d0 0x0387f8f03fc1c005 0x0070ff1e07f83800

def z1199 : W := mkw 0xe3ff77eff8040010 0x3c7feefdff008002 0x3bfffffffc06001c 0x477fffffff80c003

def z1200 : W := mkw 0xc14551ef38000000 0x1828aa3de7000000 0x1bc7f8ff3c000004 0x0378ff1fe7800000

def z1201 : W := mkw 0xc3ef77ef78000000 0x187deefdef000000 0x1bfffffffc000004 0x037fffffff800000

def z1202 : W := mkw 0x3ebaae1007fff781 0xc7d755c200fffef0 0xc438070003ffff83 0xf88700e0007ffff0

def z1203 : W := mkw 0x8c0111fffc404ffa 0x1180223fff8809ff 0xe80000fffc0007fc 0x1d00001fff8000ff

def z1204 : W := mkw 0xc3e754ee30000000 0x187cea9dc6000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z1205 : W := mkw 0x4d4550bc36604781 0x09a8aa1786cc08f0 0xdfc7f8fc3ff00787 0x1bf8ff1f87fe00f0

def z1206 : W := mkw 0xe3ff77eff8000000 0x3c7feefdff000000 0x3bfffffffc0e007c 0xc77fffffff81c00f

def z1207 : W := mkw 0x4d55d8bc36f5c781 0x49aabb1786deb8f0 0xdfdff8fc3ff7c787 0x5bfbff1f87fef8f0

def z1208 : W := mkw 0xa2af676328000000 0x1455ecec65000000 0x1ba7fff33c000004 0x0374fffe67800000

def z1209 : W := mkw 0x33feeeca83bfb000 0xc67fddd95077f600 0xffffffffc3fffffb 0xfffffffff87fffff

def z1210 : W := mkw 0x4d45d8bc36f1c781 0x49a8bb1786de38f0 0xffdff8fcfff7c79f 0x5ffbff1f9ffef8f3

def z1211 : W := mkw 0x1c00881007fdeff3 0x4380110200ffbdfe 0xe400000003fffffb 0xfc800000007fffff

def z1212 : W := mkw 0xf3ff77eff90c2000 0xbe7feefdff218400 0x1bfffffffc000004 0x037fffffff800000

def z1213 : W := mkw 0x414550bc30400400 0x0828aa1786080080 0x9fc7f8fc3fc00607 0x13f8ff1f87f800c0

def z1214 : W := mkw 0x0401883024d1c600 0x00803106049a38c0 0x9fc7f8f03ff1c607 0x13f8ff1e07fe38c0

def z1215 : W := mkw 0x1c00881007ffffa9 0xc380110200fffff5 0xe400000003fffffb 0xfc800000007fffff

def z1216 : W := mkw 0x494c7a8c12329181 0x49298f5182465230 0x4058780c00360180 0x480b0f018006c030

def z1217 : W := mkw 0x01f000da81480440 0x003e001b50290088 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1218 : W := mkw 0x614d72ac70000000 0x2c29ae558e000000 0x1bc7f8fc3c000004 0x0378ff1f87800000

def z1219 : W := mkw 0x96a385732dc96e62 0x12d470ae65b92dcc 0x878787f03fc9fe67 0xb0f0f0fe07f93fcc

def z1220 : W := mkw 0xe35f77eff8000000 0x3c6beefdff000000 0x0a5ffffffc000004 0x014bffffff800000

def z1221 : W := mkw 0xb2ba2743090e3000 0x965744e86121c600 0x00380703000e3800 0xe00700e06001c700

def z1222 : W := mkw 0x4c0111bd7c404fa9 0x09802237af8809f5 0xc80000fc3c000784 0x1900001f878000f0

def z1223 : W := mkw 0x08a000da81480550 0x0114001b502900aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1224 : W := mkw 0x33f6cc0003bda000 0xc67ed9800077b400 0x17e7ff0003f9f803 0xa2fcffe0007f3f00

def z1225 : W := mkw 0x0c00881006f1c781 0x4180110200de38f0 0xfc78000fc3ffc7fb 0xdf8f0001f87ff8ff

def z1226 : W := mkw 0x16a3847225c96640 0x02d4708e44b92cc8 0x9fa787f33fc9fe67 0xb3f4f0fe67f93fcc

def z1227 : W := mkw 0x4545d8ac36b1c281 0x48a8bb1586d63850 0x1fc7f8fc3ff1c007 0x03f8ff1f87fe3800

def z1228 : W := mkw 0xb6baaf530ffffe62 0xd6d755ea61ffffcc 0x8438070303fffe63 0xf08700e0607fffcc

def z1229 : W := mkw 0x094000da82600550 0x0128001b504c00aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1230 : W := mkw 0xc00551eff8000000 0x3800aa3dff000000 0x0a07f8fffc000004 0x0140ff1fff800000

def z1231 : W := mkw 0xabf204da836c0550 0x357e409b506d80aa 0xfdf800ffc3fe07fb 0xdfbf001ff87fc0ff

def z1232 : W := mkw 0x33feee4283bfb050 0xc67fddc85077f60a 0xffffff0fc3fffffb 0xffffffe1f87fffff

def z1233 : W := mkw 0x33feee0003bfb000 0xc67fddc00077f600 0x17c7ff0003f1f803 0x22f8ffe0007e3f00

def z1234 : W := mkw 0xe3ff77effb2c0050 0x3c7feefdff65800a 0x3ffffffffffe007f 0xc7ffffffffffc00f

def z1235 : W := mkw 0xd60fff257c93faab 0x5ac1ffe4af927f55 0x0207ff003c01f804 0x2040ffe007803f00

def z1236 : W := mkw 0x33feee0003bfb050 0xc67fddc00077f60a 0x37ffff0003fff87b 0xe6ffffe0007fff0f

def z1237 : W := mkw 0x92aa2743490a386a 0x125544e86921470d 0x0020070300083860 0xa00400e06001070c

def z1238 : W := mkw 0x4d45c8b826f1c701 0x49a8b91704de38e0 0x9fc7f8f03ff1c607 0x13f8ff1e07fe38c0

def z1239 : W := mkw 0xb2ba2743c90e3862 0xb65744e87921c70c 0x00380703c00e3860 0xe00700e07801c70c

def z1240 : W := mkw 0xebff77effb2c0150 0x3d7feefdff65802a 0x7bfffffffc3e01fc 0xcf7fffffff87c03f

def z1241 : W := mkw 0xe3ff76eeb0000000 0x3c7feeddd6000000 0x1bfffffc3c000004 0x037fffff87800000

def z1242 : W := mkw 0x32baae00019fb000 0x865755c00033f600 0x17ffff0003fff803 0xe2ffffe0007fff00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z7,z2,z3,z4,z5,z6]),(0,[z0,z2,z8,z3,z4,z9,z6]),(0,[z10,z0,z2,z3,z11,z4,z5])],[(0,[z12,z0,z2,z3,z13,z5,z6]),(0,[z0,z2,z3,z14,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z5,z15]),(0,[z0,z16,z2,z3,z5,z17,z6]),(0,[z0,z18,z2,z3,z4,z5,z19]),(0,[z0,z2,z20,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z21]),(0,[z0,z2,z3,z11,z22,z4,z5])],[(0,[z0,z2,z3,z4,z23,z5,z6]),(1,[z0,z3,z4,z24,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z25]),(0,[z0,z2,z26,z27,z4,z5,z6])],[(0,[z28,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z29,z26,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z15])],[(0,[z0,z30,z2,z3,z4,z31,z6]),(0,[z0,z2,z3,z4,z5,z6,z32]),(0,[z0,z2,z33,z3,z4,z5,z9]),(0,[z0,z2,z3,z4,z5,z34,z6])],[(0,[z0,z2,z3,z4,z5,z5,z6]),(0,[z0,z2,z35,z3,z4,z5,z6]),(0,[z0,z2,z33,z3,z4,z5,z36]),(0,[z0,z2,z3,z37,z4,z5,z6]),(0,[z0,z2,z38,z3,z4,z5,z6]),(0,[z0,z39,z2,z33,z3,z4,z5]),(0,[z0,z2,z40,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z17,z6,z41])],[(0,[z42,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z43,z6]),(0,[z0,z44,z2,z3,z4,z5,z6]),(0,[z0,z45,z46,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z47,z5,z6]),(0,[z0,z2,z3,z4,z48,z5,z6]),(0,[z0,z2,z49,z3,z4,z5,z50])],[(0,[z0,z2,z3,z4,z51,z5,z6]),(0,[z0,z2,z33,z3,z52,z4,z5]),(0,[z0,z53,z2,z3,z4,z5,z6]),(0,[z54,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z55,z5,z6]),(0,[z0,z2,z3,z56,z57,z5,z6]),(0,[z0,z2,z3,z4,z5,z58,z6]),(1,[z0,z2,z3,z59,z4,z5]),(1,[z0,z2,z60,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z61,z6]),(0,[z0,z2,z33,z3,z11,z4,z5]),(0,[z0,z2,z3,z4,z5,z62,z6]),(0,[z63,z0,z2,z33,z3,z4,z5]),(1,[z0,z2,z3,z5,z64,z6])],[(0,[z0,z2,z65,z3,z4,z5,z6]),(0,[z0,z66,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z67,z4,z5,z6]),(1,[z0,z2,z8,z4,z68,z6])],[(0,[z0,z2,z69,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z70]),(0,[z0,z2,z3,z4,z5,z6,z71]),(0,[z0,z72,z2,z3,z5,z17,z6])],[(0,[z0,z2,z3,z73,z4,z5,z6]),(0,[z0,z2,z3,z4,z74,z5,z6]),(0,[z0,z2,z3,z4,z5,z75,z6]),(1,[z0,z2,z76,z3,z4,z5])],[(0,[z77,z78,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z79,z6]),(0,[z0,z2,z3,z80,z4,z5,z6]),(0,[z0,z2,z81,z3,z4,z5,z6]),(0,[z0,z2,z3,z82,z4,z5,z6])],[(0,[z0,z2,z3,z4,z83,z5,z6]),(0,[z0,z3,z4,z31,z5,z84,z6]),(0,[z0,z2,z3,z11,z4,z5,z84]),(1,[z0,z2,z3,z4,z5,z85]),(1,[z0,z2,z3,z4,z5,z86])],[(0,[z0,z2,z3,z4,z5,z6,z87]),(0,[z88,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z89,z5,z6])],[(0,[z90,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z91,z6]),(0,[z0,z2,z3,z4,z5,z6,z92]),(0,[z0,z2,z8,z3,z11,z4,z5]),(0,[z0,z2,z3,z4,z93,z5,z6])]],
   [[(0,[z94,z0,z2,z3,z4,z5,z6]),(0,[z95,z0,z2,z3,z11,z4,z5]),(0,[z0,z39,z2,z3,z5,z17,z6])],[(0,[z12,z2,z96,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z97]),(0,[z78,z0,z2,z3,z56,z5,z6]),(0,[z0,z2,z98,z3,z4,z5,z6]),(0,[z0,z2,z33,z33,z3,z4,z5])],[(0,[z0,z2,z3,z4,z56,z5,z6]),(1,[z0,z2,z99,z4,z5,z6]),(0,[z0,z2,z100,z3,z4,z5,z6]),(0,[z0,z2,z101,z3,z11,z4,z5])],[(0,[z12,z0,z102,z3,z4,z5,z6]),(0,[z0,z2,z3,z103,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z104]),(0,[z0,z2,z3,z4,z5,z105,z6]),(0,[z0,z2,z3,z106,z4,z5,z6]),(0,[z0,z2,z107,z3,z4,z5,z6]),(0,[z0,z2,z33,z8,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z108,z6]),(0,[z0,z2,z49,z4,z5,z6,z21]),(0,[z0,z109,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z55,z6]),(0,[z0,z2,z3,z4,z5,z110,z6]),(0,[z0,z111,z2,z3,z4,z5,z6]),(0,[z0,z2,z112,z3,z4,z5,z6]),(0,[z0,z2,z33,z113,z3,z4,z5]),(0,[z0,z2,z33,z3,z4,z114,z5])],[(0,[z0,z2,z3,z4,z115,z5,z6]),(0,[z0,z2,z3,z4,z5,z116,z6]),(0,[z0,z2,z3,z4,z24,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z117]),(0,[z0,z72,z16,z3,z4,z5,z6]),(0,[z0,z2,z3,z118,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z119])],[(0,[z78,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z120]),(0,[z0,z2,z121,z3,z4,z5,z6]),(0,[z0,z2,z4,z68,z5,z9,z6])],[(0,[z12,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z4,z5,z6]),(0,[z0,z2,z3,z52,z56,z5,z6]),(0,[z0,z2,z3,z11,z56,z5,z6]),(0,[z0,z2,z3,z4,z122,z5,z6]),(0,[z0,z2,z123,z3,z4,z5,z6]),(0,[z0,z2,z124,z3,z4,z5,z6])]],
   [[(0,[z125,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z126,z5,z6]),(0,[z0,z127,z2,z3,z4,z84,z6]),(0,[z0,z2,z33,z128,z3,z4,z5])],[(0,[z0,z2,z3,z129,z11,z4,z5]),(0,[z95,z0,z2,z33,z3,z4,z5]),(1,[z0,z127,z3,z4,z84,z6]),(0,[z0,z30,z2,z3,z4,z130,z6]),(0,[z0,z2,z3,z11,z4,z5,z131])],[(0,[z0,z132,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z133,z5,z6]),(0,[z0,z2,z3,z5,z134,z6,z21]),(0,[z0,z2,z135,z33,z3,z4,z5]),(0,[z0,z2,z128,z3,z4,z114,z6])],[(0,[z136,z0,z2,z3,z4,z5,z6]),(0,[z137,z0,z2,z3,z4,z114,z5]),(0,[z0,z2,z3,z57,z130,z5,z6]),(0,[z0,z2,z3,z11,z138,z4,z5])],[(0,[z0,z2,z139,z26,z4,z5,z6]),(0,[z0,z2,z3,z52,z4,z5,z6]),(1,[z0,z30,z2,z3,z131,z6]),(0,[z0,z2,z3,z4,z5,z131,z6]),(0,[z0,z2,z3,z11,z4,z5,z6]),(0,[z0,z2,z33,z3,z5,z17,z6])],[(1,[z0,z2,z3,z13,z5,z6]),(0,[z140,z2,z3,z129,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z141,z6]),(0,[z137,z142,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z143,z5,z6])],[(0,[z0,z2,z33,z3,z4,z5,z144]),(0,[z0,z2,z3,z4,z5,z6,z6]),(0,[z0,z46,z3,z26,z4,z5,z6]),(0,[z0,z2,z3,z4,z145,z5,z6]),(1,[z0,z146,z3,z4,z5,z147]),(0,[z0,z2,z3,z4,z5,z6,z148]),(0,[z0,z2,z149,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z150,z9]),(0,[z0,z2,z3,z11,z4,z5,z50]),(0,[z0,z2,z151,z3,z4,z5,z6]),(0,[z0,z152,z2,z3,z4,z5,z6])],[(0,[z0,z127,z2,z3,z11,z4,z5]),(0,[z153,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z154,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z155,z6]),(0,[z0,z2,z46,z4,z68,z5,z6]),(0,[z0,z2,z139,z46,z4,z5,z6]),(0,[z0,z2,z149,z3,z4,z5,z156]),(0,[z0,z2,z3,z4,z5,z6,z156])],[(0,[z0,z2,z3,z4,z5,z157,z6]),(0,[z0,z158,z3,z26,z4,z5,z6]),(0,[z0,z158,z2,z3,z11,z4,z5]),(0,[z0,z2,z3,z4,z159,z5,z6]),(0,[z0,z160,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z161,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z162]),(0,[z0,z2,z163,z3,z4,z5,z6])],[(0,[z0,z164,z3,z4,z56,z5,z6]),(0,[z0,z2,z33,z165,z3,z4,z5])],[(0,[z0,z2,z3,z4,z166,z5,z6]),(0,[z0,z2,z167,z3,z4,z5,z6]),(0,[z0,z168,z2,z3,z4,z5,z6]),(0,[z0,z2,z169,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z170,z5,z6]),(0,[z0,z146,z3,z4,z5,z147,z6])],[(0,[z0,z2,z3,z4,z5,z171,z6]),(0,[z0,z2,z3,z4,z5,z172,z6]),(0,[z0,z2,z3,z4,z5,z6,z173])],[(0,[z0,z2,z3,z4,z5,z6,z174]),(0,[z0,z2,z3,z175,z4,z5,z6]),(0,[z0,z176,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z177,z3,z4,z5,z6]),(0,[z0,z2,z46,z3,z4,z5,z6]),(0,[z0,z127,z2,z33,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z36,z21]),(0,[z0,z2,z49,z3,z4,z114,z5])],[(0,[z0,z2,z29,z3,z11,z4,z5]),(0,[z178,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z179,z3,z4,z5,z6]),(0,[z0,z2,z180,z26,z4,z5,z6]),(1,[z0,z2,z181,z3,z4,z6]),(0,[z0,z2,z182,z3,z4,z5,z6]),(0,[z0,z2,z8,z3,z4,z114,z6]),(0,[z0,z2,z3,z4,z183,z130,z5])],[(0,[z0,z2,z3,z184,z4,z5,z6]),(0,[z0,z2,z185,z3,z4,z5,z6]),(0,[z0,z158,z2,z33,z3,z4,z5]),(0,[z0,z2,z3,z4,z186,z5,z6]),(0,[z0,z2,z187,z3,z4,z5,z6])],[(0,[z0,z188,z2,z3,z4,z5,z6]),(0,[z0,z189,z2,z3,z4,z5,z6]),(0,[z0,z2,z190,z3,z4,z5,z6])],[(0,[z191,z102,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z192,z4,z5,z6]),(1,[z0,z2,z3,z4,z193,z6])],[(0,[z194,z0,z2,z29,z4,z5,z6]),(0,[z77,z0,z2,z3,z56,z5,z6]),(0,[z0,z2,z180,z46,z4,z5,z6]),(1,[z0,z16,z3,z57,z5,z6]),(0,[z195,z0,z2,z3,z4,z5,z6])],[(0,[z196,z0,z2,z3,z4,z5,z6]),(0,[z0,z72,z3,z52,z4,z5,z6]),(0,[z0,z2,z197,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z198]),(1,[z0,z2,z149,z3,z11,z5]),(0,[z0,z2,z33,z3,z27,z4,z5]),(0,[z0,z2,z3,z199,z4,z5,z6])],[(0,[z0,z2,z3,z11,z4,z200,z5]),(0,[z0,z2,z201,z3,z4,z5,z6]),(0,[z0,z30,z2,z3,z5,z131,z6]),(0,[z0,z202,z2,z3,z4,z5,z6])]],
   [[(1,[z140,z2,z129,z4,z5,z6]),(0,[z0,z2,z203,z3,z4,z5,z6]),(0,[z0,z2,z3,z204,z4,z5,z6]),(0,[z205,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z5,z206,z6]),(0,[z0,z2,z207,z3,z4,z5,z6]),(1,[z0,z2,z33,z3,z5,z17])],[(0,[z191,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z208,z4,z5,z6]),(0,[z78,z0,z2,z3,z208,z5,z6]),(0,[z209,z0,z2,z3,z11,z4,z5]),(0,[z0,z2,z3,z210,z4,z5,z6]),(0,[z0,z2,z4,z5,z211,z131,z6]),(0,[z0,z2,z3,z4,z212,z5,z6])],[(0,[z77,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z213,z5,z6]),(0,[z0,z2,z33,z3,z4,z68,z5]),(0,[z0,z2,z3,z4,z5,z214,z6])],[(1,[z0,z2,z3,z4,z5,z6]),(0,[z0,z215,z2,z3,z4,z5,z6]),(0,[z0,z2,z216,z3,z4,z5,z144]),(0,[z0,z2,z3,z4,z217,z5,z6]),(0,[z0,z2,z3,z4,z218,z114,z5])],[(0,[z0,z219,z2,z3,z4,z5,z6]),(0,[z0,z220,z2,z3,z4,z56,z6]),(1,[z0,z2,z3,z4,z5,z221]),(0,[z0,z222,z2,z3,z4,z5,z6])],[(0,[z0,z223,z2,z4,z56,z5,z6]),(0,[z0,z2,z224,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z156])],[(0,[z0,z2,z225,z3,z4,z5,z6]),(0,[z0,z2,z226,z3,z4,z5,z6])],[(0,[z0,z2,z46,z129,z4,z5,z6]),(0,[z0,z2,z3,z52,z208,z5,z6]),(0,[z0,z2,z3,z11,z208,z5,z6]),(0,[z0,z53,z3,z4,z5,z6,z36]),(0,[z0,z2,z227,z3,z4,z5,z6]),(0,[z0,z2,z180,z8,z4,z5,z6]),(0,[z0,z2,z3,z228,z5,z6,z21]),(1,[z0,z2,z3,z138,z130,z6]),(0,[z0,z2,z33,z3,z4,z229,z5])]],
   [[(0,[z0,z230,z2,z3,z4,z5,z6]),(0,[z231,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z33,z149,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z232])],[(0,[z0,z2,z3,z233,z4,z5,z6]),(0,[z0,z2,z3,z234,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z235,z6])],[(0,[z0,z2,z3,z4,z5,z236,z6]),(0,[z237,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z56,z5,z17,z6]),(0,[z209,z0,z2,z33,z3,z4,z5]),(0,[z0,z238,z2,z3,z4,z5,z6]),(0,[z0,z239,z2,z3,z4,z5,z6])],[(0,[z0,z2,z240,z3,z4,z5,z6]),(1,[z0,z2,z3,z241,z4,z5]),(0,[z0,z2,z3,z4,z242,z5,z6]),(0,[z0,z2,z3,z243,z4,z5,z6])],[(0,[z0,z2,z244,z3,z4,z5,z6]),(0,[z0,z2,z245,z3,z4,z5,z6]),(1,[z0,z2,z216,z3,z4,z5]),(0,[z0,z2,z3,z246,z4,z5,z6]),(0,[z0,z2,z3,z247,z4,z5,z6]),(0,[z0,z2,z3,z27,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z248,z6]),(0,[z0,z220,z2,z3,z4,z5,z6]),(0,[z0,z249,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z91,z6]),(0,[z0,z2,z3,z250,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z251]),(0,[z0,z252,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z253,z5,z6]),(0,[z0,z2,z254,z3,z4,z5,z6])],[]],
   [[(0,[z0,z3,z4,z24,z5,z144,z6]),(0,[z0,z255,z2,z3,z4,z5,z6]),(0,[z0,z2,z128,z3,z4,z5,z36]),(0,[z0,z2,z3,z4,z114,z5,z147]),(0,[z0,z2,z180,z3,z4,z9,z6]),(0,[z0,z2,z3,z4,z5,z211,z6]),(0,[z0,z2,z3,z11,z4,z114,z5])],[(0,[z256,z0,z2,z3,z4,z5,z6]),(0,[z0,z257,z2,z3,z4,z5,z6]),(1,[z0,z2,z258,z4,z5,z6]),(0,[z259,z0,z2,z3,z11,z4,z5]),(0,[z0,z260,z2,z3,z4,z5,z6])],[(0,[z0,z2,z139,z3,z11,z4,z5]),(0,[z261,z0,z2,z3,z4,z5,z6])],[(0,[z0,z18,z2,z3,z4,z5,z85]),(0,[z0,z2,z3,z4,z5,z262,z6]),(0,[z0,z2,z128,z3,z11,z4,z5])],[(0,[z0,z2,z3,z4,z5,z263,z6]),(1,[z0,z2,z3,z264,z5,z6]),(0,[z0,z2,z180,z3,z138,z4,z6])],[(0,[z0,z2,z3,z265,z4,z5,z6]),(0,[z194,z0,z2,z27,z4,z5,z6]),(0,[z0,z2,z33,z29,z3,z4,z5]),(1,[z0,z2,z266,z4,z5,z6]),(0,[z0,z2,z3,z73,z4,z56,z6]),(1,[z0,z2,z267,z3,z4,z5]),(0,[z137,z0,z2,z3,z268,z5,z6]),(0,[z269,z0,z2,z3,z4,z5,z6]),(0,[z270,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z271,z3,z4,z5,z6]),(0,[z0,z30,z2,z149,z3,z5,z6]),(0,[z0,z2,z272,z3,z4,z5,z6])],[(0,[z0,z2,z2,z3,z4,z5,z6]),(0,[z12,z0,z2,z273,z4,z5,z6]),(0,[z0,z2,z274,z3,z4,z5,z6]),(0,[z0,z2,z33,z3,z4,z126,z5]),(0,[z0,z2,z3,z4,z275,z5,z6]),(0,[z0,z2,z3,z276,z4,z5,z6])],[(0,[z0,z2,z266,z4,z56,z5,z6]),(0,[z0,z2,z149,z3,z200,z5,z6]),(0,[z0,z2,z3,z277,z4,z5,z6]),(0,[z0,z2,z8,z3,z4,z68,z6]),(0,[z0,z2,z3,z4,z193,z6,z21])]],
   [[(0,[z0,z2,z3,z278,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z279,z6]),(0,[z0,z2,z3,z4,z183,z5,z6]),(0,[z0,z2,z3,z4,z114,z5,z6])],[(0,[z0,z2,z280,z3,z4,z5,z6]),(0,[z0,z281,z2,z3,z4,z5,z6]),(0,[z282,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z283,z5,z6]),(0,[z0,z2,z3,z130,z5,z131,z6]),(0,[z0,z2,z3,z11,z4,z4,z5]),(0,[z0,z2,z33,z3,z4,z5,z284])],[(0,[z285,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z286,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z5,z144]),(0,[z0,z2,z287,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z288,z5,z6]),(1,[z0,z2,z33,z3,z11,z5])],[(0,[z0,z2,z3,z4,z5,z289,z6]),(0,[z0,z2,z3,z99,z4,z5,z6]),(1,[z0,z53,z3,z4,z5,z36]),(0,[z0,z2,z3,z4,z193,z5,z6]),(0,[z290,z0,z2,z33,z3,z4,z5])],[(0,[z0,z291,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z292,z6]),(0,[z0,z2,z3,z4,z144,z84,z6]),(0,[z0,z2,z3,z4,z293,z5,z6]),(0,[z0,z2,z3,z4,z5,z294,z6]),(0,[z0,z2,z3,z295,z4,z5,z6]),(0,[z0,z2,z33,z46,z3,z4,z5])],[(0,[z296,z0,z2,z3,z4,z5,z6]),(0,[z77,z0,z2,z3,z208,z5,z6]),(0,[z0,z2,z297,z3,z4,z5,z6]),(0,[z0,z2,z298,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z50,z147]),(0,[z0,z299,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z228,z4,z5,z6])],[(0,[z0,z2,z3,z241,z4,z56,z5]),(0,[z0,z2,z3,z4,z5,z300,z6]),(0,[z0,z2,z3,z4,z301,z5,z6]),(0,[z0,z2,z3,z4,z5,z302,z6]),(0,[z0,z2,z303,z3,z4,z5,z6]),(0,[z0,z2,z139,z3,z4,z114,z5]),(0,[z0,z2,z128,z3,z4,z218,z5])],[(0,[z0,z16,z2,z3,z4,z5,z6]),(0,[z304,z0,z2,z3,z4,z5,z6]),(0,[z0,z305,z2,z3,z11,z4,z5])]],
   [[(0,[z140,z0,z2,z180,z4,z5,z6]),(1,[z95,z2,z3,z4,z144,z6]),(0,[z0,z2,z306,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z307,z6]),(0,[z0,z18,z2,z3,z133,z5,z6])],[(0,[z0,z2,z3,z4,z308,z5,z6]),(0,[z142,z0,z2,z3,z4,z5,z6]),(0,[z309,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z9,z6]),(0,[z310,z0,z2,z3,z4,z5,z6])],[(0,[z78,z0,z2,z3,z4,z5,z311]),(0,[z137,z0,z2,z3,z11,z4,z5]),(0,[z0,z2,z3,z4,z5,z312,z6]),(0,[z0,z2,z139,z128,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z313,z6]),(0,[z0,z314,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z229,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z315]),(0,[z0,z2,z3,z4,z57,z5,z6]),(0,[z316,z0,z2,z3,z4,z5,z6]),(0,[z0,z317,z2,z3,z4,z5,z6]),(0,[z318,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z319,z5,z6]),(0,[z194,z2,z29,z3,z4,z5,z6]),(0,[z0,z2,z3,z320,z4,z5,z6])],[(0,[z194,z0,z2,z3,z11,z4,z5]),(0,[z77,z2,z3,z4,z56,z5,z6]),(0,[z0,z2,z60,z3,z4,z5,z6]),(0,[z0,z2,z3,z5,z206,z9,z6]),(0,[z0,z2,z33,z3,z4,z218,z5]),(1,[z0,z2,z3,z321,z5,z6])],[(0,[z0,z2,z3,z4,z5,z322,z6]),(0,[z0,z2,z3,z4,z323,z5,z6]),(0,[z0,z164,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z324]),(0,[z0,z30,z2,z3,z52,z5,z6]),(0,[z0,z2,z325,z3,z4,z5,z6])]],
   [[(0,[z0,z326,z2,z3,z4,z5,z6]),(0,[z0,z72,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z327,z4,z5,z6]),(0,[z0,z2,z3,z4,z328,z5,z6]),(0,[z0,z2,z271,z3,z4,z200,z5]),(0,[z0,z30,z2,z3,z11,z5,z6])],[(0,[z329,z0,z2,z3,z4,z5,z6]),(0,[z102,z2,z96,z3,z4,z5,z6]),(0,[z0,z3,z330,z4,z56,z5,z6]),(0,[z78,z2,z3,z208,z4,z5,z6]),(0,[z331,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z332,z4,z5,z6]),(0,[z0,z2,z333,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z334])],[(0,[z335,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z336,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z337,z6]),(0,[z0,z2,z3,z338,z4,z5,z6]),(0,[z0,z339,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z311]),(1,[z0,z340,z2,z3,z5,z6]),(0,[z0,z158,z2,z3,z4,z5,z70]),(0,[z0,z341,z2,z3,z4,z5,z6])],[(0,[z0,z2,z342,z3,z4,z5,z6]),(0,[z137,z0,z2,z33,z3,z4,z5]),(0,[z0,z2,z343,z3,z4,z5,z6]),(0,[z0,z2,z3,z344,z4,z5,z6]),(0,[z0,z345,z2,z3,z4,z5,z6])],[(0,[z140,z0,z2,z129,z4,z5,z6]),(0,[z95,z0,z2,z3,z4,z126,z6]),(0,[z0,z2,z3,z4,z5,z346,z6]),(1,[z0,z2,z347,z4,z5,z6]),(0,[z0,z2,z3,z4,z348,z5,z6]),(0,[z0,z2,z3,z4,z5,z349,z6]),(0,[z0,z2,z3,z14,z11,z4,z5]),(0,[z0,z2,z165,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z114,z5,z350]),(0,[z0,z2,z128,z3,z4,z218,z6])],[(0,[z0,z351,z2,z3,z4,z5,z6]),(0,[z0,z16,z3,z4,z57,z5,z6]),(1,[z0,z2,z352,z3,z4,z5]),(0,[z0,z2,z3,z353,z4,z5,z6]),(0,[z0,z2,z4,z68,z5,z50,z6]),(0,[z0,z354,z2,z3,z11,z4,z5]),(0,[z0,z355,z2,z33,z3,z4,z5])],[(0,[z356,z0,z2,z3,z4,z5,z6]),(0,[z0,z357,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z118,z5,z6]),(0,[z0,z2,z3,z11,z4,z68,z5])],[(0,[z0,z2,z3,z358,z4,z5,z6]),(0,[z194,z0,z2,z33,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z359]),(0,[z0,z2,z360,z3,z4,z5,z6]),(0,[z0,z2,z3,z59,z4,z57,z5]),(0,[z0,z2,z3,z138,z4,z84,z6]),(0,[z0,z2,z27,z4,z68,z5,z6]),(0,[z0,z2,z49,z3,z11,z4,z5])]],
   [[(0,[z0,z361,z2,z3,z4,z5,z6])],[(0,[z362,z0,z2,z3,z4,z5,z6]),(0,[z363,z0,z2,z3,z4,z5,z6]),(0,[z0,z39,z2,z3,z130,z5,z6]),(0,[z63,z0,z2,z3,z4,z5,z6])],[(1,[z0,z2,z273,z4,z5,z6]),(0,[z137,z0,z2,z128,z3,z4,z5]),(0,[z0,z2,z364,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z365]),(0,[z0,z72,z2,z3,z4,z91,z6]),(0,[z0,z2,z33,z3,z4,z5,z147]),(0,[z0,z366,z2,z3,z4,z5,z6])],[(0,[z0,z2,z367,z3,z4,z5,z6])],[(0,[z12,z0,z2,z3,z368,z5,z6]),(0,[z0,z2,z3,z4,z368,z5,z6]),(0,[z0,z2,z3,z11,z208,z4,z5]),(0,[z0,z2,z3,z4,z5,z369,z36]),(0,[z0,z2,z370,z3,z4,z5,z6]),(0,[z0,z371,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z372,z4,z5,z6])],[(0,[z0,z2,z3,z241,z4,z5,z6]),(0,[z0,z2,z3,z4,z268,z5,z6]),(0,[z373,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z374,z5,z6]),(0,[z0,z2,z3,z375,z4,z5,z6])],[(0,[z142,z2,z3,z4,z5,z6,z15]),(0,[z0,z2,z3,z376,z4,z5,z6]),(0,[z0,z53,z2,z35,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z172,z131])],[(0,[z0,z2,z377,z3,z4,z5,z6]),(0,[z0,z45,z2,z3,z4,z5,z6]),(0,[z0,z30,z2,z3,z57,z5,z6]),(0,[z0,z378,z2,z3,z4,z5,z6]),(0,[z0,z2,z139,z49,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z293,z5,z144,z6]),(0,[z137,z0,z2,z3,z295,z5,z6])],[(0,[z0,z2,z3,z379,z4,z5,z6]),(0,[z0,z18,z2,z3,z4,z5,z6]),(0,[z0,z2,z180,z3,z4,z114,z6])],[(0,[z0,z2,z3,z4,z380,z5,z6]),(0,[z381,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z382,z5,z6]),(0,[z0,z2,z3,z4,z383,z5,z6]),(0,[z0,z384,z2,z3,z4,z5,z6])],[(0,[z385,z0,z2,z3,z4,z5,z6]),(0,[z0,z53,z2,z33,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z386,z6]),(0,[z0,z2,z3,z4,z328,z200,z5]),(0,[z0,z2,z8,z3,z4,z218,z6])],[(0,[z0,z2,z387,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z126,z84,z6]),(1,[z0,z2,z3,z228,z5,z6]),(0,[z0,z2,z3,z4,z5,z388,z6]),(0,[z0,z2,z3,z4,z389,z5,z6])],[(0,[z390,z0,z2,z3,z4,z5,z6]),(0,[z391,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z15,z36]),(1,[z0,z2,z3,z4,z5,z117]),(0,[z0,z2,z26,z4,z68,z5,z6]),(0,[z392,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z393,z5,z6]),(0,[z0,z2,z3,z4,z5,z394,z6]),(0,[z0,z2,z3,z395,z4,z5,z6]),(0,[z0,z2,z396,z3,z4,z5,z6])],[(0,[z0,z2,z3,z208,z57,z5,z6])],[(0,[z0,z2,z3,z397,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z5,z398]),(0,[z0,z399,z2,z33,z3,z4,z5])]],
   [[(1,[z194,z2,z29,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z284,z6])],[(0,[z0,z400,z2,z3,z4,z5,z6])],[(0,[z2,z3,z208,z4,z56,z5,z6]),(0,[z0,z401,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z402,z4,z5,z6]),(0,[z0,z2,z46,z27,z4,z5,z6]),(0,[z0,z2,z33,z3,z4,z57,z5]),(0,[z0,z2,z3,z403,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z404,z6])],[(0,[z191,z0,z3,z4,z31,z5,z6]),(0,[z0,z405,z2,z3,z4,z5,z6]),(0,[z0,z2,z135,z3,z4,z5,z6]),(0,[z0,z2,z3,z406,z4,z5,z6]),(0,[z142,z0,z2,z3,z4,z5,z369]),(0,[z0,z2,z3,z4,z5,z6,z407]),(0,[z0,z39,z30,z2,z3,z5,z6]),(0,[z408,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z5,z9]),(0,[z0,z2,z33,z3,z4,z5,z17]),(1,[z0,z2,z4,z5,z409,z6]),(0,[z0,z2,z3,z410,z4,z5,z6])],[(0,[z0,z2,z3,z11,z4,z5,z36]),(0,[z0,z2,z3,z4,z5,z411,z6]),(0,[z0,z2,z180,z49,z4,z5,z6]),(0,[z0,z2,z101,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z412,z6]),(0,[z0,z2,z3,z264,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z413,z6]),(0,[z0,z2,z3,z4,z114,z6,z350]),(0,[z0,z2,z414,z3,z4,z5,z6])],[(0,[z0,z2,z3,z11,z52,z4,z5]),(0,[z0,z2,z3,z4,z5,z6,z36]),(0,[z415,z0,z2,z3,z4,z5,z6])],[(1,[z0,z164,z3,z4,z5,z6]),(0,[z0,z416,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z11,z11,z4,z5])]],
   [[(0,[z0,z2,z417,z3,z4,z5,z6])],[(0,[z0,z418,z2,z3,z4,z5,z6]),(0,[z142,z0,z2,z3,z4,z5,z15]),(0,[z0,z2,z33,z3,z4,z31,z5]),(0,[z0,z2,z258,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z419,z5,z6]),(0,[z0,z2,z3,z420,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z421]),(0,[z0,z2,z46,z4,z5,z6,z21]),(0,[z0,z18,z2,z3,z264,z5,z6]),(0,[z0,z2,z76,z3,z4,z5,z131]),(0,[z0,z422,z2,z33,z3,z4,z5])],[(0,[z0,z2,z3,z423,z4,z5,z6])],[(0,[z0,z2,z3,z4,z424,z5,z6]),(0,[z425,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z330,z4,z5,z6]),(0,[z209,z0,z2,z3,z4,z126,z6]),(0,[z0,z426,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z427,z6]),(0,[z0,z2,z76,z3,z4,z5,z6])],[(0,[z0,z2,z3,z266,z4,z5,z6]),(0,[z0,z30,z2,z3,z4,z84,z6]),(0,[z0,z146,z2,z3,z4,z5,z36]),(0,[z0,z2,z33,z3,z4,z5,z350]),(0,[z0,z2,z3,z4,z5,z428,z6])],[(0,[z0,z2,z3,z4,z429,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z430])]],
   [[(1,[z0,z2,z3,z368,z5,z6]),(0,[z191,z0,z127,z3,z4,z5,z6]),(0,[z0,z2,z182,z3,z4,z5,z9]),(0,[z0,z431,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z432,z5,z6]),(1,[z142,z2,z3,z4,z5,z15]),(0,[z0,z2,z3,z4,z433,z5,z6]),(0,[z0,z127,z2,z3,z4,z5,z6]),(0,[z0,z146,z2,z3,z11,z4,z5]),(0,[z0,z2,z180,z27,z4,z5,z6])],[(0,[z0,z434,z3,z4,z5,z144,z6]),(0,[z435,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z26,z11,z4,z5]),(1,[z0,z2,z180,z4,z9,z6]),(0,[z0,z2,z3,z11,z4,z218,z5]),(0,[z0,z2,z3,z321,z5,z6,z350])],[(0,[z0,z158,z2,z3,z4,z5,z6]),(0,[z0,z2,z46,z3,z11,z4,z5])],[(0,[z436,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z11,z208,z5]),(0,[z437,z0,z2,z3,z4,z5,z6]),(1,[z0,z72,z2,z3,z11,z5])],[(0,[z0,z30,z2,z3,z11,z4,z5]),(1,[z0,z2,z3,z11,z130,z5])],[(0,[z0,z2,z96,z3,z11,z4,z5]),(0,[z209,z0,z2,z3,z4,z144,z6]),(0,[z0,z2,z352,z3,z4,z57,z5]),(0,[z0,z18,z2,z3,z4,z31,z6]),(0,[z0,z2,z438,z3,z4,z5,z6]),(0,[z0,z189,z2,z3,z11,z4,z5]),(0,[z0,z2,z3,z4,z5,z17,z6])],[(0,[z0,z102,z2,z3,z11,z4,z5]),(0,[z0,z2,z3,z4,z5,z439,z6]),(0,[z0,z440,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z441]),(0,[z0,z2,z180,z3,z4,z68,z6])]],
   [[(0,[z12,z0,z2,z3,z4,z5,z337]),(0,[z140,z0,z2,z4,z68,z5,z6]),(0,[z2,z3,z4,z126,z5,z144,z6]),(0,[z0,z2,z442,z3,z4,z5,z6]),(1,[z0,z2,z3,z11,z5,z41])],[(0,[z0,z2,z3,z4,z5,z443,z6]),(0,[z444,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z445,z5,z6]),(0,[z0,z2,z3,z4,z446,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z447]),(0,[z0,z448,z2,z3,z4,z5,z6]),(0,[z0,z146,z2,z33,z3,z4,z5]),(1,[z0,z160,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z449,z5,z6]),(0,[z0,z2,z3,z4,z450,z5,z6])],[(0,[z0,z2,z273,z3,z4,z5,z6]),(0,[z0,z2,z29,z3,z4,z5,z6]),(0,[z0,z2,z128,z49,z3,z4,z5]),(0,[z0,z2,z113,z3,z4,z5,z6])],[(0,[z191,z0,z2,z3,z11,z4,z5]),(0,[z0,z2,z3,z4,z451,z5,z6]),(0,[z0,z2,z3,z4,z5,z452,z6]),(0,[z0,z2,z33,z3,z4,z5,z369]),(0,[z0,z2,z181,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z453,z6]),(0,[z77,z0,z2,z3,z11,z4,z5]),(1,[z0,z2,z3,z11,z56,z5]),(0,[z0,z340,z2,z3,z5,z144,z6]),(0,[z0,z2,z149,z3,z5,z17,z6]),(0,[z0,z454,z2,z3,z4,z5,z6]),(0,[z0,z455,z2,z33,z3,z4,z5])],[(0,[z456,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z457]),(0,[z0,z30,z2,z33,z3,z4,z5]),(0,[z0,z2,z33,z3,z4,z130,z5])],[(0,[z0,z2,z96,z33,z3,z4,z5]),(0,[z0,z2,z458,z3,z4,z5,z6]),(0,[z459,z0,z2,z3,z4,z5,z6]),(0,[z0,z460,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z461,z6]),(0,[z0,z2,z462,z3,z4,z5,z6]),(1,[z0,z39,z2,z3,z11,z5]),(0,[z0,z2,z149,z3,z11,z5,z6])]],
   [[(0,[z0,z102,z2,z33,z3,z4,z5]),(0,[z140,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z245,z4,z5,z6]),(0,[z0,z463,z2,z3,z4,z5,z6]),(0,[z0,z464,z2,z3,z4,z5,z6]),(0,[z0,z2,z33,z3,z4,z5,z21])],[(0,[z12,z0,z16,z3,z4,z5,z6]),(0,[z0,z2,z465,z3,z4,z5,z6]),(0,[z0,z2,z33,z3,z4,z5,z41]),(1,[z0,z2,z128,z3,z4,z218])],[(0,[z12,z0,z2,z3,z4,z248,z6]),(0,[z0,z2,z33,z3,z4,z5,z15]),(0,[z0,z2,z3,z4,z5,z466,z6]),(1,[z0,z2,z3,z4,z5,z467]),(1,[z0,z2,z35,z4,z5,z6]),(0,[z0,z2,z180,z3,z11,z4,z5])],[(0,[z0,z468,z2,z3,z4,z5,z6]),(0,[z469,z0,z2,z3,z4,z5,z6]),(0,[z209,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z470]),(0,[z0,z2,z3,z4,z5,z467,z6]),(0,[z0,z2,z3,z4,z5,z471,z6]),(0,[z0,z2,z3,z4,z472,z5,z6]),(0,[z0,z2,z33,z49,z3,z4,z5])],[(0,[z473,z0,z2,z3,z4,z5,z6]),(0,[z474,z0,z2,z3,z4,z5,z6])],[(0,[z191,z0,z2,z33,z3,z4,z5]),(0,[z0,z2,z475,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z476,z5,z6])],[(0,[z77,z0,z2,z33,z3,z4,z5]),(0,[z0,z2,z33,z3,z4,z56,z5]),(0,[z0,z2,z149,z3,z4,z5,z61]),(0,[z0,z2,z180,z4,z5,z9,z6]),(0,[z0,z2,z33,z139,z3,z4,z5])],[(0,[z0,z2,z3,z4,z477,z5,z6]),(0,[z478,z0,z2,z3,z4,z5,z6]),(0,[z0,z479,z2,z3,z4,z5,z6]),(0,[z0,z2,z33,z3,z420,z4,z5])]],
   [[(0,[z480,z0,z2,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z147,z6,z36]),(0,[z0,z2,z3,z481,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z50,z6]),(0,[z0,z2,z3,z4,z5,z482,z6]),(0,[z0,z222,z2,z33,z3,z4,z5])],[(0,[z0,z2,z33,z3,z129,z4,z5]),(0,[z0,z2,z483,z3,z4,z5,z6]),(1,[z0,z72,z3,z52,z5,z6]),(0,[z0,z39,z2,z4,z68,z5,z6]),(0,[z0,z2,z3,z4,z5,z134,z6]),(0,[z0,z30,z2,z3,z5,z17,z6]),(0,[z0,z2,z3,z4,z5,z6,z484]),(0,[z0,z2,z3,z485,z4,z5,z6])],[(0,[z0,z486,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z59,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z487,z6])],[(0,[z0,z2,z488,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z489,z6]),(0,[z0,z2,z3,z4,z5,z490,z6]),(0,[z0,z2,z491,z3,z4,z5,z6]),(0,[z0,z2,z3,z22,z4,z5,z6])],[(0,[z12,z0,z3,z4,z31,z5,z6]),(0,[z0,z45,z2,z26,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z492]),(0,[z0,z2,z3,z4,z5,z84,z6])],[(0,[z493,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z46,z29,z4,z5,z6]),(0,[z0,z2,z3,z4,z494,z5,z6]),(0,[z0,z2,z3,z4,z495,z5,z6]),(0,[z0,z496,z2,z3,z4,z5,z6]),(0,[z0,z2,z128,z3,z4,z5,z147]),(0,[z0,z2,z3,z11,z27,z4,z5]),(0,[z0,z2,z3,z4,z5,z497,z6]),(0,[z498,z0,z2,z3,z11,z4,z5])],[(0,[z0,z2,z3,z4,z499,z5,z6]),(0,[z0,z127,z2,z3,z4,z31,z6]),(0,[z0,z2,z33,z3,z4,z5,z84]),(0,[z0,z2,z500,z3,z4,z5,z6]),(0,[z0,z501,z2,z3,z4,z5,z6]),(0,[z0,z160,z2,z3,z5,z9,z6])],[(0,[z0,z2,z502,z3,z4,z5,z6]),(0,[z0,z2,z503,z3,z4,z5,z6]),(1,[z0,z39,z2,z200,z5,z6]),(0,[z0,z2,z3,z11,z4,z5,z17]),(0,[z0,z2,z33,z333,z3,z4,z5])]],
   [[(0,[z0,z2,z3,z208,z5,z17,z6]),(0,[z209,z0,z30,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z369,z6,z15]),(0,[z504,z0,z2,z3,z4,z5,z6]),(0,[z0,z45,z2,z46,z4,z5,z6]),(1,[z0,z2,z505,z4,z5,z6]),(0,[z0,z2,z3,z4,z427,z5,z6])],[(0,[z506,z0,z2,z3,z4,z5,z6]),(0,[z0,z39,z2,z3,z4,z5,z6]),(0,[z0,z30,z2,z180,z3,z4,z6])],[(1,[z137,z2,z3,z4,z5,z369]),(1,[z0,z158,z26,z4,z5,z6]),(0,[z0,z53,z2,z3,z4,z5,z36]),(0,[z0,z2,z3,z4,z5,z507,z6]),(1,[z0,z30,z2,z3,z11,z5])],[(0,[z0,z508,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z509,z6]),(0,[z0,z2,z3,z4,z5,z510,z6]),(0,[z511,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z512,z3,z4,z5,z6]),(0,[z0,z2,z513,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z514,z6,z21]),(0,[z0,z2,z3,z515,z4,z5,z6]),(0,[z0,z2,z516,z3,z4,z5,z6]),(0,[z259,z0,z2,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z5,z337]),(0,[z0,z2,z3,z517,z4,z5,z6]),(1,[z0,z2,z3,z295,z5,z6]),(0,[z0,z39,z2,z180,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z518,z6])],[(0,[z10,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z519,z6]),(1,[z0,z2,z3,z4,z520,z6]),(0,[z0,z53,z2,z3,z11,z4,z5]),(0,[z0,z2,z521,z3,z4,z5,z6]),(0,[z0,z2,z128,z3,z4,z5,z6]),(0,[z522,z0,z2,z3,z4,z5,z6])],[(0,[z194,z140,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z523,z6]),(0,[z0,z2,z3,z4,z5,z524,z6]),(0,[z0,z2,z4,z5,z50,z6,z21]),(0,[z0,z2,z3,z4,z525,z5,z6])],[(0,[z0,z2,z3,z4,z68,z5,z6]),(0,[z0,z2,z526,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z514,z5,z6])]],
   [[(0,[z95,z0,z2,z3,z4,z144,z6]),(0,[z0,z2,z527,z3,z4,z5,z6])],[(0,[z12,z0,z127,z3,z4,z5,z6]),(0,[z0,z2,z129,z26,z4,z5,z6]),(1,[z209,z2,z3,z4,z126,z6]),(0,[z0,z2,z3,z4,z5,z528,z6]),(0,[z0,z529,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z530,z5,z6]),(0,[z0,z531,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z532,z5,z6])],[(0,[z0,z2,z3,z4,z533,z5,z6]),(0,[z0,z2,z3,z4,z534,z5,z6]),(0,[z0,z2,z3,z4,z5,z147,z369]),(0,[z0,z2,z33,z3,z4,z5,z131]),(0,[z0,z2,z3,z321,z4,z5,z6])],[(0,[z191,z0,z16,z3,z4,z5,z6]),(1,[z0,z2,z3,z293,z5,z6]),(0,[z0,z18,z3,z4,z31,z5,z6]),(0,[z0,z2,z3,z4,z535,z5,z6]),(0,[z0,z2,z3,z4,z536,z5,z6]),(1,[z0,z2,z3,z4,z5,z61]),(0,[z0,z2,z149,z27,z4,z5,z6]),(0,[z0,z2,z180,z3,z4,z218,z6]),(0,[z537,z0,z2,z3,z4,z5,z6])],[(0,[z0,z340,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z538,z5,z6]),(0,[z0,z2,z8,z4,z68,z5,z6]),(0,[z0,z2,z3,z4,z5,z539,z6]),(0,[z0,z2,z33,z3,z138,z4,z5])],[(0,[z0,z2,z3,z4,z540,z5,z6]),(1,[z0,z3,z330,z4,z5,z6]),(0,[z0,z2,z3,z4,z541,z5,z6]),(0,[z0,z542,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z543,z6]),(0,[z0,z2,z33,z3,z4,z5,z6])],[(1,[z0,z2,z3,z4,z248,z6]),(0,[z0,z2,z544,z3,z4,z5,z6]),(0,[z0,z2,z3,z545,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z147,z21]),(0,[z0,z2,z190,z4,z5,z6,z350])],[(0,[z0,z2,z546,z3,z4,z5,z6]),(0,[z0,z2,z3,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z520,z5,z6]),(0,[z0,z2,z33,z3,z4,z5,z50]),(0,[z0,z2,z4,z5,z409,z6,z350])]],
   [[(0,[z194,z0,z2,z4,z68,z5,z6]),(0,[z0,z2,z3,z4,z5,z547,z6]),(0,[z0,z2,z3,z4,z5,z147,z15]),(0,[z0,z548,z2,z3,z4,z5,z6])],[(0,[z549,z0,z2,z3,z4,z5,z6]),(0,[z0,z305,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z130,z5,z86]),(0,[z0,z2,z3,z11,z332,z4,z5]),(0,[z0,z2,z3,z4,z5,z398,z6])],[(0,[z0,z2,z550,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z311])],[(0,[z0,z2,z3,z130,z5,z17,z6])],[(0,[z551,z0,z2,z3,z4,z5,z6]),(0,[z78,z0,z2,z3,z11,z4,z5]),(0,[z552,z0,z2,z3,z4,z5,z6]),(1,[z0,z18,z3,z4,z31,z6]),(0,[z0,z2,z8,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z553])],[(0,[z12,z0,z2,z3,z11,z4,z5]),(0,[z95,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z31,z126,z6]),(0,[z0,z2,z3,z11,z4,z126,z5]),(0,[z0,z2,z3,z4,z5,z6,z85]),(0,[z0,z2,z149,z3,z27,z5,z6]),(1,[z0,z2,z3,z5,z134,z6]),(0,[z554,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z172]),(0,[z335,z0,z2,z3,z11,z4,z5])],[(0,[z0,z355,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z555,z6]),(0,[z0,z2,z3,z4,z218,z6,z350])],[(1,[z0,z2,z4,z556,z5,z6]),(0,[z0,z557,z2,z3,z4,z5,z6]),(0,[z0,z72,z2,z3,z4,z5,z467]),(0,[z0,z2,z3,z118,z5,z6,z36]),(0,[z0,z2,z3,z138,z4,z130,z6])]],
   [[(0,[z194,z0,z2,z3,z4,z5,z6]),(0,[z142,z0,z2,z3,z4,z114,z5]),(0,[z0,z158,z2,z26,z4,z5,z6]),(0,[z0,z2,z3,z4,z558,z5,z6]),(0,[z0,z2,z3,z353,z11,z4,z5])],[(0,[z12,z0,z96,z3,z4,z5,z6]),(0,[z0,z2,z49,z4,z68,z5,z6]),(0,[z0,z2,z128,z3,z4,z5,z350])],[(0,[z12,z191,z2,z3,z4,z5,z6]),(0,[z559,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z560,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z130,z5]),(0,[z0,z2,z3,z4,z5,z561,z6])],[(0,[z0,z2,z3,z562,z4,z5,z6]),(0,[z0,z2,z563,z3,z4,z5,z6]),(0,[z194,z0,z2,z180,z4,z5,z6]),(0,[z0,z2,z3,z4,z564,z5,z6]),(0,[z0,z2,z3,z4,z565,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z566]),(0,[z0,z2,z325,z33,z3,z4,z5]),(0,[z0,z2,z3,z4,z567,z5,z6])],[(0,[z142,z0,z2,z128,z3,z4,z5]),(0,[z0,z158,z2,z46,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z568]),(0,[z0,z2,z3,z4,z569,z5,z6]),(0,[z0,z2,z149,z3,z11,z4,z5]),(0,[z0,z2,z570,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z114,z350])],[(0,[z78,z0,z2,z33,z3,z4,z5]),(0,[z209,z2,z3,z4,z126,z5,z6]),(0,[z0,z158,z2,z3,z4,z5,z117]),(0,[z0,z571,z2,z3,z4,z5,z6]),(0,[z0,z18,z2,z3,z4,z84,z6]),(0,[z0,z2,z3,z572,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z5,z41])],[(0,[z12,z0,z2,z33,z3,z4,z5]),(0,[z0,z2,z3,z129,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z573,z6]),(0,[z0,z2,z3,z4,z31,z144,z6]),(0,[z0,z2,z3,z4,z574,z5,z6]),(0,[z335,z0,z2,z33,z3,z4,z5])],[(0,[z0,z2,z575,z3,z4,z5,z6]),(0,[z95,z2,z3,z4,z5,z144,z6]),(0,[z0,z16,z2,z3,z52,z5,z6]),(0,[z0,z354,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z576]),(0,[z0,z2,z3,z11,z4,z419,z5]),(0,[z0,z2,z3,z4,z5,z6,z41])]],
   [[(0,[z577,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z578,z6]),(0,[z0,z579,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z580]),(0,[z0,z16,z2,z3,z11,z5,z6]),(0,[z0,z2,z33,z3,z4,z200,z5]),(0,[z0,z2,z581,z3,z4,z5,z6])],[(0,[z77,z0,z30,z2,z3,z5,z6]),(0,[z0,z2,z352,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z427,z200,z6]),(0,[z0,z2,z8,z3,z138,z4,z6]),(0,[z0,z2,z49,z3,z4,z5,z6])],[(0,[z12,z0,z2,z336,z4,z5,z6]),(0,[z140,z0,z2,z29,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z56,z5]),(0,[z95,z0,z30,z2,z3,z4,z6]),(0,[z95,z0,z2,z3,z138,z4,z6]),(0,[z0,z2,z216,z3,z4,z5,z6]),(0,[z0,z45,z2,z3,z11,z4,z5]),(0,[z0,z2,z3,z5,z471,z6,z36]),(0,[z0,z2,z3,z4,z5,z582,z6])],[(0,[z0,z2,z583,z3,z4,z5,z6])],[(0,[z584,z0,z2,z3,z4,z5,z6]),(0,[z191,z0,z3,z52,z4,z5,z6]),(0,[z0,z2,z4,z556,z5,z144,z6]),(1,[z0,z2,z3,z268,z5,z6]),(0,[z585,z0,z2,z3,z4,z5,z6]),(0,[z0,z72,z2,z347,z4,z5,z6]),(0,[z0,z18,z2,z3,z11,z4,z5]),(1,[z0,z2,z4,z5,z211,z6]),(0,[z0,z2,z3,z11,z5,z6,z41])],[(0,[z0,z2,z3,z4,z586,z5,z6]),(1,[z0,z434,z3,z4,z5,z6]),(1,[z0,z16,z2,z3,z11,z5]),(0,[z0,z72,z2,z505,z4,z5,z6])],[(0,[z12,z0,z2,z3,z4,z5,z447]),(0,[z0,z2,z587,z3,z4,z5,z6]),(0,[z0,z39,z2,z149,z4,z5,z6]),(0,[z588,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z589]),(0,[z194,z0,z2,z129,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z590]),(1,[z77,z2,z3,z56,z5,z6]),(0,[z0,z2,z3,z4,z5,z591,z6]),(0,[z0,z2,z26,z4,z5,z6,z21]),(0,[z0,z2,z592,z3,z4,z5,z6]),(0,[z0,z2,z593,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z5,z150]),(0,[z0,z2,z3,z4,z5,z150,z6]),(0,[z0,z2,z3,z4,z5,z594,z6])]],
   [[(0,[z0,z2,z3,z4,z595,z5,z6]),(0,[z0,z2,z3,z4,z596,z5,z6]),(0,[z0,z2,z3,z4,z597,z5,z6]),(0,[z0,z2,z245,z4,z5,z144,z6]),(0,[z0,z72,z2,z3,z52,z5,z6]),(0,[z0,z399,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z138,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z598]),(1,[z0,z2,z3,z4,z183,z5])],[(0,[z0,z599,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z369,z6]),(0,[z0,z72,z2,z3,z11,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z600]),(0,[z0,z2,z3,z601,z4,z5,z6]),(0,[z0,z2,z602,z3,z4,z5,z6])],[(0,[z0,z2,z603,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z221,z6]),(0,[z0,z72,z2,z3,z4,z520,z6]),(0,[z0,z39,z2,z3,z200,z5,z6]),(0,[z0,z2,z139,z3,z4,z5,z21]),(0,[z0,z2,z3,z604,z4,z5,z6])],[(0,[z0,z45,z2,z33,z3,z4,z5]),(1,[z0,z2,z3,z4,z5,z407]),(0,[z0,z2,z3,z4,z31,z5,z6]),(1,[z0,z2,z3,z4,z5,z19]),(0,[z0,z2,z3,z4,z5,z147,z6]),(0,[z0,z2,z3,z4,z605,z5,z6]),(0,[z0,z2,z3,z138,z130,z5,z6])],[(0,[z0,z606,z2,z3,z4,z5,z6]),(0,[z607,z0,z2,z3,z4,z5,z6]),(0,[z608,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z218,z5,z6])],[(0,[z2,z29,z3,z129,z4,z5,z6]),(0,[z0,z18,z2,z106,z4,z5,z6]),(0,[z0,z18,z2,z33,z3,z4,z5]),(0,[z0,z2,z3,z609,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z610]),(0,[z0,z2,z3,z403,z11,z4,z5])],[(0,[z0,z611,z2,z3,z4,z5,z6]),(0,[z0,z2,z267,z3,z4,z56,z5]),(0,[z0,z2,z3,z4,z5,z612,z6]),(0,[z0,z2,z613,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z614,z5,z6])],[(0,[z0,z16,z2,z3,z57,z5,z6]),(0,[z0,z39,z2,z3,z11,z5,z6]),(0,[z0,z615,z2,z3,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z616,z6]),(0,[z0,z434,z2,z3,z4,z5,z6]),(0,[z0,z2,z139,z4,z5,z50,z6])],[(0,[z0,z2,z3,z4,z5,z617,z6]),(0,[z0,z2,z3,z11,z4,z5,z147]),(0,[z0,z2,z3,z4,z5,z206,z6]),(0,[z0,z2,z3,z4,z5,z618,z6]),(1,[z0,z2,z3,z11,z4,z5])],[(1,[z191,z102,z3,z4,z5,z6]),(0,[z619,z0,z2,z3,z4,z5,z6]),(0,[z0,z223,z2,z3,z4,z5,z6]),(0,[z137,z2,z3,z4,z5,z369,z6]),(0,[z0,z620,z2,z3,z4,z5,z6])],[(0,[z191,z0,z96,z3,z4,z5,z6]),(0,[z140,z0,z39,z2,z4,z5,z6]),(0,[z0,z2,z3,z621,z4,z5,z6]),(0,[z0,z2,z33,z180,z3,z4,z5]),(0,[z0,z422,z2,z3,z4,z5,z6])],[(0,[z78,z0,z2,z3,z4,z5,z221])],[(0,[z622,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z623,z6]),(0,[z0,z2,z3,z4,z5,z19,z6])],[(0,[z0,z2,z3,z4,z624,z5,z6]),(0,[z0,z625,z2,z3,z4,z5,z6]),(0,[z78,z0,z2,z3,z130,z5,z6]),(0,[z137,z0,z2,z3,z4,z5,z369]),(0,[z0,z39,z2,z26,z4,z5,z6]),(0,[z0,z2,z3,z4,z626,z5,z6])],[(0,[z0,z627,z2,z3,z4,z5,z6]),(0,[z0,z127,z3,z4,z5,z84,z6]),(0,[z0,z2,z3,z4,z130,z5,z6]),(0,[z0,z2,z3,z4,z628,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z70,z6]),(0,[z0,z72,z2,z3,z57,z5,z6]),(0,[z0,z629,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z505,z4,z5,z6]),(0,[z0,z630,z2,z3,z4,z5,z6]),(1,[z0,z2,z49,z4,z5,z21])],[(0,[z140,z0,z2,z27,z4,z5,z6]),(0,[z0,z39,z2,z46,z4,z5,z6]),(1,[z0,z2,z106,z4,z5,z6]),(1,[z0,z2,z33,z3,z4,z5]),(0,[z0,z2,z33,z3,z4,z4,z5])],[(0,[z0,z2,z3,z4,z631,z5,z6]),(0,[z632,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z633,z5,z6]),(0,[z0,z2,z3,z4,z382,z5,z144]),(0,[z0,z2,z634,z3,z4,z5,z6]),(0,[z0,z2,z3,z635,z4,z5,z6]),(0,[z0,z146,z2,z3,z4,z5,z147]),(0,[z636,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z33,z3,z11,z5,z6])],[(0,[z137,z0,z2,z3,z4,z5,z15]),(0,[z0,z2,z3,z52,z130,z5,z6]),(1,[z0,z2,z3,z4,z514,z6]),(0,[z0,z2,z3,z11,z130,z5,z6])],[(0,[z0,z2,z3,z4,z637,z5,z6]),(0,[z0,z638,z2,z3,z4,z5,z6]),(0,[z0,z2,z180,z4,z5,z50,z6]),(0,[z639,z0,z2,z3,z4,z5,z6])],[(1,[z0,z2,z336,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z640]),(0,[z0,z641,z2,z3,z4,z5,z6]),(0,[z0,z2,z149,z3,z130,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z642]),(0,[z643,z0,z2,z3,z4,z5,z6])],[(0,[z0,z2,z3,z138,z4,z131,z6]),(0,[z0,z2,z3,z11,z4,z446,z5]),(0,[z0,z2,z3,z4,z644,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z6,z645]),(0,[z646,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z182,z3,z4,z5])],[(0,[z0,z2,z3,z4,z647,z5,z6]),(0,[z0,z2,z3,z11,z4,z57,z5]),(0,[z0,z2,z3,z4,z5,z6,z648]),(0,[z0,z30,z2,z8,z3,z4,z6])],[(1,[z0,z2,z3,z4,z5,z447]),(0,[z0,z2,z649,z3,z4,z5,z6]),(0,[z0,z2,z650,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z651,z6])],[(0,[z652,z0,z2,z3,z4,z5,z6]),(0,[z209,z0,z2,z3,z138,z4,z6]),(0,[z0,z2,z33,z3,z26,z4,z5]),(0,[z0,z146,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z114,z5,z36])],[(0,[z0,z2,z3,z4,z5,z653,z6]),(0,[z0,z2,z3,z26,z4,z5,z6])],[(0,[z0,z2,z267,z3,z4,z5,z6]),(1,[z0,z45,z46,z4,z5,z6]),(0,[z0,z127,z18,z3,z4,z5,z6]),(0,[z0,z2,z3,z138,z4,z31,z6]),(0,[z0,z2,z3,z4,z654,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z655])],[(0,[z0,z53,z2,z99,z4,z5,z6]),(1,[z0,z2,z3,z4,z328,z5]),(1,[z0,z2,z271,z3,z4,z5]),(0,[z0,z455,z2,z3,z4,z5,z6]),(0,[z0,z2,z258,z4,z5,z131,z6])],[(0,[z0,z656,z2,z3,z4,z5,z6]),(0,[z290,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z657,z6]),(0,[z658,z0,z2,z3,z4,z5,z6]),(0,[z0,z659,z2,z3,z4,z5,z6]),(0,[z0,z2,z139,z3,z4,z5,z6]),(0,[z0,z2,z49,z3,z4,z5,z21]),(0,[z0,z30,z2,z3,z4,z5,z6])]],
   [[(1,[z12,z96,z3,z4,z5,z6]),(0,[z0,z2,z96,z3,z4,z5,z6]),(0,[z0,z2,z660,z3,z4,z5,z6]),(0,[z78,z0,z30,z2,z3,z5,z6]),(0,[z0,z2,z3,z11,z4,z31,z5]),(0,[z0,z2,z661,z3,z4,z5,z6]),(0,[z0,z2,z662,z3,z4,z5,z6])],[(0,[z0,z102,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z663]),(0,[z0,z2,z139,z3,z4,z5,z50])],[(0,[z191,z0,z102,z3,z4,z5,z6]),(0,[z0,z664,z2,z3,z4,z5,z6]),(0,[z0,z2,z665,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z666,z5,z6]),(0,[z667,z0,z2,z3,z4,z5,z6])],[(0,[z140,z0,z2,z3,z11,z4,z5])],[(0,[z0,z2,z3,z4,z5,z64,z6])],[(0,[z12,z0,z3,z52,z4,z5,z6]),(0,[z0,z16,z2,z3,z11,z4,z5]),(0,[z0,z2,z3,z4,z668,z5,z6]),(0,[z0,z2,z3,z11,z4,z5,z350]),(0,[z444,z0,z2,z33,z3,z4,z5])],[(0,[z0,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z13,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z669,z6])],[(0,[z0,z2,z3,z4,z5,z6,z670]),(0,[z142,z0,z2,z3,z11,z4,z5]),(0,[z0,z3,z52,z4,z57,z5,z6]),(0,[z671,z0,z2,z3,z4,z5,z6]),(0,[z0,z39,z2,z4,z200,z5,z6]),(1,[z0,z2,z149,z27,z5,z6]),(0,[z0,z2,z672,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z409,z6]),(0,[z0,z2,z3,z4,z5,z6,z350])]],
   [[(0,[z0,z673,z2,z3,z4,z5,z6]),(0,[z0,z674,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z556,z5,z6]),(0,[z0,z675,z2,z3,z4,z5,z6]),(0,[z0,z72,z2,z3,z4,z5,z407]),(0,[z0,z2,z3,z4,z5,z50,z36]),(0,[z0,z2,z181,z3,z4,z200,z6]),(0,[z0,z2,z3,z4,z5,z6,z676])],[(0,[z0,z677,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z678,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z679,z6]),(1,[z0,z2,z3,z4,z382,z5]),(1,[z0,z2,z190,z4,z5,z6])],[(0,[z77,z0,z2,z3,z130,z5,z6]),(1,[z0,z2,z3,z5,z471,z6])],[],[(0,[z140,z0,z2,z33,z3,z4,z5]),(0,[z680,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z180,z3,z4,z5,z6])],[(1,[z0,z223,z2,z4,z5,z6]),(0,[z0,z2,z33,z3,z208,z4,z5]),(0,[z0,z2,z3,z4,z681,z5,z6]),(0,[z0,z2,z347,z3,z4,z5,z6]),(0,[z0,z682,z2,z3,z4,z5,z6]),(0,[z0,z39,z2,z3,z27,z5,z6])],[(0,[z0,z2,z3,z4,z5,z6,z683]),(0,[z0,z16,z2,z33,z3,z4,z5]),(0,[z0,z72,z2,z3,z11,z4,z5]),(0,[z0,z2,z3,z4,z684,z5,z6]),(0,[z685,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z686,z3,z4,z5,z6])],[(0,[z687,z0,z2,z3,z4,z5,z6]),(0,[z688,z0,z2,z3,z4,z5,z6]),(0,[z0,z689,z2,z3,z4,z5,z6]),(0,[z137,z0,z2,z3,z4,z5,z6])]],
   [[(0,[z12,z0,z2,z3,z4,z55,z6]),(1,[z0,z2,z3,z73,z4,z6]),(0,[z0,z2,z3,z4,z5,z144,z6]),(0,[z142,z0,z2,z33,z3,z4,z5]),(0,[z0,z2,z27,z4,z200,z5,z6]),(0,[z0,z2,z3,z4,z5,z6,z86])],[(0,[z690,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z691,z5,z6]),(0,[z0,z2,z3,z692,z4,z5,z6]),(0,[z0,z2,z3,z344,z11,z4,z5])],[(0,[z0,z693,z2,z3,z4,z5,z6]),(0,[z0,z694,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z695,z4,z5,z6]),(0,[z0,z53,z146,z3,z4,z5,z6]),(0,[z0,z696,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z697,z5,z6]),(0,[z0,z2,z3,z4,z5,z698,z6])],[(0,[z194,z0,z39,z2,z4,z5,z6]),(1,[z0,z220,z2,z3,z4,z6]),(0,[z0,z2,z3,z699,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z5,z369]),(0,[z0,z2,z3,z4,z5,z700,z6]),(0,[z0,z18,z2,z60,z4,z5,z6]),(0,[z701,z0,z2,z3,z4,z5,z6]),(1,[z0,z2,z139,z4,z5,z50])],[(0,[z0,z2,z3,z702,z4,z5,z6]),(0,[z0,z158,z45,z3,z4,z5,z6]),(0,[z0,z39,z2,z3,z11,z4,z5]),(0,[z0,z30,z2,z3,z138,z5,z6])],[(0,[z0,z2,z3,z4,z200,z5,z6]),(0,[z0,z2,z3,z5,z64,z6,z350])],[(0,[z95,z209,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z133,z5,z6]),(0,[z703,z0,z2,z3,z4,z5,z6]),(0,[z0,z30,z2,z3,z4,z131,z6]),(0,[z0,z2,z3,z4,z704,z5,z6])],[(0,[z0,z72,z2,z33,z3,z4,z5]),(0,[z0,z53,z2,z3,z4,z5,z147]),(0,[z0,z2,z3,z4,z5,z6,z705]),(0,[z0,z2,z3,z11,z4,z5,z21]),(0,[z498,z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z707,z3,z4,z5,z6]),(0,[z0,z2,z708,z4,z5,z6]),(0,[z0,z2,z3,z11,z709,z5]),(0,[z0,z2,z3,z4,z710,z5]),(0,[z0,z30,z2,z3,z131,z6]),(0,[z0,z2,z581,z3,z11,z5])],[(0,[z0,z2,z3,z13,z5,z6]),(0,[z0,z267,z3,z330,z4,z5]),(0,[z0,z2,z711,z3,z4,z5]),(0,[z0,z2,z4,z712,z5,z6]),(0,[z0,z2,z3,z11,z5,z289]),(0,[z0,z2,z3,z4,z713,z6]),(0,[z0,z455,z2,z3,z11,z5])],[(0,[z0,z39,z2,z424,z5,z6]),(0,[z585,z2,z129,z4,z5,z6]),(0,[z0,z164,z33,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z714]),(0,[z0,z158,z715,z4,z5,z6]),(0,[z0,z2,z3,z243,z130,z6]),(0,[z0,z2,z716,z3,z4,z5]),(0,[z0,z2,z3,z717,z5,z6]),(0,[z0,z160,z2,z3,z5,z150]),(0,[z0,z2,z3,z11,z395,z5]),(0,[z0,z2,z49,z4,z5,z718]),(0,[z0,z2,z719,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z720]),(0,[z95,z3,z4,z24,z144,z6]),(0,[z0,z2,z3,z264,z5,z19]),(0,[z0,z2,z3,z4,z114,z92]),(0,[z0,z2,z3,z4,z218,z610]),(0,[z0,z355,z2,z3,z11,z5])],[(0,[z0,z2,z3,z721,z5,z6]),(0,[z0,z2,z3,z4,z5,z722]),(0,[z0,z723,z3,z4,z5,z6]),(0,[z0,z340,z3,z24,z5,z6]),(0,[z0,z2,z724,z4,z5,z6]),(0,[z0,z2,z3,z725,z5,z6]),(0,[z0,z2,z726,z4,z5,z6]),(0,[z0,z345,z2,z3,z11,z5])],[(0,[z0,z2,z3,z727,z13,z5]),(0,[z0,z2,z3,z728,z4,z5]),(0,[z0,z2,z3,z11,z338,z5]),(0,[z0,z3,z4,z382,z24,z5]),(1,[z0,z2,z3,z11,z520]),(0,[z0,z2,z33,z3,z118,z5]),(0,[z0,z39,z2,z181,z200,z6]),(0,[z0,z2,z3,z4,z729,z5]),(0,[z0,z2,z139,z4,z5,z718])],[(0,[z0,z2,z3,z4,z5,z730]),(0,[z0,z2,z3,z4,z5,z731]),(0,[z0,z2,z3,z4,z732,z6]),(0,[z437,z2,z29,z4,z5,z6]),(0,[z0,z434,z245,z4,z5,z6]),(0,[z0,z317,z3,z4,z31,z6]),(0,[z0,z2,z258,z11,z4,z5]),(0,[z0,z2,z3,z4,z229,z350])],[(0,[z0,z2,z33,z106,z4,z5]),(0,[z0,z2,z182,z3,z4,z5]),(0,[z0,z2,z33,z258,z4,z5])]],
   [[(0,[z0,z2,z3,z4,z5,z733]),(0,[z0,z2,z3,z11,z647,z5]),(0,[z0,z2,z3,z11,z481,z5]),(0,[z0,z2,z734,z4,z5,z6])],[(0,[z77,z2,z3,z735,z5,z6]),(0,[z0,z2,z736,z4,z5,z6]),(0,[z0,z2,z3,z11,z432,z5]),(0,[z0,z2,z3,z57,z520,z6]),(0,[z0,z2,z3,z5,z64,z86])],[(0,[z0,z2,z737,z3,z4,z5]),(0,[z77,z2,z3,z11,z56,z5]),(0,[z0,z2,z3,z4,z738,z6]),(0,[z0,z16,z3,z11,z57,z5]),(0,[z0,z30,z2,z3,z171,z6]),(0,[z0,z39,z2,z149,z11,z5]),(0,[z0,z2,z149,z3,z183,z5]),(0,[z0,z2,z139,z420,z4,z5]),(0,[z0,z739,z2,z3,z5,z6])],[(0,[z0,z2,z3,z4,z740,z6]),(0,[z0,z158,z33,z26,z4,z5]),(0,[z0,z2,z4,z5,z741,z6]),(0,[z0,z160,z2,z3,z11,z5]),(0,[z0,z2,z742,z11,z4,z5])],[(0,[z0,z2,z4,z5,z743,z6]),(0,[z0,z2,z744,z4,z5,z6]),(0,[z0,z45,z46,z4,z5,z6]),(0,[z0,z2,z128,z3,z118,z5]),(0,[z0,z2,z149,z5,z518,z6]),(0,[z0,z2,z333,z4,z5,z21]),(0,[z0,z2,z3,z11,z485,z5])],[(0,[z0,z2,z745,z4,z5,z6]),(0,[z0,z2,z3,z746,z4,z5]),(0,[z0,z2,z3,z4,z747,z6]),(0,[z0,z2,z748,z4,z5,z6]),(0,[z0,z164,z3,z5,z17,z6]),(0,[z0,z2,z749,z4,z5,z6]),(0,[z0,z2,z271,z3,z4,z5]),(0,[z0,z2,z3,z5,z750,z6])],[(0,[z0,z2,z3,z4,z5,z751]),(0,[z0,z2,z3,z4,z752,z6]),(0,[z0,z2,z3,z753,z5,z6]),(0,[z0,z53,z99,z4,z5,z36]),(0,[z0,z2,z33,z3,z143,z5]),(0,[z0,z2,z49,z4,z5,z92])],[(0,[z0,z2,z336,z368,z5,z6]),(0,[z0,z2,z754,z4,z5,z6]),(0,[z0,z434,z340,z3,z5,z6]),(0,[z0,z2,z3,z755,z5,z6]),(0,[z0,z39,z2,z275,z5,z6]),(0,[z0,z2,z756,z3,z4,z6]),(0,[z0,z2,z180,z4,z698,z6])]],
   [[(0,[z0,z757,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z193,z6]),(0,[z0,z422,z2,z3,z4,z229])],[(0,[z0,z2,z3,z758,z5,z6]),(0,[z209,z0,z30,z2,z3,z11]),(0,[z2,z3,z4,z5,z759,z15]),(0,[z0,z16,z3,z57,z5,z6]),(0,[z0,z30,z2,z3,z59,z5]),(0,[z0,z2,z8,z4,z704,z6])],[(0,[z0,z2,z3,z4,z5,z760]),(0,[z0,z2,z3,z4,z5,z761]),(0,[z0,z3,z4,z5,z762,z6]),(0,[z0,z2,z245,z11,z4,z5]),(0,[z0,z763,z3,z4,z5,z6]),(0,[z0,z2,z106,z264,z5,z6])],[(0,[z0,z2,z3,z368,z5,z447]),(0,[z77,z2,z33,z3,z56,z5]),(0,[z0,z2,z3,z56,z5,z221]),(0,[z0,z2,z764,z3,z5,z6]),(0,[z0,z16,z33,z3,z57,z5]),(0,[z0,z2,z3,z765,z264,z5])],[(0,[z140,z2,z129,z4,z5,z6]),(0,[z0,z2,z4,z5,z766,z6]),(0,[z137,z2,z686,z3,z4,z5]),(0,[z0,z2,z3,z5,z206,z6]),(0,[z0,z2,z3,z11,z697,z5])],[(0,[z0,z2,z3,z4,z5,z767]),(0,[z0,z2,z3,z4,z768,z6]),(0,[z0,z72,z3,z52,z5,z407])],[(0,[z0,z2,z769,z4,z5,z6]),(0,[z0,z220,z2,z266,z4,z6]),(0,[z0,z2,z3,z4,z770,z6]),(0,[z0,z317,z3,z52,z5,z6]),(0,[z0,z2,z3,z11,z626,z5])],[(0,[z0,z3,z4,z31,z248,z6]),(0,[z0,z2,z3,z4,z5,z771]),(0,[z137,z2,z3,z268,z5,z369]),(0,[z0,z2,z3,z772,z4,z5]),(0,[z0,z30,z2,z3,z11,z131])]],
   [[(0,[z0,z2,z3,z773,z4,z5]),(0,[z0,z2,z3,z4,z5,z221]),(0,[z0,z2,z190,z4,z5,z6]),(1,[z0,z2,z49,z4,z514])],[(0,[z12,z96,z3,z368,z5,z6])],[(0,[z0,z39,z2,z774,z5,z6])],[(0,[z0,z2,z3,z4,z775,z6]),(0,[z0,z2,z3,z130,z5,z221]),(0,[z0,z2,z347,z4,z5,z407]),(0,[z0,z3,z4,z5,z776,z36]),(0,[z0,z2,z3,z138,z130,z6])],[(0,[z0,z2,z777,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z778]),(0,[z0,z2,z505,z4,z5,z407])],[(0,[z0,z2,z267,z266,z4,z5]),(0,[z137,z2,z165,z3,z4,z5]),(0,[z0,z72,z2,z3,z11,z91]),(0,[z0,z30,z2,z201,z3,z6]),(0,[z0,z2,z3,z4,z5,z779])],[(0,[z0,z2,z3,z4,z780,z6]),(0,[z0,z340,z2,z3,z11,z5]),(1,[z0,z3,z781,z5,z6])],[(0,[z0,z2,z3,z11,z4,z248]),(0,[z0,z2,z3,z4,z782,z6]),(0,[z0,z2,z3,z4,z5,z783]),(0,[z0,z2,z3,z784,z5,z6]),(1,[z2,z3,z4,z5,z759]),(0,[z0,z2,z3,z785,z5,z6]),(0,[z0,z72,z3,z52,z5,z467]),(0,[z0,z39,z2,z181,z4,z6]),(0,[z0,z160,z2,z8,z3,z6])]],
   [[(0,[z2,z3,z11,z22,z208,z5]),(0,[z0,z2,z216,z3,z4,z5]),(0,[z0,z557,z3,z4,z5,z147]),(0,[z0,z2,z3,z11,z5,z407]),(0,[z0,z2,z180,z206,z9,z6]),(0,[z0,z2,z3,z130,z786,z6])],[(0,[z0,z16,z3,z368,z5,z6]),(0,[z0,z434,z3,z293,z5,z6]),(0,[z0,z340,z2,z556,z5,z6]),(0,[z0,z2,z3,z787,z5,z6]),(0,[z0,z366,z26,z4,z5,z6]),(0,[z0,z2,z3,z788,z4,z5]),(0,[z0,z2,z3,z4,z5,z789]),(0,[z0,z2,z3,z4,z520,z407]),(0,[z0,z39,z2,z11,z200,z5]),(0,[z790,z0,z3,z4,z5,z6])],[(0,[z0,z220,z2,z3,z4,z6]),(1,[z0,z715,z4,z5,z6]),(0,[z0,z299,z46,z4,z5,z6]),(0,[z0,z2,z505,z11,z4,z5]),(0,[z0,z2,z791,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z792]),(0,[z0,z2,z139,z4,z5,z50]),(0,[z0,z2,z3,z193,z134,z6]),(0,[z0,z2,z3,z4,z114,z398])],[(0,[z0,z2,z4,z5,z793,z6]),(0,[z0,z2,z3,z4,z5,z794])],[(0,[z0,z434,z3,z4,z248,z6]),(0,[z0,z223,z2,z241,z4,z5]),(0,[z0,z158,z26,z11,z4,z5]),(0,[z0,z2,z124,z3,z11,z5]),(0,[z0,z2,z33,z3,z644,z5])],[(0,[z77,z3,z330,z56,z5,z6]),(0,[z0,z2,z795,z3,z11,z5]),(0,[z0,z220,z2,z3,z17,z6]),(0,[z0,z2,z3,z796,z5,z6]),(0,[z0,z2,z3,z11,z159,z5]),(1,[z0,z3,z4,z797,z6]),(0,[z0,z2,z3,z138,z574,z6]),(0,[z0,z30,z2,z3,z11,z31]),(0,[z0,z2,z3,z4,z798,z6])],[(0,[z0,z2,z799,z4,z5,z6]),(0,[z63,z2,z3,z4,z5,z15]),(0,[z0,z2,z500,z4,z5,z21]),(0,[z0,z455,z2,z3,z321,z5])],[(0,[z0,z2,z273,z4,z55,z6]),(0,[z0,z2,z3,z800,z5,z6]),(0,[z0,z2,z3,z4,z801,z5]),(0,[z0,z2,z3,z4,z802,z6]),(0,[z0,z2,z3,z4,z5,z803]),(0,[z0,z53,z3,z4,z5,z776]),(0,[z0,z39,z30,z2,z180,z6]),(0,[z0,z2,z3,z5,z206,z804]),(0,[z0,z2,z33,z8,z4,z68])]],
   [[(0,[z0,z2,z33,z3,z4,z248]),(0,[z0,z805,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z806]),(0,[z0,z2,z4,z5,z807,z6]),(0,[z0,z2,z808,z3,z4,z5]),(0,[z0,z222,z2,z3,z118,z5]),(0,[z0,z39,z2,z3,z183,z5]),(0,[z0,z2,z149,z3,z328,z5]),(0,[z0,z2,z3,z4,z5,z809]),(0,[z0,z2,z258,z130,z5,z6]),(0,[z0,z2,z3,z11,z5,z64])],[(0,[z0,z3,z4,z24,z5,z6]),(0,[z0,z2,z266,z4,z5,z6]),(0,[z0,z2,z267,z3,z4,z5]),(0,[z0,z345,z3,z57,z5,z6]),(0,[z0,z2,z3,z810,z5,z6])],[(1,[z0,z2,z347,z11,z5]),(0,[z0,z2,z3,z4,z5,z804]),(0,[z0,z30,z2,z3,z11,z398]),(0,[z0,z2,z3,z4,z218,z446])],[(0,[z0,z223,z164,z4,z5,z6]),(0,[z0,z811,z2,z3,z5,z6]),(0,[z0,z2,z812,z3,z4,z5])],[(0,[z0,z2,z3,z241,z73,z4]),(0,[z2,z3,z4,z5,z759,z6]),(0,[z0,z696,z26,z4,z5,z6]),(0,[z0,z2,z813,z4,z5,z6]),(0,[z0,z814,z2,z3,z4,z5])],[(0,[z0,z434,z4,z556,z5,z6]),(0,[z0,z2,z321,z5,z409,z6])],[(0,[z0,z2,z3,z815,z5,z6]),(0,[z0,z2,z3,z4,z5,z816]),(0,[z140,z2,z20,z4,z5,z6]),(0,[z0,z2,z3,z817,z5,z6]),(0,[z0,z2,z3,z818,z5,z6]),(0,[z0,z2,z3,z228,z5,z36]),(0,[z444,z0,z2,z3,z11,z5]),(0,[z0,z39,z2,z374,z5,z6])],[(0,[z0,z2,z3,z13,z5,z337]),(0,[z191,z3,z4,z565,z5,z6]),(0,[z0,z2,z3,z4,z819,z6]),(0,[z0,z2,z33,z4,z556,z5]),(0,[z0,z2,z3,z59,z4,z5]),(0,[z0,z2,z3,z820,z5,z6]),(0,[z0,z18,z3,z4,z797,z6]),(0,[z0,z2,z3,z5,z64,z6]),(0,[z0,z2,z821,z4,z5,z6])]],
   [[(0,[z0,z2,z273,z13,z5,z6]),(0,[z0,z2,z822,z4,z5,z6]),(0,[z0,z2,z3,z823,z4,z6]),(0,[z0,z220,z2,z3,z11,z4]),(0,[z0,z2,z3,z4,z5,z824]),(0,[z0,z2,z3,z4,z5,z825]),(0,[z0,z2,z3,z520,z17,z6]),(0,[z316,z0,z2,z3,z11,z5]),(0,[z0,z18,z3,z4,z31,z19]),(0,[z0,z2,z38,z3,z11,z5]),(0,[z0,z826,z3,z4,z5,z6]),(1,[z0,z2,z774,z5,z6]),(0,[z0,z2,z8,z4,z68,z6])],[(0,[z0,z2,z827,z3,z5,z6]),(0,[z0,z2,z3,z4,z828,z6]),(0,[z77,z2,z3,z73,z56,z6]),(0,[z0,z220,z164,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z70]),(0,[z0,z3,z715,z4,z5,z6]),(0,[z0,z3,z781,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z520]),(0,[z0,z2,z33,z60,z4,z5]),(0,[z0,z2,z3,z5,z829,z6]),(0,[z0,z2,z4,z68,z830,z6]),(0,[z0,z2,z33,z3,z5,z64])],[(0,[z140,z2,z33,z129,z4,z5]),(0,[z77,z164,z3,z56,z5,z6]),(0,[z0,z2,z245,z4,z382,z5]),(0,[z0,z2,z3,z295,z114,z5]),(0,[z0,z2,z33,z180,z4,z9]),(0,[z0,z2,z49,z4,z514,z5]),(0,[z0,z30,z2,z258,z5,z6]),(0,[z0,z2,z76,z3,z4,z5]),(0,[z0,z2,z3,z138,z786,z6]),(0,[z0,z2,z3,z11,z5,z831])],[(0,[z0,z2,z336,z4,z5,z337]),(0,[z0,z223,z2,z11,z56,z5]),(0,[z0,z2,z3,z208,z5,z221]),(0,[z0,z2,z832,z4,z5,z6]),(0,[z0,z2,z3,z833,z4,z5]),(0,[z0,z834,z3,z4,z5,z6]),(0,[z0,z2,z4,z5,z718,z6])],[(0,[z0,z2,z33,z245,z4,z5]),(0,[z0,z16,z2,z3,z59,z5]),(0,[z0,z39,z2,z328,z200,z5]),(0,[z0,z2,z3,z4,z5,z86])],[(0,[z0,z2,z3,z835,z5,z6]),(0,[z0,z836,z3,z4,z5,z6]),(0,[z0,z2,z837,z4,z5,z6]),(0,[z0,z2,z128,z3,z4,z653]),(0,[z0,z2,z3,z709,z4,z5]),(0,[z0,z30,z2,z33,z3,z131])],[(0,[z0,z2,z3,z4,z5,z838]),(0,[z0,z2,z3,z4,z839,z6]),(0,[z0,z2,z3,z4,z840,z5]),(0,[z0,z2,z841,z4,z5,z6])],[(0,[z0,z3,z842,z4,z5,z6]),(0,[z0,z2,z3,z4,z843,z6]),(0,[z0,z2,z3,z844,z5,z6]),(0,[z0,z715,z26,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z845]),(0,[z0,z3,z11,z330,z4,z5]),(0,[z0,z2,z26,z4,z514,z6]),(0,[z0,z2,z3,z4,z846,z6]),(0,[z0,z2,z3,z4,z5,z847])],[(0,[z0,z2,z3,z13,z248,z6]),(0,[z0,z3,z4,z848,z5,z6]),(0,[z0,z2,z3,z4,z849,z5]),(0,[z0,z2,z3,z4,z830,z6]),(0,[z0,z2,z49,z228,z5,z21])],[(0,[z137,z2,z3,z295,z5,z369]),(0,[z0,z45,z33,z46,z4,z5]),(0,[z0,z2,z33,z3,z4,z520]),(0,[z0,z160,z2,z180,z5,z6]),(0,[z0,z2,z3,z321,z5,z6])],[(0,[z0,z2,z3,z4,z5,z850]),(0,[z0,z2,z33,z273,z4,z5]),(0,[z0,z851,z2,z4,z5,z6]),(0,[z0,z2,z3,z5,z852,z6]),(0,[z0,z2,z149,z3,z853,z5]),(0,[z0,z455,z2,z3,z4,z284]),(0,[z0,z2,z33,z3,z5,z831])],[(0,[z0,z164,z3,z11,z4,z5]),(0,[z0,z340,z2,z33,z3,z5]),(0,[z2,z3,z4,z5,z369,z759]),(0,[z0,z2,z46,z4,z514,z6]),(0,[z0,z16,z3,z332,z5,z6]),(0,[z0,z146,z2,z3,z118,z5]),(0,[z0,z2,z180,z4,z830,z6]),(0,[z0,z2,z3,z228,z514,z6])],[(0,[z0,z2,z336,z4,z248,z6]),(0,[z12,z96,z3,z4,z5,z337]),(0,[z0,z2,z3,z5,z854,z6]),(0,[z0,z855,z3,z4,z5,z6]),(0,[z0,z354,z3,z332,z4,z5])],[(0,[z0,z2,z3,z856,z5,z6]),(0,[z0,z340,z2,z3,z5,z6]),(0,[z0,z16,z3,z781,z5,z6])],[(0,[z0,z2,z857,z4,z5,z6]),(0,[z0,z858,z3,z4,z5,z6]),(0,[z0,z2,z3,z11,z118,z5]),(0,[z0,z18,z106,z4,z31,z6]),(0,[z0,z859,z2,z3,z4,z5]),(0,[z0,z3,z4,z5,z6,z776]),(0,[z0,z2,z4,z774,z5,z6]),(0,[z0,z39,z2,z180,z11,z5]),(0,[z0,z2,z33,z190,z4,z5])]],
   [[(0,[z0,z220,z2,z3,z52,z6]),(0,[z0,z434,z3,z4,z84,z6]),(0,[z0,z2,z665,z27,z5,z6]),(0,[z0,z2,z503,z3,z11,z5]),(0,[z0,z127,z3,z4,z84,z6]),(0,[z0,z2,z60,z264,z5,z6]),(0,[z0,z2,z3,z11,z301,z5]),(0,[z0,z30,z2,z76,z3,z131]),(0,[z0,z2,z165,z3,z11,z5])],[(0,[z0,z2,z3,z4,z248,z447]),(0,[z0,z2,z860,z4,z5,z6]),(0,[z0,z220,z2,z3,z241,z4]),(0,[z0,z2,z861,z3,z4,z5]),(0,[z0,z45,z715,z4,z5,z6]),(0,[z0,z16,z3,z59,z57,z5]),(0,[z0,z2,z352,z3,z4,z5]),(0,[z0,z2,z3,z133,z5,z6]),(0,[z0,z30,z2,z258,z3,z6])],[(0,[z0,z2,z3,z862,z5,z6]),(0,[z0,z2,z4,z5,z863,z6])],[(0,[z0,z2,z864,z3,z5,z6]),(0,[z0,z72,z2,z3,z709,z5])],[(0,[z0,z2,z3,z4,z865,z6]),(0,[z607,z0,z2,z3,z11,z5]),(0,[z0,z2,z3,z138,z614,z6])],[(0,[z0,z2,z3,z368,z55,z6]),(0,[z0,z2,z3,z4,z5,z866]),(0,[z0,z2,z3,z867,z5,z6]),(0,[z0,z2,z868,z4,z5,z6]),(0,[z0,z2,z3,z264,z5,z85]),(0,[z0,z146,z3,z4,z5,z147]),(0,[z0,z2,z3,z11,z228,z5]),(0,[z0,z2,z3,z5,z869,z6])],[(0,[z0,z2,z273,z4,z5,z6]),(0,[z0,z127,z3,z11,z4,z84]),(0,[z0,z39,z2,z3,z328,z5]),(0,[z0,z2,z3,z11,z601,z5]),(0,[z0,z2,z128,z190,z4,z5])],[(0,[z12,z96,z3,z4,z248,z6]),(0,[z0,z2,z870,z3,z4,z5]),(0,[z0,z434,z3,z11,z4,z5]),(0,[z0,z2,z3,z5,z871,z6])]],
   [[(0,[z0,z2,z3,z5,z872,z6]),(0,[z0,z2,z3,z4,z5,z873]),(0,[z0,z33,z3,z4,z24,z5]),(1,[z0,z160,z2,z180,z6]),(0,[z0,z2,z874,z3,z4,z5]),(0,[z0,z30,z2,z211,z131,z6])],[(0,[z0,z2,z3,z875,z4,z6]),(0,[z2,z3,z11,z208,z56,z5]),(0,[z0,z2,z3,z130,z679,z6]),(0,[z0,z2,z512,z3,z11,z5]),(0,[z0,z2,z3,z4,z5,z876]),(0,[z0,z160,z2,z180,z3,z6]),(0,[z0,z30,z2,z258,z131,z6])],[(0,[z0,z2,z3,z4,z877,z6]),(0,[z0,z223,z2,z11,z5,z6]),(0,[z0,z2,z149,z11,z27,z5]),(0,[z0,z30,z2,z3,z172,z131])],[(0,[z0,z878,z2,z3,z4,z6]),(0,[z0,z2,z3,z879,z4,z5]),(0,[z0,z2,z3,z4,z880,z5]),(0,[z0,z2,z4,z881,z5,z6]),(0,[z0,z2,z139,z4,z5,z490]),(0,[z0,z2,z3,z4,z882,z6]),(0,[z0,z2,z149,z27,z5,z61]),(0,[z0,z2,z3,z4,z5,z883]),(0,[z0,z2,z884,z3,z4,z6]),(0,[z0,z2,z3,z4,z885,z5])],[(0,[z2,z3,z735,z56,z5,z6]),(0,[z0,z72,z2,z347,z11,z5]),(0,[z0,z2,z886,z4,z5,z6]),(0,[z0,z2,z3,z887,z4,z5]),(0,[z0,z2,z33,z181,z3,z4]),(0,[z0,z2,z888,z11,z4,z5])],[(0,[z0,z2,z889,z4,z5,z6]),(0,[z0,z2,z3,z890,z4,z5]),(0,[z0,z2,z891,z4,z5,z6]),(0,[z0,z2,z4,z5,z892,z6]),(0,[z0,z2,z3,z893,z4,z5])],[(0,[z0,z220,z2,z33,z3,z4]),(0,[z2,z3,z4,z5,z843,z6]),(0,[z0,z2,z3,z787,z4,z5]),(0,[z0,z894,z3,z4,z5,z6]),(0,[z0,z2,z3,z11,z853,z5]),(0,[z0,z895,z160,z2,z3,z5]),(0,[z0,z2,z33,z3,z228,z5]),(0,[z444,z0,z2,z3,z228,z5]),(0,[z0,z2,z3,z5,z786,z6])],[(0,[z0,z2,z3,z5,z896,z117]),(0,[z0,z2,z3,z4,z897,z6]),(0,[z0,z72,z3,z11,z52,z5]),(0,[z0,z127,z33,z3,z4,z84]),(0,[z0,z696,z3,z4,z5,z36]),(0,[z0,z2,z128,z3,z4,z213]),(0,[z331,z0,z2,z3,z4,z114])]],
   [[(0,[z2,z898,z3,z4,z5,z6]),(0,[z0,z434,z33,z3,z4,z5]),(0,[z0,z460,z2,z3,z11,z5]),(0,[z0,z3,z4,z31,z797,z6]),(0,[z0,z39,z2,z11,z68,z5]),(0,[z0,z2,z181,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z899]),(0,[z0,z2,z3,z11,z5,z134])],[(0,[z0,z2,z900,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z901]),(0,[z0,z2,z3,z4,z5,z117]),(0,[z0,z2,z3,z4,z902,z5]),(0,[z0,z2,z3,z5,z903,z6]),(0,[z0,z222,z2,z3,z11,z5]),(0,[z0,z16,z3,z11,z332,z5]),(0,[z0,z2,z49,z4,z5,z698])],[(0,[z0,z2,z3,z4,z904,z5]),(0,[z0,z2,z3,z4,z5,z905]),(0,[z0,z2,z3,z4,z906,z6])],[(0,[z12,z440,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z907,z6]),(0,[z0,z16,z352,z3,z57,z5]),(1,[z0,z2,z3,z5,z831]),(0,[z0,z2,z33,z3,z321,z5])],[(0,[z191,z102,z3,z11,z4,z5]),(0,[z0,z30,z2,z8,z3,z11])],[(0,[z209,z2,z3,z604,z4,z6]),(0,[z0,z2,z149,z3,z11,z5]),(0,[z0,z2,z3,z11,z229,z5])],[(0,[z0,z2,z908,z4,z5,z6]),(0,[z0,z3,z330,z73,z4,z6]),(0,[z0,z2,z3,z4,z5,z909]),(0,[z0,z2,z910,z3,z4,z5]),(0,[z0,z355,z399,z3,z4,z5])],[(0,[z0,z2,z3,z911,z5,z6]),(0,[z0,z693,z2,z3,z11,z5]),(0,[z0,z3,z4,z31,z578,z6]),(0,[z0,z2,z3,z912,z5,z6]),(0,[z0,z2,z913,z4,z5,z6]),(0,[z0,z2,z35,z11,z4,z5]),(0,[z0,z2,z33,z3,z5,z17])]],
   [[(1,[z0,z223,z2,z11,z5]),(0,[z0,z2,z3,z5,z896,z6]),(0,[z0,z440,z2,z3,z11,z5]),(0,[z0,z72,z33,z3,z52,z5]),(0,[z0,z454,z3,z4,z84,z6]),(0,[z0,z2,z914,z3,z4,z5])],[(1,[z2,z915,z4,z5,z6]),(0,[z78,z0,z220,z2,z3,z6]),(0,[z0,z2,z347,z3,z11,z5]),(0,[z0,z2,z4,z5,z718,z21]),(0,[z0,z2,z33,z3,z5,z134]),(0,[z0,z2,z884,z3,z11,z4]),(0,[z0,z2,z3,z5,z831,z6])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z0,z2,z916,z3,z4,z5]),(0,[z0,z2,z3,z4,z917,z6]),(0,[z0,z2,z33,z918,z4,z5]),(0,[z0,z2,z128,z3,z321,z5])],[(0,[z0,z2,z3,z11,z13,z5]),(0,[z95,z340,z2,z3,z144,z6]),(0,[z0,z340,z2,z3,z31,z6]),(0,[z0,z2,z3,z787,z5,z117]),(0,[z0,z2,z3,z4,z5,z919]),(0,[z0,z2,z3,z4,z514,z36]),(0,[z0,z2,z526,z4,z5,z21])],[(0,[z0,z2,z106,z11,z4,z5]),(0,[z0,z2,z3,z4,z5,z156]),(0,[z0,z2,z3,z786,z131,z6]),(0,[z290,z2,z165,z3,z4,z5])],[(0,[z191,z102,z33,z3,z4,z5]),(0,[z0,z920,z3,z4,z5,z6]),(0,[z0,z216,z3,z4,z24,z5]),(0,[z0,z2,z3,z921,z5,z6]),(0,[z0,z127,z3,z4,z797,z6]),(0,[z0,z2,z3,z765,z4,z5]),(0,[z0,z2,z3,z922,z5,z6])],[(0,[z12,z571,z3,z4,z5,z6]),(0,[z95,z2,z3,z11,z4,z144]),(0,[z0,z2,z33,z3,z293,z5]),(0,[z0,z2,z923,z3,z5,z6]),(0,[z0,z2,z181,z3,z11,z4]),(0,[z0,z2,z924,z11,z4,z5]),(0,[z0,z479,z2,z3,z11,z5])],[(0,[z0,z2,z3,z727,z4,z5]),(0,[z0,z2,z925,z3,z4,z6]),(0,[z0,z2,z926,z3,z4,z5]),(0,[z0,z2,z123,z4,z5,z21])]],
   [[(0,[z0,z2,z336,z11,z4,z5]),(0,[z0,z2,z3,z4,z927,z6]),(0,[z0,z2,z928,z4,z5,z6]),(0,[z0,z2,z3,z11,z268,z5]),(0,[z0,z2,z180,z11,z4,z9]),(0,[z0,z2,z49,z3,z4,z514]),(0,[z0,z2,z516,z3,z11,z5]),(0,[z0,z2,z3,z4,z786,z6])],[(0,[z0,z929,z2,z3,z4,z6]),(0,[z0,z2,z73,z266,z4,z6]),(0,[z0,z2,z3,z4,z930,z6]),(0,[z95,z2,z3,z4,z843,z6]),(0,[z2,z3,z4,z126,z843,z6]),(0,[z0,z2,z3,z4,z5,z759]),(0,[z0,z2,z3,z4,z931,z6]),(0,[z0,z2,z3,z5,z17,z407]),(0,[z0,z2,z3,z4,z427,z6]),(0,[z0,z30,z2,z3,z5,z61])],[(0,[z0,z2,z3,z241,z4,z5]),(0,[z0,z2,z3,z4,z5,z932]),(0,[z0,z7,z2,z3,z11,z5]),(0,[z0,z2,z3,z11,z5,z86])],[(0,[z0,z164,z3,z73,z4,z6]),(0,[z0,z2,z3,z4,z5,z933]),(0,[z0,z2,z661,z3,z11,z5]),(0,[z0,z2,z139,z3,z4,z514])],[(0,[z0,z2,z33,z3,z13,z5]),(0,[z0,z2,z3,z118,z5,z369]),(0,[z0,z2,z3,z4,z91,z6]),(0,[z0,z2,z3,z4,z5,z934]),(0,[z0,z2,z27,z774,z5,z6])],[(0,[z0,z2,z3,z4,z5,z935]),(0,[z142,z2,z3,z4,z5,z15]),(0,[z0,z2,z180,z3,z4,z150])],[(0,[z0,z936,z3,z4,z5,z6]),(0,[z0,z2,z3,z937,z5,z6]),(0,[z0,z2,z3,z4,z938,z6]),(0,[z0,z2,z939,z4,z5,z6]),(0,[z0,z2,z180,z4,z9,z6]),(0,[z0,z2,z4,z68,z349,z6]),(0,[z0,z2,z49,z4,z514,z21])],[(0,[z95,z2,z33,z3,z4,z144]),(0,[z0,z434,z3,z4,z382,z5]),(0,[z0,z45,z46,z11,z4,z5]),(0,[z0,z39,z2,z647,z5,z6]),(0,[z0,z72,z16,z3,z11,z5]),(0,[z0,z2,z3,z4,z5,z940]),(0,[z0,z2,z180,z4,z312,z6])]],
   [[(0,[z0,z2,z3,z11,z208,z5]),(0,[z0,z2,z941,z3,z4,z6]),(0,[z0,z72,z2,z3,z11,z5]),(0,[z0,z2,z33,z35,z4,z5]),(0,[z0,z2,z3,z118,z5,z21]),(0,[z0,z2,z258,z4,z5,z6])],[(0,[z0,z2,z3,z4,z55,z337]),(0,[z0,z2,z3,z4,z5,z942]),(0,[z0,z2,z943,z3,z4,z6]),(0,[z0,z2,z3,z11,z295,z5]),(0,[z0,z2,z3,z293,z5,z944]),(0,[z0,z2,z33,z3,z268,z5]),(0,[z0,z2,z3,z11,z130,z5]),(0,[z0,z2,z3,z4,z945,z6])],[(0,[z12,z96,z3,z11,z4,z5]),(0,[z0,z2,z241,z266,z4,z5]),(0,[z2,z3,z4,z843,z144,z6]),(0,[z0,z2,z3,z118,z5,z15]),(0,[z0,z2,z946,z3,z4,z5]),(0,[z0,z2,z3,z11,z4,z91]),(0,[z0,z2,z947,z3,z4,z5]),(0,[z0,z2,z190,z3,z4,z114])],[(0,[z0,z2,z3,z948,z5,z6]),(0,[z0,z2,z3,z4,z5,z949]),(0,[z0,z2,z3,z11,z192,z5]),(0,[z0,z2,z3,z264,z5,z6]),(0,[z0,z2,z950,z4,z5,z6]),(0,[z0,z2,z3,z11,z264,z5]),(0,[z0,z951,z3,z4,z5,z6]),(0,[z0,z2,z181,z27,z4,z6]),(0,[z0,z2,z4,z5,z50,z718]),(0,[z0,z30,z2,z3,z5,z172])],[(0,[z0,z160,z2,z33,z3,z5]),(0,[z0,z2,z3,z11,z5,z41])],[(0,[z191,z0,z16,z3,z11,z5]),(0,[z0,z2,z3,z4,z5,z952]),(0,[z0,z164,z266,z4,z5,z6]),(0,[z0,z2,z3,z5,z953,z6]),(0,[z0,z2,z3,z11,z5,z580]),(0,[z0,z2,z3,z954,z4,z5]),(0,[z0,z281,z2,z3,z11,z5]),(0,[z0,z2,z3,z4,z5,z955]),(0,[z0,z2,z742,z4,z5,z6]),(0,[z0,z18,z60,z4,z31,z6]),(0,[z0,z2,z956,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z957]),(0,[z0,z2,z3,z958,z4,z5]),(0,[z0,z2,z33,z959,z4,z5]),(0,[z0,z2,z3,z4,z885,z350])],[(0,[z0,z2,z3,z4,z960,z6]),(0,[z0,z2,z961,z3,z4,z5]),(0,[z0,z2,z583,z3,z11,z5]),(0,[z0,z2,z3,z962,z5,z6]),(0,[z0,z3,z781,z57,z5,z6]),(0,[z0,z2,z3,z5,z471,z407]),(0,[z0,z160,z2,z3,z5,z6])],[(0,[z0,z694,z2,z3,z11,z5]),(0,[z194,z2,z33,z29,z4,z5]),(0,[z0,z2,z3,z11,z80,z5]),(0,[z259,z2,z3,z4,z5,z369]),(0,[z0,z2,z128,z3,z4,z284])]],
   [[(0,[z0,z2,z963,z4,z5,z6]),(0,[z0,z2,z3,z4,z964,z6]),(0,[z0,z2,z3,z735,z5,z6]),(0,[z0,z3,z4,z5,z965,z6]),(0,[z0,z2,z966,z4,z5,z6]),(0,[z0,z30,z2,z3,z275,z6]),(0,[z0,z967,z2,z4,z5,z6])],[(0,[z0,z2,z336,z4,z5,z447]),(0,[z0,z2,z3,z11,z56,z5]),(0,[z0,z2,z795,z3,z56,z5]),(0,[z2,z3,z4,z5,z6,z968]),(0,[z0,z2,z3,z11,z472,z5]),(0,[z0,z2,z33,z3,z11,z5])],[(0,[z0,z2,z3,z969,z5,z6]),(0,[z0,z2,z33,z3,z295,z5]),(0,[z0,z2,z970,z4,z5,z6]),(0,[z0,z18,z3,z4,z31,z85]),(0,[z0,z30,z2,z3,z289,z6]),(0,[z0,z53,z3,z4,z5,z36])],[(0,[z12,z96,z33,z3,z4,z5]),(0,[z0,z2,z971,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z972]),(0,[z0,z314,z46,z4,z5,z6]),(0,[z506,z0,z2,z3,z11,z5]),(0,[z0,z2,z33,z3,z4,z91]),(0,[z0,z30,z2,z3,z461,z6]),(0,[z0,z2,z3,z11,z574,z5]),(0,[z0,z39,z2,z3,z11,z5]),(0,[z0,z2,z973,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z974]),(0,[z498,z0,z2,z3,z4,z398]),(0,[z0,z2,z190,z11,z4,z5]),(0,[z0,z2,z3,z5,z17,z831])],[(0,[z0,z2,z3,z11,z586,z5]),(0,[z0,z975,z2,z3,z5,z6]),(0,[z0,z2,z245,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z976]),(0,[z0,z2,z3,z4,z5,z977]),(0,[z0,z3,z11,z4,z24,z5]),(0,[z0,z2,z33,z3,z264,z5]),(0,[z0,z2,z3,z11,z5,z206])],[(0,[z0,z18,z3,z11,z4,z31]),(0,[z0,z2,z3,z978,z5,z6]),(0,[z0,z2,z258,z138,z4,z6]),(0,[z0,z2,z128,z3,z4,z218])],[(0,[z0,z979,z2,z3,z4,z6]),(0,[z0,z2,z3,z11,z286,z5]),(0,[z0,z2,z3,z4,z5,z980]),(0,[z0,z39,z2,z46,z11,z5]),(0,[z0,z2,z180,z4,z150,z9]),(0,[z0,z2,z3,z130,z5,z974])],[(0,[z12,z96,z336,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z981]),(0,[z0,z2,z3,z5,z982,z6]),(0,[z77,z220,z2,z3,z56,z6]),(0,[z0,z223,z2,z11,z4,z5]),(0,[z95,z2,z3,z4,z144,z6]),(0,[z0,z2,z3,z4,z114,z312]),(0,[z0,z983,z3,z4,z5,z6]),(0,[z318,z0,z30,z2,z3,z6])]],
   [[(0,[z0,z2,z3,z4,z5,z984]),(0,[z0,z2,z985,z4,z5,z6]),(0,[z0,z2,z181,z149,z3,z6])],[(0,[z0,z2,z986,z3,z4,z5]),(0,[z0,z2,z3,z4,z987,z5]),(0,[z0,z2,z3,z4,z988,z5]),(0,[z0,z2,z128,z3,z295,z5]),(0,[z0,z2,z989,z3,z4,z5])],[(0,[z0,z2,z990,z4,z5,z6]),(0,[z0,z2,z556,z293,z5,z6]),(0,[z0,z2,z991,z3,z4,z5]),(0,[z0,z2,z3,z4,z885,z114])],[(0,[z12,z96,z3,z4,z5,z447]),(0,[z2,z29,z915,z4,z5,z6]),(0,[z0,z2,z3,z4,z114,z441])],[(0,[z194,z2,z67,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z992]),(0,[z0,z2,z8,z4,z830,z6])],[(0,[z0,z3,z52,z368,z5,z6]),(0,[z0,z2,z27,z540,z5,z6]),(0,[z0,z2,z993,z4,z5,z6]),(0,[z0,z431,z3,z4,z5,z147]),(0,[z0,z2,z442,z3,z11,z5]),(0,[z0,z2,z3,z994,z4,z5]),(0,[z0,z2,z33,z3,z5,z206]),(0,[z0,z2,z995,z3,z4,z5]),(0,[z0,z2,z49,z4,z419,z5]),(0,[z0,z2,z33,z4,z5,z409])],[(0,[z77,z2,z267,z3,z56,z5]),(0,[z95,z2,z3,z4,z382,z144]),(0,[z0,z18,z33,z3,z4,z31]),(0,[z0,z2,z3,z514,z134,z6])],[(0,[z0,z223,z2,z33,z4,z5]),(0,[z0,z2,z3,z11,z73,z4]),(0,[z0,z2,z665,z3,z11,z5]),(0,[z0,z18,z3,z133,z31,z6]),(0,[z0,z2,z3,z996,z4,z5]),(0,[z0,z2,z190,z4,z114,z5])]],
   [[(0,[z0,z2,z3,z4,z5,z997]),(0,[z0,z2,z3,z4,z5,z998]),(0,[z0,z2,z3,z4,z91,z467]),(0,[z0,z2,z999,z4,z5,z6]),(0,[z0,z2,z303,z4,z5,z50]),(0,[z0,z2,z3,z1000,z5,z6])],[(0,[z0,z3,z241,z330,z4,z5]),(0,[z0,z2,z3,z1001,z4,z5]),(0,[z2,z3,z4,z5,z1002,z6]),(0,[z0,z2,z33,z4,z5,z211])],[(0,[z0,z2,z3,z1003,z4,z5]),(0,[z0,z2,z3,z1004,z5,z6]),(0,[z0,z2,z3,z1005,z5,z6]),(0,[z0,z2,z465,z3,z11,z5]),(0,[z0,z2,z33,z149,z27,z5]),(0,[z0,z2,z49,z5,z134,z21]),(0,[z0,z2,z3,z4,z5,z718]),(0,[z0,z2,z325,z333,z4,z5])],[(0,[z0,z2,z3,z4,z1006,z6]),(0,[z552,z2,z3,z4,z144,z6]),(0,[z0,z2,z347,z4,z5,z6]),(0,[z0,z7,z46,z4,z5,z6]),(0,[z0,z2,z49,z4,z514,z6])],[(0,[z0,z2,z1007,z3,z4,z5]),(0,[z0,z220,z2,z3,z11,z5]),(0,[z0,z2,z505,z4,z5,z6]),(0,[z0,z2,z60,z4,z5,z19])],[(0,[z0,z2,z3,z4,z5,z1008]),(0,[z78,z2,z3,z11,z208,z5]),(0,[z0,z2,z3,z11,z494,z5]),(0,[z0,z2,z1009,z4,z5,z6]),(0,[z0,z2,z3,z118,z5,z6]),(0,[z444,z0,z2,z420,z4,z5])],[(0,[z0,z2,z26,z4,z5,z117]),(0,[z0,z39,z2,z26,z11,z5]),(0,[z0,z2,z1010,z3,z4,z5]),(0,[z0,z355,z3,z4,z5,z36]),(0,[z0,z2,z3,z4,z5,z1011]),(0,[z0,z160,z2,z180,z9,z6]),(1,[z0,z2,z190,z4,z114]),(0,[z0,z2,z3,z114,z64,z350])],[(0,[z0,z2,z3,z1012,z5,z6]),(0,[z0,z2,z1013,z3,z4,z5]),(0,[z0,z2,z3,z1014,z5,z6]),(0,[z142,z2,z3,z4,z5,z759]),(0,[z0,z638,z2,z3,z11,z5]),(0,[z0,z2,z1015,z3,z4,z5]),(0,[z0,z2,z3,z118,z5,z50]),(1,[z0,z2,z180,z4,z150]),(0,[z0,z189,z3,z353,z4,z5])]],
   [[(0,[z0,z2,z3,z4,z5,z337]),(0,[z0,z2,z33,z3,z73,z4]),(0,[z0,z2,z3,z264,z31,z6]),(0,[z0,z2,z3,z11,z186,z5]),(0,[z0,z2,z33,z1016,z4,z5])],[(0,[z140,z2,z915,z4,z5,z6]),(0,[z0,z2,z3,z4,z520,z6]),(0,[z0,z72,z2,z505,z11,z5]),(0,[z0,z2,z128,z3,z4,z885])],[(0,[z0,z2,z3,z4,z1017,z6]),(0,[z0,z2,z46,z4,z5,z117]),(0,[z0,z3,z4,z5,z797,z6]),(0,[z0,z2,z60,z11,z4,z5]),(0,[z0,z39,z2,z427,z200,z6]),(0,[z0,z2,z3,z11,z5,z156]),(0,[z0,z2,z3,z4,z5,z1018])],[(0,[z0,z2,z3,z1019,z5,z6]),(0,[z0,z223,z2,z5,z17,z6]),(0,[z0,z2,z3,z11,z5,z640]),(0,[z0,z2,z3,z228,z5,z147]),(0,[z0,z826,z3,z11,z4,z5])],[(0,[z140,z176,z2,z4,z5,z6]),(0,[z0,z2,z3,z228,z193,z6])],[(0,[z0,z2,z1020,z4,z5,z6]),(0,[z0,z2,z3,z11,z540,z5]),(0,[z95,z0,z340,z2,z3,z6]),(0,[z0,z2,z347,z4,z91,z6]),(0,[z0,z2,z3,z11,z321,z5]),(0,[z0,z2,z190,z4,z114,z6])],[(0,[z0,z2,z505,z4,z91,z6]),(0,[z0,z2,z180,z49,z4,z114])],[(0,[z0,z223,z220,z2,z4,z6]),(0,[z0,z2,z3,z293,z5,z6]),(0,[z0,z2,z3,z4,z5,z61]),(0,[z0,z2,z4,z5,z830,z6])]],
   [[(0,[z0,z2,z3,z1021,z5,z6]),(0,[z0,z2,z3,z1022,z5,z6]),(0,[z77,z109,z2,z3,z5,z6]),(0,[z0,z2,z3,z1023,z5,z6]),(0,[z0,z1024,z2,z3,z5,z6]),(0,[z0,z30,z2,z3,z539,z6])],[(0,[z0,z3,z330,z4,z5,z6]),(0,[z0,z2,z1025,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1026]),(0,[z95,z2,z245,z4,z144,z6]),(0,[z0,z2,z216,z4,z556,z5]),(0,[z0,z2,z99,z4,z5,z36]),(0,[z0,z2,z149,z5,z388,z6])],[(0,[z0,z2,z3,z4,z248,z6]),(0,[z0,z220,z2,z3,z11,z6]),(0,[z680,z0,z30,z2,z3,z6]),(0,[z0,z2,z4,z5,z1027,z6]),(0,[z0,z2,z181,z3,z4,z328]),(0,[z0,z2,z181,z271,z3,z4]),(0,[z0,z2,z3,z130,z5,z61]),(1,[z0,z2,z4,z830,z6]),(0,[z0,z2,z3,z11,z614,z5]),(0,[z0,z2,z4,z5,z1028,z6])],[(0,[z0,z2,z273,z368,z5,z6]),(0,[z0,z2,z33,z3,z5,z669]),(0,[z0,z2,z3,z228,z5,z6])],[(0,[z0,z2,z1029,z4,z5,z6]),(0,[z0,z2,z3,z4,z1030,z6]),(0,[z0,z2,z81,z4,z68,z6]),(0,[z0,z2,z3,z4,z1031,z6]),(0,[z0,z2,z99,z11,z4,z5])],[(0,[z0,z501,z26,z4,z5,z6]),(0,[z0,z30,z2,z3,z398,z6]),(0,[z259,z2,z3,z14,z4,z5])],[(0,[z0,z2,z3,z4,z5,z311]),(0,[z0,z2,z3,z138,z451,z6]),(0,[z0,z2,z1032,z3,z4,z5])],[(0,[z194,z2,z29,z4,z5,z6]),(0,[z0,z2,z488,z3,z11,z5]),(0,[z0,z1033,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z1034,z6]),(0,[z1035,z2,z3,z4,z5,z6])]],
   [[(1,[z0,z164,z3,z11,z5]),(0,[z0,z2,z3,z11,z293,z5]),(0,[z2,z3,z4,z5,z1036,z6]),(0,[z0,z18,z3,z4,z31,z6]),(0,[z0,z2,z106,z4,z5,z85]),(0,[z0,z2,z180,z609,z4,z6])],[(0,[z0,z2,z3,z4,z5,z1037]),(0,[z0,z2,z3,z11,z424,z5]),(0,[z2,z3,z4,z735,z5,z6]),(0,[z0,z3,z293,z24,z5,z6]),(0,[z0,z2,z106,z4,z5,z19]),(0,[z0,z814,z160,z2,z3,z5]),(0,[z0,z2,z3,z4,z5,z1038]),(0,[z0,z2,z3,z4,z5,z172]),(0,[z0,z2,z33,z3,z276,z5])],[(0,[z12,z0,z16,z3,z11,z5]),(0,[z0,z2,z11,z266,z56,z5]),(0,[z0,z3,z52,z781,z5,z6]),(0,[z0,z2,z4,z5,z409,z6]),(0,[z0,z2,z3,z11,z4,z193])],[(0,[z191,z898,z3,z4,z5,z6]),(0,[z0,z2,z915,z4,z5,z6]),(0,[z0,z2,z4,z556,z5,z6]),(0,[z0,z463,z3,z4,z5,z36]),(0,[z0,z30,z2,z3,z411,z6])],[(0,[z0,z416,z3,z4,z31,z6]),(0,[z0,z249,z2,z3,z11,z5]),(0,[z0,z2,z167,z4,z5,z21]),(0,[z0,z2,z3,z130,z5,z172]),(0,[z0,z2,z3,z4,z885,z6])],[(0,[z0,z2,z3,z5,z1039,z6]),(0,[z703,z2,z3,z4,z5,z369]),(0,[z0,z2,z3,z5,z1040,z6]),(0,[z0,z53,z3,z118,z5,z36]),(0,[z0,z1041,z2,z4,z5,z6])],[(0,[z0,z164,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1042]),(0,[z0,z2,z4,z1043,z5,z6]),(0,[z0,z468,z2,z3,z11,z5]),(0,[z0,z223,z2,z73,z4,z6]),(0,[z259,z2,z3,z11,z208,z5]),(0,[z0,z2,z11,z4,z556,z5]),(0,[z0,z1044,z340,z2,z3,z5]),(0,[z0,z2,z3,z4,z1045,z6]),(0,[z0,z2,z1046,z4,z5,z6]),(0,[z0,z2,z3,z11,z4,z427]),(0,[z0,z2,z33,z3,z515,z5])],[(0,[z0,z2,z3,z13,z55,z6]),(0,[z0,z154,z2,z3,z11,z5]),(0,[z0,z2,z1047,z3,z4,z5]),(0,[z0,z2,z3,z4,z1048,z5]),(0,[z0,z1049,z3,z4,z5,z6]),(0,[z0,z2,z3,z59,z208,z5]),(0,[z95,z109,z2,z3,z4,z6]),(0,[z0,z2,z3,z4,z5,z1050]),(0,[z0,z2,z3,z1051,z5,z6]),(0,[z0,z2,z3,z11,z82,z5])]],
   [[(0,[z0,z2,z1052,z3,z368,z5]),(0,[z0,z2,z1053,z4,z5,z6]),(0,[z0,z2,z4,z5,z1054,z6]),(0,[z0,z2,z1055,z3,z4,z5]),(0,[z0,z158,z26,z4,z5,z70]),(0,[z0,z2,z3,z59,z130,z5]),(0,[z0,z2,z3,z4,z5,z1056]),(0,[z0,z2,z27,z5,z108,z6]),(0,[z0,z222,z113,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z1057]),(0,[z0,z2,z1058,z4,z5,z6]),(0,[z0,z2,z4,z5,z1059,z6]),(0,[z0,z39,z2,z181,z5,z6]),(0,[z0,z2,z3,z1060,z4,z5]),(0,[z0,z2,z139,z410,z4,z5]),(0,[z0,z2,z190,z4,z114,z350]),(0,[z0,z2,z3,z321,z114,z5])],[(0,[z0,z2,z1061,z3,z4,z5]),(0,[z0,z674,z2,z3,z11,z5]),(0,[z0,z2,z1062,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1063]),(0,[z0,z2,z33,z347,z4,z5]),(0,[z0,z2,z3,z11,z5,z232])],[(0,[z0,z2,z336,z4,z55,z6]),(0,[z0,z2,z1052,z3,z4,z5]),(0,[z0,z2,z33,z3,z4,z193]),(0,[z0,z2,z3,z5,z17,z86]),(0,[z0,z2,z3,z344,z4,z446])],[(0,[z0,z2,z3,z1064,z5,z6]),(0,[z0,z2,z4,z68,z322,z6]),(0,[z0,z1044,z2,z3,z4,z5])],[(0,[z0,z2,z3,z1065,z5,z6]),(0,[z0,z2,z1066,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1067]),(0,[z0,z2,z4,z1068,z5,z6]),(0,[z0,z2,z106,z133,z5,z6]),(0,[z0,z2,z8,z3,z4,z150])],[(0,[z0,z2,z1069,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1070]),(0,[z194,z2,z915,z4,z5,z6]),(0,[z0,z164,z3,z241,z4,z5]),(0,[z0,z2,z135,z3,z11,z5])],[(0,[z0,z2,z3,z368,z5,z6]),(0,[z0,z2,z3,z4,z5,z1071]),(0,[z0,z2,z3,z4,z55,z447]),(0,[z0,z2,z3,z11,z562,z5]),(0,[z0,z2,z135,z3,z295,z5]),(0,[z0,z2,z33,z3,z4,z427]),(0,[z0,z2,z1072,z4,z5,z6]),(0,[z0,z2,z258,z4,z5,z172]),(0,[z0,z2,z602,z3,z11,z5])]],
   [[(0,[z0,z2,z3,z59,z56,z5]),(0,[z0,z223,z330,z4,z5,z6]),(0,[z0,z2,z3,z268,z5,z6]),(0,[z0,z2,z3,z4,z1073,z6]),(0,[z142,z2,z3,z22,z4,z5]),(0,[z0,z2,z180,z4,z307,z6]),(0,[z0,z202,z3,z4,z5,z36]),(0,[z0,z2,z5,z64,z409,z6])],[(0,[z0,z434,z3,z4,z5,z6]),(0,[z0,z2,z1074,z3,z4,z5]),(0,[z0,z1075,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1076]),(0,[z0,z2,z3,z4,z5,z1077]),(0,[z0,z2,z3,z11,z520,z5]),(0,[z0,z18,z3,z264,z31,z6]),(0,[z0,z2,z11,z4,z5,z409])],[(0,[z0,z1078,z2,z3,z5,z6]),(0,[z0,z2,z3,z295,z5,z369]),(0,[z0,z46,z715,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z776])],[(0,[z0,z2,z3,z4,z5,z1079]),(0,[z0,z2,z3,z4,z1080,z6]),(0,[z0,z2,z33,z1081,z4,z5]),(0,[z0,z2,z1082,z4,z5,z6])],[(0,[z0,z2,z336,z13,z5,z6]),(0,[z95,z2,z3,z293,z144,z6]),(0,[z0,z615,z3,z4,z5,z147]),(0,[z0,z2,z3,z11,z5,z705]),(0,[z0,z2,z3,z4,z183,z5]),(1,[z0,z30,z2,z258,z6])],[(0,[z12,z96,z3,z4,z55,z6]),(0,[z0,z2,z3,z1083,z4,z5]),(0,[z0,z2,z11,z4,z5,z211]),(0,[z0,z2,z3,z11,z4,z945]),(0,[z0,z2,z101,z403,z4,z5]),(0,[z0,z2,z3,z11,z628,z5])],[(0,[z0,z220,z2,z3,z11,z56]),(0,[z137,z2,z3,z4,z5,z759]),(0,[z0,z2,z1084,z3,z4,z5]),(0,[z0,z2,z888,z4,z5,z6]),(0,[z0,z72,z3,z5,z413,z6]),(0,[z0,z2,z180,z4,z5,z150]),(0,[z0,z2,z3,z138,z183,z130])],[(0,[z261,z2,z3,z56,z5,z6]),(0,[z95,z0,z30,z2,z3,z11]),(0,[z1085,z0,z340,z2,z3,z5]),(0,[z0,z2,z3,z4,z5,z407]),(0,[z0,z53,z3,z332,z4,z5]),(0,[z0,z2,z33,z3,z4,z906])]],
   [[(0,[z0,z2,z3,z13,z5,z447]),(0,[z191,z3,z247,z4,z5,z6]),(0,[z0,z2,z4,z1086,z5,z6]),(0,[z77,z223,z2,z56,z5,z6]),(0,[z0,z164,z267,z3,z4,z5]),(0,[z0,z2,z3,z1087,z4,z5]),(0,[z0,z2,z3,z295,z5,z15]),(0,[z0,z158,z2,z3,z787,z5]),(0,[z0,z39,z2,z181,z3,z6]),(0,[z0,z30,z2,z258,z4,z6]),(0,[z0,z2,z4,z5,z1088,z6])],[(0,[z0,z3,z11,z330,z56,z5]),(0,[z0,z2,z1089,z4,z5,z6]),(0,[z0,z2,z347,z11,z5,z6]),(0,[z0,z39,z2,z11,z419,z5])],[(0,[z140,z2,z129,z11,z4,z5]),(0,[z0,z2,z33,z266,z4,z5]),(0,[z0,z434,z216,z3,z4,z5]),(0,[z0,z4,z556,z24,z5,z6]),(0,[z0,z2,z3,z1090,z5,z6]),(0,[z0,z2,z347,z4,z520,z6]),(0,[z0,z2,z76,z4,z5,z211]),(0,[z0,z2,z1081,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1091]),(0,[z0,z2,z3,z4,z328,z427]),(0,[z0,z2,z271,z3,z4,z427])],[(1,[z0,z220,z2,z3,z11]),(0,[z0,z340,z2,z245,z5,z6]),(0,[z0,z2,z3,z11,z702,z5]),(0,[z0,z2,z3,z1092,z5,z6]),(0,[z0,z146,z113,z3,z4,z5]),(0,[z0,z2,z3,z4,z1093,z5])],[(0,[z0,z2,z3,z11,z4,z5]),(0,[z0,z164,z3,z11,z56,z5]),(0,[z0,z2,z795,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1094]),(0,[z1085,z0,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1095]),(0,[z0,z2,z3,z4,z5,z1096]),(0,[z0,z2,z1097,z3,z4,z5]),(0,[z0,z2,z1098,z3,z5,z6])],[(0,[z191,z102,z3,z4,z5,z6]),(0,[z0,z2,z3,z1099,z5,z6]),(0,[z12,z96,z3,z13,z5,z6]),(0,[z0,z2,z3,z4,z1100,z6]),(1,[z898,z3,z4,z5,z6]),(0,[z0,z2,z1101,z3,z4,z6]),(0,[z0,z164,z2,z3,z11,z5]),(0,[z0,z2,z4,z5,z1102,z6]),(0,[z0,z2,z3,z4,z1103,z6]),(0,[z0,z245,z4,z24,z5,z6]),(0,[z0,z2,z3,z52,z520,z6]),(0,[z0,z2,z49,z4,z193,z21]),(0,[z0,z30,z2,z3,z11,z130])],[(0,[z0,z2,z273,z4,z5,z337]),(0,[z77,z2,z3,z241,z56,z5]),(0,[z0,z189,z3,z4,z5,z147]),(0,[z0,z176,z2,z3,z11,z5]),(0,[z0,z2,z4,z68,z543,z6]),(0,[z0,z2,z128,z3,z4,z34])]],
   [[(0,[z0,z2,z3,z1104,z4,z5]),(0,[z0,z2,z1105,z4,z5,z6]),(0,[z0,z3,z1106,z4,z5,z6]),(0,[z95,z2,z4,z556,z144,z6]),(0,[z0,z2,z3,z1107,z5,z6]),(0,[z0,z2,z33,z99,z4,z5]),(0,[z0,z2,z3,z4,z514,z147]),(0,[z0,z542,z2,z3,z11,z5]),(0,[z0,z160,z2,z180,z4,z6])],[(0,[z0,z2,z1108,z3,z4,z5]),(0,[z0,z1109,z3,z4,z5,z6]),(0,[z0,z2,z35,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z467]),(0,[z0,z2,z3,z4,z91,z407]),(1,[z0,z39,z2,z181,z6])],[(0,[z0,z2,z1110,z4,z5,z6]),(0,[z0,z2,z3,z1111,z5,z6]),(0,[z0,z220,z2,z3,z57,z6]),(0,[z0,z2,z3,z4,z1112,z6]),(0,[z209,z2,z3,z11,z4,z126]),(0,[z0,z2,z3,z11,z681,z5]),(0,[z0,z1113,z2,z3,z4,z5]),(0,[z0,z2,z1114,z3,z4,z5])],[(0,[z0,z2,z180,z4,z523,z6]),(0,[z1115,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z1116,z5,z6])],[(0,[z2,z915,z3,z4,z5,z6]),(0,[z0,z2,z1117,z3,z4,z5]),(0,[z0,z2,z11,z4,z5,z1088])],[(0,[z0,z1118,z2,z3,z5,z6]),(0,[z194,z2,z4,z288,z5,z6]),(0,[z77,z2,z266,z56,z5,z6]),(0,[z0,z2,z3,z382,z293,z5]),(0,[z0,z2,z33,z3,z517,z5]),(0,[z0,z2,z49,z4,z5,z21])],[(0,[z0,z2,z33,z3,z4,z5]),(0,[z0,z2,z106,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1119]),(0,[z0,z317,z2,z3,z11,z5])],[(0,[z0,z2,z3,z1120,z5,z6]),(0,[z0,z2,z3,z264,z84,z6]),(0,[z0,z2,z3,z4,z5,z1121]),(0,[z0,z2,z3,z11,z133,z5]),(0,[z0,z2,z3,z1122,z5,z6]),(0,[z0,z2,z8,z11,z4,z68]),(0,[z10,z2,z3,z22,z4,z5])]],
   [[(0,[z0,z2,z3,z4,z248,z337]),(0,[z0,z330,z266,z4,z5,z6]),(0,[z0,z2,z3,z1123,z293,z5]),(0,[z0,z2,z216,z3,z293,z5]),(0,[z0,z158,z26,z4,z5,z117]),(0,[z0,z2,z3,z4,z5,z1124]),(0,[z0,z72,z3,z52,z5,z6]),(0,[z0,z2,z3,z4,z514,z6]),(0,[z0,z2,z8,z4,z532,z6]),(0,[z0,z2,z1125,z4,z5,z6]),(0,[z0,z2,z924,z4,z5,z6])],[(0,[z0,z2,z273,z4,z248,z6]),(0,[z0,z2,z1126,z4,z5,z6]),(0,[z2,z3,z4,z1127,z5,z6]),(1,[z0,z3,z4,z5,z776]),(0,[z0,z30,z2,z180,z3,z11]),(0,[z0,z2,z3,z4,z5,z831])],[(0,[z0,z2,z336,z4,z5,z6]),(0,[z0,z2,z3,z4,z1128,z5]),(0,[z0,z2,z267,z3,z5,z17]),(0,[z0,z2,z3,z5,z1129,z6]),(0,[z0,z2,z3,z4,z5,z1130]),(0,[z0,z2,z3,z11,z5,z119])],[(0,[z0,z1131,z3,z4,z5,z6]),(0,[z0,z2,z3,z11,z5,z120]),(0,[z209,z2,z3,z4,z843,z6]),(0,[z209,z2,z33,z3,z4,z126]),(0,[z0,z2,z3,z1132,z4,z5]),(0,[z0,z1133,z2,z3,z5,z6]),(0,[z0,z2,z3,z4,z5,z1134]),(0,[z0,z2,z3,z1135,z5,z6]),(0,[z0,z2,z3,z321,z114,z350])],[(0,[z0,z2,z3,z4,z5,z1136]),(0,[z0,z1137,z2,z4,z5,z6]),(0,[z0,z2,z3,z781,z5,z6]),(0,[z0,z1138,z3,z4,z5,z6])],[(0,[z0,z2,z1139,z3,z4,z5]),(0,[z0,z220,z3,z330,z4,z6]),(0,[z0,z160,z2,z68,z5,z6]),(0,[z0,z2,z3,z11,z5,z108])],[(0,[z0,z2,z3,z4,z5,z447]),(0,[z0,z2,z3,z4,z1140,z6]),(0,[z95,z434,z3,z4,z144,z6]),(0,[z0,z434,z3,z4,z31,z6]),(0,[z2,z3,z4,z5,z6,z1141]),(0,[z0,z2,z3,z4,z1142,z5]),(0,[z0,z3,z4,z797,z84,z6]),(0,[z0,z2,z60,z4,z5,z85]),(0,[z0,z2,z1117,z3,z133,z5]),(0,[z0,z53,z2,z3,z118,z5]),(0,[z0,z39,z2,z200,z5,z6]),(0,[z0,z2,z182,z3,z5,z206]),(0,[z0,z2,z3,z1143,z5,z6]),(0,[z0,z951,z3,z11,z4,z5])],[(0,[z0,z2,z3,z4,z218,z885])]],
   [[(0,[z12,z898,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1144]),(0,[z0,z2,z715,z4,z5,z6]),(0,[z0,z2,z26,z228,z5,z6]),(0,[z0,z30,z2,z3,z11,z84]),(0,[z0,z2,z33,z3,z133,z5])],[(0,[z0,z2,z3,z1145,z368,z5]),(0,[z0,z33,z3,z330,z4,z5]),(0,[z95,z2,z216,z3,z4,z144]),(0,[z137,z2,z3,z4,z5,z369]),(0,[z0,z158,z26,z4,z5,z6]),(0,[z0,z2,z1146,z4,z5,z6]),(0,[z0,z30,z2,z3,z11,z5])],[(0,[z0,z2,z3,z4,z5,z1147]),(0,[z0,z2,z3,z1148,z4,z5]),(0,[z0,z72,z3,z52,z91,z6]),(0,[z0,z2,z3,z5,z1149,z6]),(0,[z0,z2,z3,z4,z328,z5])],[(0,[z2,z915,z129,z4,z5,z6]),(0,[z0,z2,z3,z295,z5,z6]),(0,[z0,z164,z3,z52,z5,z6]),(0,[z0,z2,z3,z1150,z5,z6]),(0,[z0,z2,z1151,z4,z5,z6]),(0,[z0,z2,z3,z4,z797,z6]),(0,[z0,z2,z3,z11,z5,z148]),(0,[z0,z2,z3,z5,z17,z156])],[(0,[z12,z96,z3,z4,z5,z6]),(0,[z0,z2,z3,z1145,z4,z5]),(0,[z0,z164,z3,z11,z5,z6]),(0,[z0,z2,z46,z228,z5,z6]),(0,[z0,z2,z1152,z4,z5,z6]),(0,[z0,z2,z180,z4,z411,z6]),(0,[z0,z2,z1153,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z1154]),(0,[z0,z2,z3,z4,z5,z1155]),(0,[z0,z223,z2,z267,z4,z5]),(0,[z0,z2,z3,z4,z1156,z6]),(0,[z0,z2,z3,z1157,z4,z5])],[(0,[z0,z2,z3,z1158,z5,z6]),(0,[z0,z486,z2,z3,z11,z5]),(0,[z0,z2,z3,z4,z5,z1159]),(0,[z0,z1160,z3,z4,z5,z6])],[(0,[z0,z2,z1161,z4,z5,z6]),(0,[z0,z2,z1162,z4,z5,z6]),(0,[z0,z2,z1163,z4,z5,z6]),(0,[z1164,z2,z3,z4,z5,z6]),(0,[z0,z2,z3,z1165,z5,z6]),(0,[z0,z2,z3,z130,z561,z6]),(0,[z0,z2,z190,z4,z218,z6])]],
   [[(0,[z0,z2,z3,z4,z1166,z6]),(0,[z209,z2,z3,z4,z126,z6]),(0,[z0,z2,z1167,z3,z4,z5]),(0,[z0,z2,z3,z4,z114,z346]),(1,[z0,z2,z3,z787,z5]),(0,[z0,z2,z180,z199,z4,z6]),(0,[z0,z2,z49,z3,z228,z5])],[(0,[z0,z2,z3,z4,z1168,z6]),(0,[z0,z2,z3,z1169,z5,z6]),(0,[z0,z3,z4,z5,z6,z1170]),(0,[z0,z3,z4,z1171,z5,z6]),(0,[z0,z2,z3,z1172,z5,z6]),(0,[z0,z53,z35,z4,z5,z36]),(0,[z0,z2,z33,z3,z666,z5])],[(0,[z0,z39,z2,z101,z11,z5]),(0,[z0,z2,z4,z830,z9,z6]),(0,[z0,z2,z180,z182,z4,z9])],[(0,[z140,z0,z39,z2,z11,z5]),(0,[z0,z2,z3,z4,z5,z1173]),(0,[z0,z2,z60,z133,z5,z6]),(0,[z0,z2,z149,z27,z5,z6]),(0,[z0,z2,z139,z3,z228,z5])],[(0,[z0,z2,z3,z1174,z5,z6]),(0,[z0,z2,z267,z3,z268,z5]),(0,[z0,z2,z3,z11,z138,z130])],[(0,[z0,z2,z3,z368,z5,z337]),(0,[z0,z2,z3,z4,z1175,z6]),(0,[z77,z0,z220,z2,z3,z6]),(0,[z0,z2,z3,z4,z382,z5]),(0,[z0,z340,z2,z3,z84,z6]),(0,[z0,z39,z2,z199,z5,z6]),(0,[z0,z2,z149,z27,z5,z156]),(0,[z0,z2,z3,z11,z4,z514])],[(0,[z0,z2,z245,z216,z4,z5]),(0,[z0,z189,z16,z3,z11,z5]),(0,[z0,z2,z3,z5,z471,z6]),(0,[z0,z160,z2,z182,z3,z5]),(0,[z0,z630,z2,z49,z4,z5]),(0,[z0,z2,z258,z76,z4,z5])],[(0,[z0,z2,z3,z1157,z133,z5]),(0,[z0,z2,z3,z774,z5,z6]),(0,[z0,z109,z2,z3,z11,z5]),(0,[z0,z2,z918,z4,z5,z6])]],
   [[(0,[z0,z2,z3,z133,z5,z85]),(0,[z0,z2,z521,z3,z11,z5])],[(0,[z0,z2,z3,z1176,z5,z6]),(0,[z0,z223,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1177]),(0,[z0,z2,z3,z133,z5,z19])],[(0,[z1178,z2,z3,z4,z5,z6]),(0,[z63,z2,z135,z3,z4,z5]),(0,[z0,z2,z959,z4,z5,z6])],[(0,[z0,z2,z3,z4,z5,z1179]),(0,[z0,z2,z3,z4,z5,z1180]),(0,[z0,z2,z3,z1181,z5,z6]),(0,[z0,z164,z3,z57,z5,z6]),(0,[z0,z2,z1182,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z1183]),(1,[z0,z2,z4,z5,z718])],[(0,[z0,z2,z986,z3,z13,z5]),(0,[z0,z2,z3,z73,z4,z6]),(0,[z0,z2,z3,z11,z308,z5]),(0,[z0,z2,z267,z3,z11,z5]),(0,[z0,z2,z3,z5,z134,z6]),(0,[z0,z2,z180,z4,z150,z6]),(0,[z0,z1184,z2,z3,z4,z5]),(0,[z0,z2,z1016,z4,z5,z6])],[(0,[z0,z2,z3,z4,z853,z5]),(0,[z0,z2,z33,z3,z138,z130]),(1,[z0,z2,z3,z4,z885])],[(0,[z0,z3,z52,z586,z5,z6]),(0,[z0,z2,z11,z266,z4,z5]),(0,[z309,z2,z3,z4,z126,z6]),(0,[z0,z2,z347,z11,z4,z5]),(0,[z0,z2,z1185,z4,z5,z6]),(0,[z0,z2,z3,z5,z134,z156]),(0,[z0,z2,z33,z3,z4,z514])],[(0,[z0,z2,z3,z368,z248,z6]),(0,[z0,z2,z3,z5,z1186,z6]),(0,[z0,z220,z2,z267,z3,z4]),(0,[z1187,z2,z3,z4,z5,z6]),(0,[z0,z2,z33,z505,z4,z5]),(0,[z0,z2,z3,z4,z5,z1188])]],
   [[(0,[z0,z2,z1189,z4,z5,z6]),(0,[z0,z146,z3,z4,z5,z776]),(0,[z0,z2,z4,z5,z50,z566])],[(0,[z0,z2,z33,z336,z4,z5]),(0,[z0,z2,z3,z4,z1190,z6]),(0,[z0,z127,z3,z4,z248,z6]),(0,[z0,z2,z3,z11,z4,z55]),(0,[z0,z2,z3,z1191,z4,z5]),(0,[z0,z2,z225,z3,z11,z5]),(0,[z0,z895,z2,z3,z4,z5])],[(0,[z0,z2,z347,z4,z5,z467]),(0,[z0,z2,z3,z1192,z5,z6])],[(0,[z0,z2,z3,z1193,z5,z6]),(0,[z0,z2,z1194,z3,z4,z5]),(0,[z0,z2,z649,z3,z11,z5]),(0,[z0,z2,z505,z4,z5,z467]),(0,[z0,z2,z1195,z4,z5,z6]),(0,[z0,z2,z3,z4,z114,z350])],[(0,[z0,z2,z3,z4,z1196,z6]),(0,[z0,z2,z273,z11,z4,z5]),(0,[z898,z96,z3,z4,z5,z6]),(0,[z0,z2,z3,z11,z451,z5]),(0,[z0,z72,z2,z3,z11,z520]),(0,[z0,z2,z3,z11,z5,z482]),(0,[z0,z2,z3,z11,z5,z974])],[(0,[z0,z2,z3,z1197,z5,z6]),(0,[z0,z2,z3,z1198,z5,z6]),(0,[z0,z2,z3,z4,z5,z1199]),(0,[z0,z2,z3,z4,z5,z1200]),(0,[z0,z2,z4,z514,z50,z6]),(0,[z0,z2,z3,z11,z212,z5])],[(0,[z0,z2,z3,z4,z5,z1201]),(0,[z0,z2,z3,z11,z5,z471]),(0,[z0,z39,z2,z33,z200,z5]),(0,[z0,z2,z3,z1202,z4,z5]),(0,[z0,z2,z4,z68,z5,z150])],[(0,[z0,z2,z4,z1203,z5,z6]),(0,[z0,z2,z3,z4,z5,z1204]),(0,[z0,z2,z33,z3,z635,z5])]],
   [[(0,[z0,z2,z3,z1205,z5,z6]),(0,[z0,z2,z3,z4,z520,z467])],[(0,[z0,z72,z347,z52,z5,z6]),(0,[z0,z2,z3,z958,z5,z206])],[(0,[z0,z2,z3,z4,z5,z1206]),(0,[z0,z2,z33,z3,z4,z55]),(0,[z0,z30,z2,z3,z5,z221]),(0,[z0,z2,z3,z1207,z5,z6]),(0,[z0,z2,z3,z4,z5,z1208]),(0,[z0,z72,z505,z52,z5,z6]),(0,[z0,z305,z2,z4,z419,z5])],[(0,[z0,z164,z3,z368,z5,z6]),(0,[z0,z2,z3,z11,z5,z251]),(0,[z0,z2,z4,z5,z211,z6])],[(0,[z0,z400,z26,z4,z5,z6]),(0,[z0,z2,z245,z293,z5,z6]),(0,[z0,z2,z4,z382,z556,z5]),(0,[z0,z2,z1209,z4,z5,z6]),(0,[z0,z2,z60,z4,z5,z6]),(0,[z0,z16,z2,z3,z11,z5]),(0,[z0,z2,z3,z118,z114,z5]),(0,[z0,z3,z4,z5,z147,z776])],[(0,[z0,z2,z3,z1210,z5,z6]),(0,[z0,z625,z46,z4,z5,z6]),(0,[z0,z2,z1211,z3,z4,z5]),(0,[z0,z2,z3,z11,z327,z5]),(0,[z0,z2,z180,z572,z4,z6]),(0,[z0,z2,z190,z5,z64,z6])],[(0,[z0,z2,z3,z4,z5,z1212]),(0,[z77,z2,z3,z56,z5,z6]),(0,[z0,z599,z2,z3,z11,z5]),(0,[z54,z2,z3,z4,z5,z15]),(0,[z0,z2,z3,z1213,z5,z6]),(0,[z0,z2,z99,z4,z5,z147]),(0,[z0,z53,z3,z5,z471,z36]),(0,[z0,z2,z3,z4,z5,z150]),(0,[z0,z2,z3,z11,z5,z555])],[(0,[z0,z1214,z2,z3,z5,z6]),(0,[z0,z2,z1215,z3,z4,z5]),(0,[z209,z0,z340,z2,z3,z6]),(0,[z0,z72,z3,z52,z520,z6]),(0,[z0,z2,z33,z3,z5,z471]),(0,[z0,z2,z774,z200,z5,z6]),(0,[z0,z30,z2,z3,z786,z6]),(0,[z0,z2,z414,z3,z11,z5]),(0,[z0,z2,z33,z3,z4,z798])]],
   [[(0,[z194,z0,z39,z2,z11,z5]),(0,[z0,z30,z2,z3,z79,z6]),(0,[z0,z30,z2,z3,z11,z446])],[(0,[z0,z2,z3,z1216,z4,z6]),(0,[z0,z2,z3,z4,z5,z944]),(0,[z0,z1217,z3,z4,z5,z6]),(0,[z0,z2,z3,z11,z246,z5]),(0,[z0,z2,z3,z4,z5,z85]),(0,[z0,z2,z3,z4,z1218,z5]),(0,[z0,z2,z4,z114,z409,z350])],[(0,[z0,z2,z3,z4,z1219,z6]),(0,[z194,z2,z29,z11,z4,z5]),(0,[z0,z223,z2,z3,z11,z5]),(0,[z0,z2,z3,z11,z253,z5]),(0,[z142,z2,z3,z4,z449,z5]),(0,[z0,z664,z2,z3,z11,z5]),(0,[z0,z2,z3,z4,z5,z1220]),(0,[z0,z2,z347,z5,z17,z6]),(0,[z0,z2,z3,z4,z5,z19]),(1,[z0,z2,z3,z786,z6]),(0,[z0,z2,z3,z5,z1221,z6])],[(0,[z0,z2,z1222,z4,z5,z6]),(0,[z102,z898,z3,z4,z5,z6]),(0,[z0,z1223,z3,z4,z5,z6]),(0,[z0,z2,z267,z3,z73,z4]),(0,[z0,z2,z1224,z4,z5,z6]),(0,[z0,z72,z2,z3,z59,z5])],[(0,[z0,z30,z2,z3,z494,z6])],[(0,[z0,z2,z273,z4,z5,z447]),(0,[z0,z2,z3,z11,z368,z5]),(0,[z0,z2,z1225,z3,z4,z5]),(1,[z2,z3,z4,z843,z6]),(0,[z0,z859,z2,z3,z264,z5]),(0,[z0,z2,z101,z4,z5,z50]),(0,[z0,z2,z3,z138,z130,z86])],[(0,[z480,z2,z3,z56,z5,z6]),(0,[z0,z2,z99,z4,z5,z6]),(0,[z0,z2,z1226,z3,z4,z6]),(0,[z0,z2,z3,z1227,z5,z6]),(0,[z0,z2,z505,z4,z520,z6]),(0,[z0,z2,z3,z5,z150,z206]),(0,[z0,z2,z3,z4,z5,z1228])],[(0,[z0,z2,z3,z130,z651,z6])]],
   [[(0,[z0,z2,z3,z4,z55,z6]),(0,[z0,z898,z3,z4,z5,z6]),(0,[z0,z1229,z3,z4,z5,z6]),(0,[z0,z340,z2,z216,z3,z5]),(0,[z0,z2,z3,z4,z5,z1230]),(0,[z0,z2,z190,z321,z5,z6])],[(0,[z0,z3,z4,z5,z1231,z6]),(0,[z0,z2,z1232,z4,z5,z6]),(0,[z0,z2,z3,z11,z372,z5])],[(0,[z0,z2,z1233,z4,z5,z6]),(0,[z0,z674,z3,z52,z5,z6]),(0,[z0,z2,z3,z11,z520,z6]),(0,[z0,z2,z3,z4,z5,z1234]),(0,[z0,z2,z4,z5,z172,z211]),(0,[z0,z2,z3,z5,z831,z41])],[(0,[z12,z96,z273,z4,z5,z6]),(0,[z0,z3,z4,z5,z1235,z6]),(0,[z0,z2,z1236,z4,z5,z6])],[(0,[z0,z2,z3,z1237,z5,z6]),(0,[z0,z2,z3,z1238,z5,z6]),(0,[z0,z340,z2,z3,z382,z5]),(0,[z0,z39,z2,z271,z200,z5]),(0,[z0,z2,z149,z774,z5,z6])],[(0,[z0,z2,z3,z11,z73,z56]),(0,[z0,z72,z3,z781,z5,z6])],[(0,[z0,z2,z33,z3,z368,z5]),(0,[z0,z579,z2,z3,z11,z5]),(0,[z0,z2,z3,z4,z1123,z5]),(0,[z0,z2,z3,z5,z1239,z6]),(0,[z0,z2,z3,z4,z5,z1240])],[(0,[z0,z2,z3,z4,z5,z1241]),(0,[z0,z2,z1242,z4,z5,z6]),(0,[z0,z39,z2,z419,z5,z6]),(0,[z0,z2,z333,z3,z11,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 515) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 515).take 507) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1022).take 253) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1275)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [515, 507, 253] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 75).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 75).take 73).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 148).take 74).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 222).take 34).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [75, 73, 74, 34] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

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

end PEqualNP.Outside.L_meta_85033

theorem PEqualNP.Outside.L_meta_85033 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132928 * 2 ^ 32 + 3934824960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132928 * 2 ^ 32 + 3934824960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85033.solve